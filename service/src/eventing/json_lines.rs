use std::{
    io::{self, Write},
    thread,
};

use tokio::sync::{mpsc, oneshot};

use super::{Event, EventStore, Payload, ReachableStore, Unrecorded};

const WAITING: usize = 1024;

struct Line {
    bytes: Vec<u8>,
    written: oneshot::Sender<io::Result<()>>,
}

pub struct JsonLines {
    lines: mpsc::Sender<Line>,
}

impl JsonLines {
    pub fn new(writer: impl Write + Send + 'static) -> io::Result<Self> {
        Self::resuming(writer, false)
    }

    pub fn resuming(writer: impl Write + Send + 'static, cut_short: bool) -> io::Result<Self> {
        let (lines, waiting) = mpsc::channel(WAITING);
        thread::Builder::new()
            .name("events".into())
            .spawn(move || write_each(writer, waiting, cut_short))?;
        Ok(Self { lines })
    }
}

fn write_each(mut writer: impl Write, mut waiting: mpsc::Receiver<Line>, mut cut_short: bool) {
    let mut in_doubt = true;
    while let Some(line) = waiting.blocking_recv() {
        let flushes = in_doubt || !line.bytes.is_empty();
        let written = write_line(&mut writer, &line.bytes, cut_short);
        cut_short = written.is_err();
        let flushed = written.and_then(|()| if flushes { writer.flush() } else { Ok(()) });
        in_doubt = flushed.is_err();
        let _ = line.written.send(flushed);
    }
}

fn write_line(writer: &mut impl Write, line: &[u8], cut_short: bool) -> io::Result<()> {
    if cut_short {
        writer.write_all(b"\n")?;
    }
    writer.write_all(line)
}

fn stopped<T>(_: T) -> Unrecorded {
    Unrecorded("the writer has stopped".into())
}

impl JsonLines {
    async fn write(&self, bytes: Vec<u8>) -> Result<(), Unrecorded> {
        let (written, acknowledged) = oneshot::channel();
        let line = Line { bytes, written };
        self.lines.send(line).await.map_err(stopped)?;
        acknowledged
            .await
            .map_err(stopped)?
            .map_err(|error| Unrecorded(error.to_string()))
    }
}

impl ReachableStore for JsonLines {
    async fn reach(&self) -> Result<(), Unrecorded> {
        self.write(Vec::new()).await
    }
}

impl<P: Payload + Sync> EventStore<P> for JsonLines {
    async fn record(&self, event: &Event<P>) -> Result<(), Unrecorded> {
        let mut bytes = serde_json::to_vec(event).map_err(|error| Unrecorded(error.to_string()))?;
        bytes.push(b'\n');
        self.write(bytes).await
    }
}
