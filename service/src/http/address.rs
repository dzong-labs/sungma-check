use std::{
    net::{IpAddr, SocketAddr},
    str,
};

use axum::{
    extract::{ConnectInfo, Request},
    http::HeaderName,
};

pub(super) fn seen(request: &Request, header: Option<&HeaderName>) -> Option<IpAddr> {
    let Some(header) = header else {
        let peer = request.extensions().get::<ConnectInfo<SocketAddr>>();
        return peer.map(|ConnectInfo(peer)| peer.ip());
    };
    let value = request.headers().get_all(header).iter().next_back()?;
    let last = value.as_bytes().rsplit(|byte| *byte == b',').next()?;
    parse(str::from_utf8(last).ok()?.trim())
}

fn parse(text: &str) -> Option<IpAddr> {
    text.parse()
        .ok()
        .or_else(|| text.parse::<SocketAddr>().ok().map(|with| with.ip()))
}
