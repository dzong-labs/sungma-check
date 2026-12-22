# Accessibility

Sungma-check should be usable by everyone who runs it, builds on it or contributes to it, including people who use a screen reader, a braille display, screen magnification or voice control. For most people that means its output, its error messages and its documentation.

## Priorities

- **Plain-text output.** Output is plain text: no color, no cursor movement, no progress animations, no box drawing. Nothing is conveyed by color or layout alone, so output reads the same in a screen reader, a braille display or a log viewer.
- **Errors that say what to do.** An error names the input, what was wrong, and the expected form, so it can be acted on without seeing anything else.
- **Accessible documentation.** The docs are Markdown in the repository, rendered by GitHub, with a logical heading order, descriptive link text, real lists and tables with headers. A diagram, if one is added, comes with a text description.

Sungma-check makes no claim of conformance to WCAG or another standard. These priorities are its working goals.

## Contributor expectations

- **Output and errors**
  - Keep output plain text. Don't add color, spinners or other terminal effects, and never convey meaning by color or position alone.
  - Write error messages that name the input, what was wrong and the expected form.
- **Documentation and samples**
  - Use a logical heading order without skipping levels, and real Markdown lists and tables.
  - Use descriptive link text, never "click here".
  - Describe any image or diagram in text nearby.
  - Use plain comment headings in samples, not box-drawing or ASCII-art dividers.
- **Review.** Note any change to how output, errors or docs read in the pull request. No automated accessibility checks run in CI today.

## Reporting accessibility issues

If something in Sungma-check, its output or its docs is hard or impossible for you to use, please tell us. An accessibility report is expertise, not a complaint.

1. Open an issue with the [accessibility issue form](https://github.com/dzong-labs/sungma-check/issues/new?template=accessibility.yml).
2. Include, when you can:
   - What you were trying to do, and what got in the way.
   - Where: the command, the error, the file or the doc page.
   - Your operating system, terminal or editor and assistive technology, with versions.
   - A recording or screenshot, only if you're comfortable sharing one.

You never need to describe a disability or share personal information.

### Severity

The maintainer assigns severity during triage; you don't need to.

- **Critical:** you can't complete a core task, such as reading an error message or the setup docs.
- **Serious:** a task is significantly harder, but a workaround exists.
- **Moderate:** an annoyance or an inconsistency.
- **Minor:** little effect on use.

### How we respond

- We reply to every report respectfully and acknowledge the barrier you hit.
- We explain the next steps and any known limitation or dependency involved.
- Where we can, we suggest a workaround while a fix is in progress.
- We post updates on the issue when its status or timeline changes.
- We may ask you to confirm that a fix works before closing the issue.

### Resolution expectations

Targets start when the issue is opened:

- **Critical:** within 30 days.
- **Serious:** within 60 days.
- **Moderate and minor:** within 90 days.

If a target slips, we say why on the issue, share any workaround, and give a new date.

## Ownership and maintenance

The maintainer, Mark Lauter, owns accessibility, as [GOVERNANCE.md](GOVERNANCE.md) describes. That covers triaging reports, tracking known barriers, giving status updates, and keeping this document current.

## Supported environments

- **Output and errors:** any terminal or editor. They are plain text, so they work with terminal screen readers such as Orca, and with NVDA, JAWS or VoiceOver through a terminal emulator.
- **The documentation:** GitHub's web interface, in any browser and with any assistive technology that GitHub supports.

Sungma-check has no graphical interface or web pages of its own.

## Known limitations

None known yet. Please open an accessibility issue if you find a barrier.

## Feedback

Suggestions for this document or for Sungma-check's accessibility practices are welcome as an issue or a pull request. Report an active barrier through the issue form above.
