# Roadmap

What Sungma-check will build, from the scope the [README](README.md) sets. The items are the plan for the next year, in the order they depend on each other. Done means built, tested and merged. Until something is merged it stays on the list.

1. Foundations: the build, tests, lints, coverage floor, dependency audit and CodeQL analysis for the implementation language, in CI, as [CONTRIBUTING.md](CONTRIBUTING.md) describes.
2. Threat model: what each input may control, and what Sungma-check guarantees. It comes before the code that handles those inputs, and changes with it.
3. Release builds: once there is something to ship, the release workflow builds it and signs it alongside the source archive, as [releases](docs/notes/releases.md) describes.

## Not planned

What Sungma-check will not do, this year or later, is listed here as it's decided.
