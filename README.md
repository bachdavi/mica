# <img src="assets/mica-icon-black.png#gh-light-mode-only" alt="" width="40" align="absmiddle"><img src="assets/mica-icon-white.png#gh-dark-mode-only" alt="" width="40" align="absmiddle"> mica
Mica is a declarative language for decision problems. 

> **Status:** Mica is at version 0.1.0 and under active development. Expect bugs and
> rough edges. You are more than welcome to try it out.

## Installation

Mica is implemented in Zig and requires Zig 0.17. Clone this repository and
then run `zig build`. It will produce the `mica` binary in `zig-out/bin/`.
`mica --help` will show the available commands.

If you want to try it out, you can run it in a browser here
[playground](https://bachdavi.github.io/mica/).

## Documentation

The `mica` binary contains documentation, cheat sheets and skills. There is
also a list of examples in the `examples/` directory of this repository. Feel
free to try out any of them to get a feel for the Mica syntax and how it works.

## Solvers

HiGHS is bundled in the binary and available by default. We also support
Gurobi. To use Gurobi you need a Gurobi license, and the Gurobi library needs
to be available on your system.
