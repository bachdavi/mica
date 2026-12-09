# <img src="assets/mica-icon-black.png#gh-light-mode-only" alt="" width="40" align="absmiddle"><img src="assets/mica-icon-white.png#gh-dark-mode-only" alt="" width="40" align="absmiddle"> mica
Mica is a declarative language for decision problems.

## Installation

Mica is implemented in Zig and requires Zig 0.17. Clone this repository and then run `zig build`. It will produce the `mica` binary in `zig-out/bin/`. `mica --help` will show the available commands. We don't have any prebuilt binaries, so you need to build it yourself.

## Documentation

The `mica` binary contains documentation, cheat sheets and skills. There is also a list of examples in the `examples/` directory of this repository. Feel free to try out any of them to get a feel for the Mica syntax and how it works.

## Solvers

HiGHS is bundled in the binary and available by default. We also support Gurobi. To use Gurobi you need a Gurobi license, and the Gurobi library also needs to be available on your system. If you install Gurobi via Python or Julia, that will also install the Gurobi library in the right place.
