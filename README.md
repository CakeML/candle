# The Candle Interactive Theorem Prover

This repository contains the Candle theorem prover sources. The repository is a
fork of John Harrison's HOL Light sources (based on the commit
c5a0d88b2d138039a37a7656c879bacaaab98c5c), which are available in the repository
here: [https://github.com/jrh13/hol-light](https://github.com/jrh13/hol-light).
The original README of this repository can be found [here](README.hol-light).

This repository differs from the original HOL Light repository in that a few
files have been patched to work with the Candle theorem prover. The files
required to run Candle, including its OCaml compatibility layer and its OCaml
parser, are in [candle/](candle/).

- The CakeML project homepage: [cakeml.org](https://cakeml.org)
- The Candle homepage:         [cakeml.org/candle](https://cakeml.org/candle)

# Features

- Candle is a verified implementation of HOL Light, and comes with a mechanized
  end-to-end soundness result which encompasses the entire theorem proving system.
  Read our ITP'22 paper on Candle for more information: [Candle: A Verified Implementation of HOL Light](https://drops.dagstuhl.de/opus/volltexte/2022/16712/pdf/LIPIcs-ITP-2022-3.pdf).
- Candle comes with a fast in-logic computation primitive: see
  [candle/compute.ml](candle/compute.ml).

# Requirements and Installation

Candle requires the CakeML compiler. The latest release of the compiler can be
found [here](https://github.com/CakeML/cakeml/releases).

The CakeML compiler requires an x86_64 or AArch64 machine running Linux or
macOS, with a C compiler and make.
The CakeML compiler's C runtime (`basis_ffi.c`) needs a patch to work with Candle.
Please see [build-instructions.sh](build-instructions.sh) for instructions on
how to do this. You can also run

    $ ./build-instructions.sh

from the shell, which will download the CakeML compiler using curl, patch it,
and set up the files Candle boots from. After this, you can run Candle by
writing:

    $ ./candle.sh

from the shell. Then, load the HOL Light sources by writing:

    #use "hol.ml";;

into the REPL.

# Compatibility and Porting

Candle loads all of HOL Light's core ([hol_lib.ml](hol_lib.ml)), the help
system and the theorem database; see [candle/hol.ml](candle/hol.ml), which
Candle loads in place of [hol.ml](hol.ml). `help` itself fails, since Candle
cannot list a directory (`Sys.readdir` raises).

Most proof scripts that contain tactic proofs will be accepted by Candle with no
changes. However, because Candle runs on CakeML (not OCaml), there are some
things that Candle does differently, notably:

- CakeML does not generalise a function defined by a local `let`, so it cannot
  be used at two types. Candle generalises the local `let`s that begin the
  right side of a top-level `let`, when they define values such as functions
  and the expression after them is also such a value.
- The polymorphic comparison `compare`, and `<`, `<=`, `>`, `>=`, `min` and
  `max` built on it, is CakeML's. Its order agrees with OCaml's on integers,
  strings, characters, booleans, unit, and tuples, lists, options and datatypes
  built from them without record arguments (HOL types, terms and theorems
  included). It differs on floats, on nums (compare them with `compare_num` and
  `</`) and on records, whose fields CakeML compares in name order.
- `=` compares references, arrays and records with mutable fields by identity,
  not by contents.
- `needs`, `loads`, `loadt` and `#use` are reserved syntax, not functions. Each
  must be a top-level phrase of its own, such as `needs "file.ml";;`, so they
  cannot be used inside an expression or a module, redefined, or passed as
  values.
- Labelled and optional arguments (`~x`, `?x`) are supported for a function that
  a `let` of its own binds to a name, but not in `let rec`, in
  `let ... and ...` or in types. A label can only be given to such a function,
  called by that name.
- Functors and first-class modules are not supported. `let module M = ... in`
  is supported in a chain of local `let`s forming the whole right side of a
  top-level `let`.

# Larger Developments

The [hol-light-family](https://github.com/hol-light-family/) projects contain large-scale HOL Light developments which can be made to run on Candle.
Some need small edits, which we have collected into forks that closely track their upstream repositories.

## Setting up Candle

### Code and data buffer
The larger developments, particularly Fermat, may require a large code and data buffer to support CakeML's dynamic evaluation.

Set the following in `build-instructions.sh` to increase the buffers to 1.5GB before running the script to build Candle:

    DATA_BUFFER_SIZE=1610612736
    CODE_BUFFER_SIZE=1610612736

This only works on x86_64; on AArch64 the code buffer is limited to around 100 MB.
We have only tested the larger developments on x86_64.

### Heap and stack sizes
Many of the developments require a larger stack and heap, which CakeML allocates when it starts.
Both sizes are in MB, and the default for each is 1024.
We suggest launching Candle with a 4GB stack and a large heap, for example:

    $ CML_STACK_SIZE=4000 CML_HEAP_SIZE=16000 ./candle.sh

See the table below for the heap sizes that we used.
We have not attempted to minimize these values.

## Running Candle on the developments

Clone one of the (forked) developments into a folder, e.g., `hol-light-family/Horned_Sphere` in this directory, and start Candle with the indicated heap.

Then, for example for Horned_Sphere, write:

    #use "hol.ml";;
    Cakeml.loadPath := ["hol-light-family/Horned_Sphere"; "."];;
    loadt "check.ml";;

After some time, you should get:

    val it = |- forall G L D C P A s s' a theta theta0 gamma.
           template G L D C P A s s' a theta theta0 gamma
           ==> hooked A (genP s P) (genC s C) (genG s G)
               (genL s L) (genD s D) (gena s' a)
               (gentheta s' theta) theta0 gamma: thm
    ...
    HORNED_SPHERE_CHECK_DONE
    val it = (): unit
    - Finished loading hol-light-family/Horned_Sphere/check.ml

## Known working developments

| Development | File to load | Heap (MB) | Time |
|---|---|---|---|
| [Horned_Sphere](https://github.com/hol-light-family/Horned_Sphere) | `check.ml` | 16000 | < 15 min |
| [Navier_Stokes](https://github.com/hol-light-family/Navier_Stokes) | `audit/check.ml` | 16000 | < 15 min |
| [catalan-is-irrational](https://github.com/tanyongkiam/catalan-is-irrational) (fork) | `make.ml` | 16000 | < 15 min |
| [SquarePacking](https://github.com/tanyongkiam/SquarePacking) (fork), n = 5 | `n5/make.ml` | 16000 | < 15 min |
| SquarePacking, n = 10 | see [n10/README.md](https://github.com/tanyongkiam/SquarePacking/blob/main/n10/README.md) | 16000 | < 1 h |
| SquarePacking, n = 12 | see [n12/README.md](https://github.com/tanyongkiam/SquarePacking/blob/main/n12/README.md) | 30000 | < 1 h |
| [LightCake](https://github.com/tanyongkiam/LightCake) (fork) | `check.ml` | 26000 | < 1 h |
| [Poincare](https://github.com/tanyongkiam/Poincare) (fork) | `audit/check.ml` | 40000 | < 1 h |
| [Fermat](https://github.com/tanyongkiam/Fermat) (fork) | `check.ml` | 40000 | 1-2 h |
| [ATG](https://github.com/tanyongkiam/ATG) (fork) | `check.ml`, then `H10/check_undecidability.ml` | 40000 | 1-2 h |
| [Flyspeck](https://github.com/tanyongkiam/Flyspeck) (fork) | see [its README](https://github.com/tanyongkiam/Flyspeck#loading-on-candle) | 40000 | 1-2 h |

