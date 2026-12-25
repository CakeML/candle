# The Candle Interactive Theorem Prover

This repository contains the Candle theorem prover sources. The repository is a
fork of John Harrison's HOL Light sources (based on the commit
a2a2741e6cb8cb6e1c1cc1170e877b31132d3f89), which are available in the repository
here: [https://github.com/jrh13/hol-light](https://github.com/jrh13/hol-light).
The original README of this repository can be found [here](README.hol-light).

This repository differs from the original HOL Light repository in that a few
files have been patched to work with the Candle theorem prover. The files
required to run Candle, including its OCaml compatibility layer and its OCaml
parser, are in [candle/](candle/).

- The CakeML project homepage: [www.cakeml.org](www.cakeml.org)
- The Candle homepage:         [www.cakeml.org/candle](www.cakeml.org/candle)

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

