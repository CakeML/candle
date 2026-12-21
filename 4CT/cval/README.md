# 4CT/cval: the Four Colour Theorem by cv evaluation (Candle)

`make_cv.ml` proves the same theorems as `../make.ml`, `FOUR_COLOR` to
`FOUR_COLOR_MAP_EXPLICIT`, with the computations of Part 1 (section G)
and Part 2 done by cv evaluation instead of call-by-value and
eval_compile: the definitions are translated into functions over cval by
the cv translator of `candle/cval` (a port of HOL4's cv_compute) and
evaluated by Candle's `Kernel.compute`.  It runs in Candle only.

With the same load path as `../make.ml`:

    loadt "4CT/cval/make_cv.ml";;

## Files

The cv development:

| File | Contents |
|---|---|
| `part2_cv.ml` | `check_reducible` translated to cv code, using the proved equations of `../part2_eval.ml` where a definition does not translate as it stands |
| `part2_cv_pre.ml` | the preconditions of that translation, for every configuration whose program is cubic |
| `part2_cv_run.ml` | `p2cv_run_indices`: `\|- check_reducible cfNNN <=> T` for each configuration, in `p2cv_results` |
| `part1_cv_quiz.ml` | the quiz tree by cv evaluation: `the_quiz_tree = <its value>` |
| `part1_cv_redpart.ml` | `redpart` and `check_dbound1` translated; `P1CV_THE_DBOUND1_CHECK` |
| `part1_cv_present.ml` | the interpreter of the presentation scripts, its side conditions by cv evaluation |
| `part1_cv_presentations.ml` | `p1cv_exclude5` .. `p1cv_exclude11` |

Copies of files in `../`, under the same names.  Each is identical to its
original except at the lines marked `cval:` (`grep -n 'cval:' *.ml`;
`diff ../four_color.ml four_color.ml`):

| File | Its change |
|---|---|
| `unavoidability.ml` | the cv files in place of `../redpart_eval.ml` and `../presentations.ml`, and `THE_DBOUND1_CHECK`, `exclude5` .. `exclude11` bound to their cv theorems, which have the same statements |
| `four_color.ml` | needs `cval/unavoidability.ml` |
| `four_color_planar.ml` | needs `cval/four_color.ml` |
| `four_color_map.ml` | needs `cval/four_color_planar.ml` |
| `part2_final.ml` | needs `cval/four_color.ml` and `part2_cv_run.ml`, with `p2_run_indices` and `p2_results` bound to the cv driver's |

The proofs in the copies are therefore the proofs of `../`.  The copies
exist because `needs` records files by path: a file that needs a replaced
file has to be replaced too, up to the forms of the theorem that
`make_cv.ml` assembles.  When one of the originals changes, copy it again
and reapply its marked change.

## What is loaded from `../`

Everything `../make.ml` loads except the computations this folder replaces
(`redpart_eval.ml`, `presentations.ml`, `present_eval.ml`, `par_hook.ml`,
`part2_compiled.hl`, `part2_run.ml`) and the files that need them, which
are copied here.  `../quiztree_eval.ml` is still loaded, by
`../part2_eval.ml`, so its call-by-value evaluation of the quiz tree runs
as well.

In Candle, `FOURCOLOR_CONFIGS` has no effect (`Sys.getenv` raises
`Not_found`), so `make_cv.ml` evaluates all 633 configurations; for part
of them, load `part2_cv_run.ml` and call `p2cv_run_indices`.
