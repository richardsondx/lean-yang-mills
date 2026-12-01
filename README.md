# lean-yang-mills

[![Lean](https://github.com/richardsondx/lean-yang-mills/actions/workflows/lean.yml/badge.svg)](https://github.com/richardsondx/lean-yang-mills/actions/workflows/lean.yml)
[![Lean 4](https://img.shields.io/badge/Lean-v4.36.0-blue)](https://github.com/leanprover/lean4/releases/tag/v4.36.0)
[![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg)](https://opensource.org/licenses/MIT)


The verified floor for the Yang-Mills mass gap work in Lean. This repo holds
what is proved so far, and it names what is still open.

## The honest headline

The Yang-Mills mass gap is an unsolved Clay Millennium Problem. It is NOT
proved here. No file in this repo proves that a quantum Yang-Mills theory
exists on four-dimensional space, and no file here proves a mass gap for such
a theory.

The continuum limit is open. It is the blocking step. The real mass gap run
named 45 missing pieces under 7 path steps, and the continuum limit is the
step that blocks the rest. Until a limit exists, there is no theory to prove
a gap for.

## Files

### lean/RealMassGap.lean (219 lines)

What it proves: it states the full Clay Yang-Mills existence and mass gap
problem as a definition in Lean, with gauge content attached. It defines a
spectral gap over natural-number energies. It proves a gap in a finite
two-state toy model. It proves a free massive scalar field has a gap. It
proves any theory that meets the Clay statement has a gap.

What it does not prove: it does not prove the Yang-Mills mass gap. It does
not build a four-dimensional interacting theory. It does not supply the
Wightman or Osterwalder-Schrader axioms. The `wightman`, `os`, and
`wilsonLimit` fields are abstract Props. They name what must be proved, they
do not prove it. No witness for the Clay statement exists in this file.

It compiles with exit 0 under Lean 4.23.0, core Lean only, no Mathlib. It
holds no `sorry` and no `admit`. Energies and the gap constant are natural
numbers, because core Lean has no order on the reals without imports. The
gap logic is exact, the energy scale is not.

### lean/MassGapReal.lean (353 lines, 19 theorems)

What it proves: it keeps everything RealMassGap.lean proves, and it adds 9
general spectral-gap lemmas. A smaller positive gap constant also works. A
gap holds for a disjoint sum of state spaces, with the gap the minimum of the
two gaps. A gap transfers to a dominated energy function whose zero set
matches. A gap pulls back along any reindexing map. A gap isolates the
zero-energy states.

What it does not prove: it proves a gap only for a toy model, a free scalar
field, and an abstract Clay-shaped theory. No concrete Yang-Mills theory
exists to instantiate it, so this file proves no gap for Yang-Mills.

It compiles with exit 0 under Lean 4.23.0, core Lean only, no Mathlib. It
holds no `sorry` and no `admit`. 15 of the 19 theorems depend on no axioms.
The other 4 depend only on the standard axioms `propext`,
`Classical.choice`, and `Quot.sound`.

### lean/PPhi2.lean (309 lines)

What it proves: it proves a finite two-site lattice version of a P(phi)2
model. Sites are Booleans, fields are integers, the interaction is
P(x) = x^4 - x^2 at each site. It proves the total action is non-negative,
the vacuum is unique, and a positive gap holds on this finite lattice.

What it does not prove: PPhi2 is a scalar model, not Yang-Mills. It does not
prove the continuum P(phi)2 theory. It does not prove the
Osterwalder-Schrader axioms. It does not prove a four-dimensional mass gap.

It comes from
[richardsondx/mathematical-verification](https://github.com/richardsondx/mathematical-verification)
(`05-yang-mills-mass-gap/PPhi2.lean`), fetched live and byte-checked on
29 Nov 2026.

## The axioms, stated elsewhere

The Wightman axioms and the Osterwalder-Schrader axioms are stated in
[lean-geometry-pde](https://github.com/richardsondx/lean-geometry-pde)
(checklist item: Wightman axioms and Osterwalder-Schrader stated, mass gap
defined, judge DONE 28 Nov 2026). This repo does not restate them. Its files
carry only abstract Prop fields where the axioms belong.

## The OpenAI import is unverified

A large OpenAI Yang-Mills corpus (9,477 files) exists in public, and its
import is in progress. It is unverified. It has not been imported, rebuilt,
or checked against the statement in this repo. It claims existence only. It
does not prove limit uniqueness, and it does not prove a gap. Nothing in
this repo comes from that import, and no import file is included here.

## How to check

- Lean 4.23.0, core Lean only, no Mathlib.
- `lean lean/RealMassGap.lean` exits 0.
- `lean lean/MassGapReal.lean` exits 0.
- `sha256sum` values are recorded in the run record for
  handover-physics-in-lean-ym-repo-2026-11-29.

## License

MIT. See LICENSE.
