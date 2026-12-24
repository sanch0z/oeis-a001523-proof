# Counting weakly unimodal compositions

A proof for review of Chaz Reid's 26 November 2026 conjecture in [A001523](https://oeis.org/A001523) involving [A342528](https://oeis.org/A342528).

For every integer n ≥ 2, A(n) − A(n−1) = B(n−1). Here A counts weakly unimodal ordered compositions and B counts ordered compositions satisfying xᵢ ≥ xᵢ₊₂. Equal parts are allowed. A plateau carries no marked peak.

[English note](Reid-EN.pdf) · [Русский текст](Reid-RU.pdf) · [Lean source](Reid.lean) · [Verification output](verification.txt)

## Reproduce the formal check

Use Lean 4.19.0. The file imports only Std. No Mathlib or project build is needed.
With elan installed, run in this directory (the lean-toolchain file selects the version).

```sh
lean --version
lean -DwarningAsError=true Reid.lean
```

A successful run exits with code zero. The four axiom reports should list only propext, Classical.choice and Quot.sound. The last line of verification.txt records the SHA-256 digest of the Lean file, obtained separately with `sha256sum Reid.lean`.

## What to inspect

- `Part`, `Unimodal`, `Alternating` operate on ordinary lists of natural numbers. Part requires strict positivity and weak decrease. A split into increasing and decreasing pieces permits either comparison at their join. The canonical cut is proved separately. The lemma `alternating_iff` checks the distance-two definition.
- `Lists` means a complete enumeration without duplicates. `card_eq` proves that every such enumeration has the prescribed size. `finite_compositions` proves both original predicates have finite enumerations. No numerical terms are assumed.
- `count_A` uses the unique first maximum cut. `count_B`, `tr_spec` and `count_V` implement interleaving and Ferrers conjugation. In every ordered pair the right side is stored first.
- `single_up`, `single_down`, `repeat_up`, `repeat_down` prove the inverse maps. The two images are counted separately. `pair_count` adds them.
- `Reid.reid_add` and `Reid.reid` establish the additive and original difference forms. `Reid.shift` establishes the threshold identity. `Reid.reid_via_shift` gives a second derivation sharing the encoding lemmas.
- The two notes can be rebuilt with Typst using `typst compile Reid-EN.typ` and `typst compile Reid-RU.typ`. Fonts used include Manrope, Lora and Liberation Mono.

## Scope and attribution

This note and code were prepared with ChatGPT. The conjecture is credited to Chaz Reid. The equality also appears as a finite match on [Sequence Machine](https://sequencedb.net/index.html?p=7&s=%21linear). The A342528 entry includes Andrew Howroyd's generating function using two partition lengths. The argument here is self-contained. No claim is made that the proof or its generalization is the first in the literature. Independent feedback on the match between the definitions and the OEIS entries, and any earlier references, is welcome.
