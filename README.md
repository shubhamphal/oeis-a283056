# oeis-a283056

Lean 4 formalization and accompanying paper proving the exact formula for
[OEIS sequence A283056](https://oeis.org/A283056) (introduced by Dmitry Kamenetsky on February 27,
2017 and extended through $a(49)$ by Peter Exley on June 7, 2026): for every integer $n \ge 1$, the
least cardinality of a polyomino in $\mathbb{Z}^2$ admitting a finite $4$-connected hole of size $n$
is $a(n) = 2 \lceil 2 \sqrt{n} \rceil + 3 = 2 \lfloor \sqrt{4 n - 1} \rfloor + 5$.

## Main results

All definitions and proofs live in `OeisA283056.lean` (namespace `OeisA283056`):

- `isHole_iff_complement_component`, `ceil_two_sqrt_eq_nat_sqrt`, `min_polyomino_perimeter`,
  `oeis_a283056`, `minEnclosingSize_eq_and_odd`, `minEnclosingSize_initial_fifty`, and
  `dual_max_enclosed_hole`: complement-component equivalence, minimal polyomino perimeter
  $2 \lceil 2 \sqrt{n} \rceil$, exact minimum enclosing size $2 \lceil 2 \sqrt{n} \rceil + 3$, all
  fifty values $a(0), \ldots, a(49)$, and the dual maximum hole size
  $\lfloor \lfloor (m - 3) / 2 \rfloor^2 / 4 \rfloor$ for $m \ge 7$.
- `extremal_enclosing_iff`, `orthogonallyConvex_corona8_structure`, `extremal_corona_bridge_law`,
  and `three_bridge_classification_and_spectrum`: five-condition extremal rigidity, $2$-regular
  $8$-corona decomposition, exact bridge count $3 + c(H)$, and classification of three-bridge hole
  sizes (minimum $4$ on all primes $p \ge 5$, unbounded maximum).
- `min_multi_hole_size`, `multiHole_fragmentation_gap`, and
  `two_hole_subadditivity_and_lpocket`: exact multi-hole total-area law for all $n \ge 2$,
  universal $\{2, 3\}$ gap over $a(n)$, and strict corner L-pocket improvement
  $a_2(m^2 - 3, 1) = 4 m + 5 < 4 m + 7$ for $m \ge 4$.
- `min_cyclic_enclosing_size`, `min_strong_enclosing_size`, and `min_king_enclosing_size`: exact
  cyclic and strong Jordan threshold $2 \lceil 2 \sqrt{n} \rceil + 4$ and $8$-connected polyplet
  threshold $\lceil \sqrt{8 n - 4} \rceil + 2$.
- `polycubeCavitySizes_two_eq`, `min_polycube_orthotope_cavity`,
  `min_polycube_unit_and_domino_cavity`, `polycube_cavity_loomis_whitney_lower`,
  `polycube_dim3_rhombic_dodecahedron`, and `polycube_dimensional_phase_transition`: exact
  $\mathbb{Z}^d$ orthotope, unit ($4 d - 1$), and domino ($6 d - 3$) cavities, discrete
  Loomis-Whitney lower bound $2 n^{(d - 1)/d}$, stitched rhombic dodecahedra with ratio
  $\to 3 \cdot 2^{1/3}$ in $\mathbb{Z}^3$, and the $d \ge 3$ sub-surface-area phase transition.

## Repository layout

- `OeisA283056.lean`: self-contained definitions and proofs.
- `Challenge.lean`, `Solution.lean`, `comparator.json`: independent theorem-statement and
  comparator specification.
- `paper/oeis_a283056.tex`, `paper/oeis_a283056.pdf`: mathematical exposition.
- `formalization.yaml`: formalization metadata (schema v0.4).

## Build and verification

```sh
lake exe cache get
lake build
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
```

## License

Apache-2.0 (see `LICENSE`).
