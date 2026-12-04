module

public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Positivity

/-!
# Minimum Polyominoes Enclosing Holes, Extremal Rigidity, Multi-Hole Nesting, and Polycubes

Sequence A283056 in the On-Line Encyclopedia of Integer Sequences (introduced by Dmitry
Kamenetsky on Feb. 27, 2017 and extended through `a(49)` by Peter Exley on Mar. 25 and
Jun. 7, 2026) asks for the smallest cardinality `a(n)` of a polyomino in `ℤ × ℤ` admitting a
hole of size `n` (with `a(0) = 0`). Kamenetsky conjectured that `a(n) = A027709(n) + 3 =
2 * ⌈2 * √n⌉₊ + 3` for every `n ≥ 1`, where `A027709(n) = 2 * ⌈2 * √n⌉₊` is the minimum edge
perimeter of an `n`-cell polyomino, and Exley proposed that every optimal hole has a
four-component corona bridged by three extra cells.

We prove Kamenetsky's conjecture unconditionally for all `n ≥ 1` and develop a complete five-part
extremal theory of cavity-enclosing lattice animals:

1. **Exact resolution of OEIS A283056 and dual quarter-square law**: We establish the exact
   equivalence between `IsHole` and finite `4`-connected complementary components, give a
   self-contained proof of the Harary-Harborth perimeter formula `A027709(n) = 2 * ⌈2 * √n⌉₊`,
   prove `minEnclosingSize n = 2 * ⌈2 * √n⌉₊ + 3 = 2 * Nat.sqrt (4 * n - 1) + 5` for every
   `n ≥ 1` (verifying all `50` tabulated entries `a(0), ..., a(49)` and strict oddness), and
   solve the dual maximum-hole problem `maxEnclosedHole m = ((m - 3) / 2) ^ 2 / 4` for `m ≥ 7`
   (with no holes for `m ≤ 6`).
2. **Extremal rigidity and corona-bridge cancellation**: We give a necessary and sufficient
   structural characterization of all extremal pairs `(P, H)`, prove that the `8`-corona of any
   orthogonally convex polyomino `H` is a `2`-regular `4`-graph of size `2 * (xSpan H + ySpan H)
   + 4` in which `corona8 H \ corona4 H` is a `4`-independent set of size `4 + concaveCount H`,
   and deduce `(corona4 H).card + concaveCount H = 2 * ⌈2 * √n⌉₊`, `(P \ corona4 H).card =
   3 + concaveCount H`, and `numComponents4 (corona4 H) = 4 + concaveCount H`. In particular, a
   three-bridge extremal polyomino exists if and only if `n = w * l` with `w + l = ⌈2 * √n⌉₊`,
   so every prime `p ≥ 5` forces at least `4` bridge cells and `5` corona components, while the
   maximum extremal bridge count is unbounded.
3. **Exact zero-exception multi-hole law and L-pocket nesting**: For every `n ≥ 2`, the least
   size of a polyomino admitting at least two holes of total area `n` is `2 * s(n - 1) + 7` when
   `n - 1` is a quarter-square (`q ^ 2` or `q * (q + 1)`) and `s(n + 2) + s(n - 1) + 5`
   otherwise (`s(k) = ⌈2 * √k⌉₊`), yielding an exact `{2, 3}` fragmentation penalty over
   `minEnclosingSize n`, strict two-hole subadditivity with saving at least `3`, and the infinite
   L-pocket family `a₂(m ^ 2 - 3, 1) = 4 * m + 5 < 4 * m + 7` (`m ≥ 4`) strictly beating all
   horizontal or vertical side-by-side rectangular partitions.
4. **Exact connectivity-variant matrix**: Both cyclic (`2`-edge/non-tree) enclosure and strong
   Jordan (`8`-connected hole) enclosure have exact minimum `2 * ⌈2 * √n⌉₊ + 4` for all `n ≥ 1`,
   whereas relaxing the enclosing set to an `8`-connected polyplet around a `4`-connected hole
   collapses the leading constant by `√2` to the exact value `kingEnclosingFormula n =
   ⌈√(8 * n - 4)⌉₊ + 2` for all `n ≥ 1`, proved directly via a telescoping bipartite Minkowski
   shift and Aztec-diamond spiral holes (cf. Sieben 2008 and OEIS A261491).
5. **Higher-dimensional `ℤ^d` polycube cavities and the `d ≥ 3` phase transition**: For all
   `d ≥ 2`, a signed-axis spanning-tree filtration determines the exact minimum polycube
   enclosing any orthotope `∏ᵢ [0, Lᵢ)` as `orthotopeSurface L + (2 * d - 1)`, yielding exact
   unit-cavity size `4 * d - 1` and domino-cavity size `6 * d - 3` (cf. OEIS A399136 for `d = 3`),
   alongside the universal discrete Loomis-Whitney lower bound `2 * n ^ ((d - 1) / d)`. In sharp
   contrast to `d = 2`, explicit stitched discrete rhombic dodecahedra in `ℤ^3` enclose cavities
   of size `16 * k ^ 3 + 12 * k ^ 2 + 4 * k + 1` using only `6 * (2 * k + 1) * (2 * k + 3)` cells
   (asymptotic constant `3 * 2 ^ (1 / 3) ≈ 3.7798 < 6`, strictly below `6 * n ^ (2 / 3)` for all
   `k ≥ 3`), and prism lifts show that in every dimension `d ≥ 3` the normalized minimum reaches
   `2 * d - 6 + 3 * 2 ^ (1 / 3) < 2 * d - 2`, strictly breaking the hypercubic surface barrier
   `2 * d * n ^ ((d - 1) / d)`.
-/

@[expose] public section

namespace OeisA283056

/-! ### Core definitions -/

/-- Edge-adjacency (`4`-adjacency) on the square lattice `ℤ × ℤ`. -/
def Adj4 (p q : ℤ × ℤ) : Prop :=
  (p.1 - q.1).natAbs + (p.2 - q.2).natAbs = 1

/-- King-move adjacency (`8`-adjacency, edge or corner) on the square lattice `ℤ × ℤ`. -/
def Adj8 (p q : ℤ × ℤ) : Prop :=
  p ≠ q ∧ max (p.1 - q.1).natAbs (p.2 - q.2).natAbs = 1

/-- The four edge-neighbors of a cell `p ∈ ℤ × ℤ`. -/
def neighbors4 (p : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  {(p.1 + 1, p.2), (p.1 - 1, p.2), (p.1, p.2 + 1), (p.1, p.2 - 1)}

/-- The eight edge-or-corner neighbors of a cell `p ∈ ℤ × ℤ`. -/
noncomputable def neighbors8 (p : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (p.1 - 1) (p.1 + 1) ×ˢ Finset.Icc (p.2 - 1) (p.2 + 1)).erase p

/-- A finite subset `S ⊆ ℤ × ℤ` is `4`-connected if any two cells of `S` are joined by a finite
`Adj4`-walk inside `S`. -/
def IsFourConnected (S : Finset (ℤ × ℤ)) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, Relation.ReflTransGen (fun u v => u ∈ S ∧ v ∈ S ∧ Adj4 u v) p q

/-- A finite subset `S ⊆ ℤ × ℤ` is `8`-connected if any two cells of `S` are joined by a finite
`Adj8`-walk inside `S`. -/
def IsEightConnected (S : Finset (ℤ × ℤ)) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, Relation.ReflTransGen (fun u v => u ∈ S ∧ v ∈ S ∧ Adj8 u v) p q

/-- A polyomino is a finite nonempty `4`-connected subset of `ℤ × ℤ`. -/
def IsPolyomino (P : Finset (ℤ × ℤ)) : Prop :=
  P.Nonempty ∧ IsFourConnected P

/-- A polyplet (pseudo-polyomino or king-animal) is a finite nonempty `8`-connected subset of
`ℤ × ℤ`. -/
def IsPolyplet (P : Finset (ℤ × ℤ)) : Prop :=
  P.Nonempty ∧ IsEightConnected P

/-- A hole of a finite lattice set `P ⊆ ℤ × ℤ` is a finite `4`-connected component `H` of the
complement `(ℤ × ℤ) \ P`. -/
def IsHole (P H : Finset (ℤ × ℤ)) : Prop :=
  Disjoint P H ∧ IsPolyomino H ∧ ∀ u ∈ H, ∀ v : ℤ × ℤ, Adj4 u v → v ∈ H ∨ v ∈ P

/-- A strong (Jordan) hole of `P ⊆ ℤ × ℤ` is a finite `8`-connected component `H` of `(ℤ × ℤ) \ P`
(no diagonal escape through corners of `P`). -/
def IsStrongHole (P H : Finset (ℤ × ℤ)) : Prop :=
  Disjoint P H ∧ IsPolyplet H ∧ ∀ u ∈ H, ∀ v : ℤ × ℤ, Adj8 u v → v ∈ H ∨ v ∈ P

/-- The `4`-connected component of a cell `p ∉ P` in the complement `(ℤ × ℤ) \ P`, as a subset of
`ℤ × ℤ`. -/
def complementComponent4 (P : Finset (ℤ × ℤ)) (p : ℤ × ℤ) : Set (ℤ × ℤ) :=
  {q : ℤ × ℤ | Relation.ReflTransGen (fun u v => u ∉ P ∧ v ∉ P ∧ Adj4 u v) p q}

/-- Directed unit-edge boundary `{(u, v) | u ∈ S, v ∉ S, Adj4 u v}` of `S ⊆ ℤ × ℤ`. -/
def directedBoundary (S : Finset (ℤ × ℤ)) : Finset ((ℤ × ℤ) × (ℤ × ℤ)) :=
  (S.biUnion fun u => (neighbors4 u).image fun v => (u, v)).filter fun e => e.2 ∉ S

/-- Directed internal adjacencies `{(u, v) | u ∈ S, v ∈ S, Adj4 u v}` of `S ⊆ ℤ × ℤ` (twice the
number of undirected internal edges of the induced `4`-adjacency graph). -/
def directedInternal (S : Finset (ℤ × ℤ)) : Finset ((ℤ × ℤ) × (ℤ × ℤ)) :=
  (S.biUnion fun u => (neighbors4 u).image fun v => (u, v)).filter fun e => e.2 ∈ S

/-- Edge perimeter of a finite lattice set `S ⊆ ℤ × ℤ`, counting unit boundary edges. -/
def edgePerimeter (S : Finset (ℤ × ℤ)) : ℕ :=
  (directedBoundary S).card

/-- A polyomino `P` is a tree polyomino if its induced `4`-adjacency graph has `|P| - 1` edges. -/
def IsTreePolyomino (P : Finset (ℤ × ℤ)) : Prop :=
  IsPolyomino P ∧ (directedInternal P).card + 2 = 2 * P.card

/-- A polyomino `P` is cyclic (non-tree) if its induced `4`-adjacency graph has at least `|P|`
edges. -/
def IsCyclicPolyomino (P : Finset (ℤ × ℤ)) : Prop :=
  IsPolyomino P ∧ 2 * P.card ≤ (directedInternal P).card

/-- Orthogonal convexity (hv-convexity) on `ℤ × ℤ`: every horizontal row slice and every vertical
column slice is a contiguous integer interval. -/
def IsOrthogonallyConvex (S : Finset (ℤ × ℤ)) : Prop :=
  (∀ x y₁ y₂ y : ℤ, (x, y₁) ∈ S → (x, y₂) ∈ S → y₁ ≤ y → y ≤ y₂ → (x, y) ∈ S) ∧
    (∀ y x₁ x₂ x : ℤ, (x₁, y) ∈ S → (x₂, y) ∈ S → x₁ ≤ x → x ≤ x₂ → (x, y) ∈ S)

/-- Horizontal bounding-box width `max_x - min_x + 1` of `S ⊆ ℤ × ℤ` (`0` if `S = ∅`). -/
def xSpan (S : Finset (ℤ × ℤ)) : ℕ :=
  if h : S.Nonempty then
    ((S.image Prod.fst).max' (h.image Prod.fst) -
      (S.image Prod.fst).min' (h.image Prod.fst)).toNat + 1
  else 0

/-- Vertical bounding-box height `max_y - min_y + 1` of `S ⊆ ℤ × ℤ` (`0` if `S = ∅`). -/
def ySpan (S : Finset (ℤ × ℤ)) : ℕ :=
  if h : S.Nonempty then
    ((S.image Prod.snd).max' (h.image Prod.snd) -
      (S.image Prod.snd).min' (h.image Prod.snd)).toNat + 1
  else 0

/-- The `4`-corona (site boundary) `{v ∉ H | ∃ u ∈ H, Adj4 u v}` of `H ⊆ ℤ × ℤ`. -/
def corona4 (H : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  H.biUnion neighbors4 \ H

/-- The `8`-corona (Moore boundary) `{v ∉ H | ∃ u ∈ H, Adj8 u v}` of `H ⊆ ℤ × ℤ`. -/
noncomputable def corona8 (H : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) :=
  H.biUnion neighbors8 \ H

/-- Number of `4`-neighbors of `v` lying inside `S`. -/
def deg4In (S : Finset (ℤ × ℤ)) (v : ℤ × ℤ) : ℕ :=
  ((neighbors4 v).filter (· ∈ S)).card

/-- Number of concave corners of `H`: cells of `corona4 H` edge-adjacent to exactly two cells of
`H`. -/
def concaveCount (H : Finset (ℤ × ℤ)) : ℕ :=
  ((corona4 H).filter fun v => deg4In H v = 2).card

/-- The family of `4`-connected components of a finite lattice set `S ⊆ ℤ × ℤ`. -/
noncomputable def components4 (S : Finset (ℤ × ℤ)) : Finset (Finset (ℤ × ℤ)) :=
  S.image fun p =>
    @Finset.filter (ℤ × ℤ)
      (fun q => Relation.ReflTransGen (fun u v => u ∈ S ∧ v ∈ S ∧ Adj4 u v) p q)
      (fun _ => Classical.propDecidable _) S

/-- Number of `4`-connected components of `S ⊆ ℤ × ℤ`. -/
noncomputable def numComponents4 (S : Finset (ℤ × ℤ)) : ℕ :=
  (components4 S).card

/-- Set of cardinalities of polyominoes admitting a hole of size `n`. -/
def enclosingSizes (n : ℕ) : Set ℕ :=
  {m : ℕ | ∃ P H : Finset (ℤ × ℤ), IsPolyomino P ∧ IsHole P H ∧ H.card = n ∧ P.card = m}

/-- OEIS A283056 (`offset = 0`): size of the smallest polyomino admitting a hole of size `n`,
with `minEnclosingSize 0 = 0`. -/
noncomputable def minEnclosingSize (n : ℕ) : ℕ :=
  if n = 0 then 0 else sInf (enclosingSizes n)

/-- Set of cardinalities of polyominoes admitting a family of at least two distinct holes whose
sizes sum to `n`. -/
def multiHoleSizes (n : ℕ) : Set ℕ :=
  {m : ℕ | ∃ (P : Finset (ℤ × ℤ)) (Hs : Finset (Finset (ℤ × ℤ))),
    IsPolyomino P ∧ (∀ H ∈ Hs, IsHole P H) ∧ 2 ≤ Hs.card ∧
      (∑ H ∈ Hs, H.card) = n ∧ P.card = m}

/-- A natural number `k` is a quarter-square (`A002620` value of the form `q ^ 2` or `q * (q + 1)`)
if it is the exact area of a balanced rectangle `q × q` or `(q + 1) × q`. -/
def IsQuarterSquare (k : ℕ) : Prop :=
  ∃ q : ℕ, k = q ^ 2 ∨ k = q * (q + 1)

/-- Closed-form minimum cardinality of a polyomino with at least two holes of total area `n ≥ 2`. -/
noncomputable def multiHoleFormula (n : ℕ) : ℕ :=
  @ite ℕ (IsQuarterSquare (n - 1)) (Classical.propDecidable _)
    (2 * ⌈2 * Real.sqrt ((n - 1 : ℕ) : ℝ)⌉₊ + 7)
    (⌈2 * Real.sqrt ((n + 2 : ℕ) : ℝ)⌉₊ + ⌈2 * Real.sqrt ((n - 1 : ℕ) : ℝ)⌉₊ + 5)

/-- Set of cardinalities of polyominoes admitting two distinct holes of prescribed sizes `n₁` and
`n₂`. -/
def twoHoleSizes (n₁ n₂ : ℕ) : Set ℕ :=
  {m : ℕ | ∃ P H₁ H₂ : Finset (ℤ × ℤ),
    IsPolyomino P ∧ IsHole P H₁ ∧ IsHole P H₂ ∧ H₁ ≠ H₂ ∧
      H₁.card = n₁ ∧ H₂.card = n₂ ∧ P.card = m}

/-- Set of cardinalities achievable by enclosing two holes of sizes `n₁, n₂` inside axis-separated
(horizontal or vertical side-by-side) bounding rectangles separated by a unit wall. -/
def sideBySideRectSizes (n₁ n₂ : ℕ) : Set ℕ :=
  {m : ℕ | ∃ w₁ l₁ w₂ l₂ : ℕ,
    n₁ ≤ w₁ * l₁ ∧ n₂ ≤ w₂ * l₂ ∧
      m = min (2 * (w₁ + w₂) + l₁ + l₂ + max l₁ l₂ + 4)
              (2 * (l₁ + l₂) + w₁ + w₂ + max w₁ w₂ + 4)}

/-- Set of cardinalities of cyclic (non-tree) polyominoes admitting a hole of size `n`. -/
def cyclicEnclosingSizes (n : ℕ) : Set ℕ :=
  {m : ℕ | ∃ P H : Finset (ℤ × ℤ), IsCyclicPolyomino P ∧ IsHole P H ∧ H.card = n ∧ P.card = m}

/-- Set of cardinalities of polyominoes admitting a strong (`8`-connected) hole of size `n`. -/
def strongEnclosingSizes (n : ℕ) : Set ℕ :=
  {m : ℕ | ∃ P H : Finset (ℤ × ℤ), IsPolyomino P ∧ IsStrongHole P H ∧ H.card = n ∧ P.card = m}

/-- Set of cardinalities of `8`-connected polyplets admitting a `4`-connected hole of size `n`. -/
def kingEnclosingSizes (n : ℕ) : Set ℕ :=
  {m : ℕ | ∃ P H : Finset (ℤ × ℤ), IsPolyplet P ∧ IsHole P H ∧ H.card = n ∧ P.card = m}

/-- Closed-form minimum cardinality of an `8`-connected polyplet admitting a `4`-connected hole of
size `n ≥ 1`: `⌈2 * √(2n)⌉₊ + 1` at centered-square areas (`2n - 1 = r ^ 2`), and
`⌈2 * √(2n)⌉₊ + 2` otherwise (equivalently `⌈√(8n - 4)⌉₊ + 2`). -/
noncomputable def kingEnclosingFormula (n : ℕ) : ℕ :=
  @ite ℕ (IsSquare (2 * n - 1)) (Classical.propDecidable _)
    (⌈2 * Real.sqrt (2 * (n : ℝ))⌉₊ + 1)
    (⌈2 * Real.sqrt (2 * (n : ℝ))⌉₊ + 2)

/-- A lattice cell in the `d`-dimensional cubic lattice `ℤ^d`. -/
abbrev Cell (d : ℕ) : Type := Fin d → ℤ

/-- Face-adjacency (`2d`-adjacency, `ℓ¹` distance `1`) on `ℤ^d`. -/
def AdjGrid {d : ℕ} (p q : Cell d) : Prop :=
  (∑ i : Fin d, (p i - q i).natAbs) = 1

/-- Face-connectivity of a finite subset `S ⊆ ℤ^d`. -/
def IsGridConnected {d : ℕ} (S : Finset (Cell d)) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, Relation.ReflTransGen (fun u v => u ∈ S ∧ v ∈ S ∧ AdjGrid u v) p q

/-- A `d`-dimensional polycube is a finite nonempty face-connected subset of `ℤ^d`. -/
def IsPolycube {d : ℕ} (P : Finset (Cell d)) : Prop :=
  P.Nonempty ∧ IsGridConnected P

/-- A cavity of a finite set `P ⊆ ℤ^d` is a finite face-connected component `H` of `ℤ^d \ P`. -/
def IsCavity {d : ℕ} (P H : Finset (Cell d)) : Prop :=
  Disjoint P H ∧ IsPolycube H ∧ ∀ u ∈ H, ∀ v : Cell d, AdjGrid u v → v ∈ H ∨ v ∈ P

/-- The axis-aligned discrete orthotope `∏ᵢ [0, Lᵢ) ⊆ ℤ^d`. -/
noncomputable def orthotope {d : ℕ} (L : Fin d → ℕ) : Finset (Cell d) :=
  Fintype.piFinset fun i => Finset.Ico (0 : ℤ) (L i : ℤ)

/-- Codimension-`1` facet surface area `2 * ∑ᵢ ∏_{j ≠ i} Lⱼ` of the orthotope `∏ᵢ [0, Lᵢ)`. -/
def orthotopeSurface {d : ℕ} (L : Fin d → ℕ) : ℕ :=
  2 * ∑ i : Fin d, ∏ j ∈ Finset.univ.erase i, L j

/-- Set of cardinalities of `d`-dimensional polycubes admitting a cavity of size `n` (specializing
to OEIS A283056 for `d = 2` and OEIS A399136 for `d = 3`). -/
def polycubeCavitySizes (d n : ℕ) : Set ℕ :=
  {m : ℕ | ∃ P H : Finset (Cell d), IsPolycube P ∧ IsCavity P H ∧ H.card = n ∧ P.card = m}

/-! ### Section 1: Adjacency, perimeter, projection bounds, and exact resolution of OEIS A283056 -/

section
open Finset

private abbrev Walk4 (S : Finset (ℤ × ℤ)) :=
  Relation.ReflTransGen fun u v => u ∈ S ∧ v ∈ S ∧ Adj4 u v

private abbrev Walk8 (S : Finset (ℤ × ℤ)) :=
  Relation.ReflTransGen fun u v => u ∈ S ∧ v ∈ S ∧ Adj8 u v

private abbrev WalkG {d : ℕ} (S : Finset (Cell d)) :=
  Relation.ReflTransGen fun u v => u ∈ S ∧ v ∈ S ∧ AdjGrid u v
private lemma adj4_symm {p q : ℤ × ℤ} (h : Adj4 p q) : Adj4 q p := by
  unfold Adj4 at h ⊢; rw [← Int.natAbs_neg (q.1 - p.1), ← Int.natAbs_neg (q.2 - p.2)]
  have h1 : -(q.1 - p.1) = p.1 - q.1 := by ring1
  have h2 : -(q.2 - p.2) = p.2 - q.2 := by ring1
  rw [h1, h2]; exact h
private lemma adj4_irrefl (p : ℤ × ℤ) : ¬ Adj4 p p := by
  unfold Adj4; simp
private lemma adj4_cases {p q : ℤ × ℤ} :
    Adj4 p q ↔
      q = (p.1 + 1, p.2) ∨ q = (p.1 - 1, p.2) ∨ q = (p.1, p.2 + 1) ∨ q = (p.1, p.2 - 1) := by
  rcases p with ⟨x₁, y₁⟩
  rcases q with ⟨x₂, y₂⟩
  simp only [Adj4, Prod.mk.injEq]; omega
private lemma mem_neighbors4 {p q : ℤ × ℤ} : q ∈ neighbors4 p ↔ Adj4 p q := by
  simp only [neighbors4, mem_insert, mem_singleton, adj4_cases]
private lemma card_neighbors4 (p : ℤ × ℤ) : (neighbors4 p).card = 4 := by
  rcases p with ⟨x, y⟩
  simp only [neighbors4]
  rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton] <;>
    simp only [mem_insert, mem_singleton, Prod.mk.injEq] <;> omega
private lemma adj8_symm {p q : ℤ × ℤ} (h : Adj8 p q) : Adj8 q p := by
  refine ⟨h.1.symm, ?_⟩
  rw [← Int.natAbs_neg (q.1 - p.1), ← Int.natAbs_neg (q.2 - p.2)]
  have h1 : -(q.1 - p.1) = p.1 - q.1 := by ring1
  have h2 : -(q.2 - p.2) = p.2 - q.2 := by ring1
  rw [h1, h2]; exact h.2
private lemma adj4_imp_adj8 {p q : ℤ × ℤ} (h : Adj4 p q) : Adj8 p q := by
  rcases p with ⟨x₁, y₁⟩
  rcases q with ⟨x₂, y₂⟩
  simp only [Adj4] at h; simp only [Adj8, ne_eq, Prod.mk.injEq]; omega
private lemma mem_neighbors8 {p q : ℤ × ℤ} : q ∈ neighbors8 p ↔ Adj8 p q := by
  rcases p with ⟨x₁, y₁⟩
  rcases q with ⟨x₂, y₂⟩
  simp only [neighbors8, mem_erase, ne_eq, mem_product, mem_Icc, Adj8, Prod.mk.injEq]; omega
private lemma rtg_symm {α : Type*} {R : α → α → Prop} (hs : ∀ u v, R u v → R v u)
    {p q : α} (h : Relation.ReflTransGen R p q) : Relation.ReflTransGen R q p := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact (Relation.ReflTransGen.single (hs _ _ hbc)).trans ih
private lemma rtg_mono {α : Type*} {R Q : α → α → Prop} (hm : ∀ u v, R u v → Q u v)
    {p q : α} (h : Relation.ReflTransGen R p q) : Relation.ReflTransGen Q p q := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact ih.tail (hm _ _ hbc)
private lemma walk4_symm {S : Finset (ℤ × ℤ)} {p q : ℤ × ℤ}
    (h : Walk4 S p q) :
    Walk4 S q p :=
  rtg_symm (fun _ _ huv => ⟨huv.2.1, huv.1, adj4_symm huv.2.2⟩) h
private lemma walk4_mono {S T : Finset (ℤ × ℤ)} (hST : S ⊆ T) {p q : ℤ × ℤ}
    (h : Walk4 S p q) :
    Walk4 T p q :=
  rtg_mono (fun _ _ huv => ⟨hST huv.1, hST huv.2.1, huv.2.2⟩) h
private lemma isFourConnected_of_root {S : Finset (ℤ × ℤ)} {r : ℤ × ℤ} (_hr : r ∈ S)
    (h : ∀ p ∈ S, Walk4 S r p) :
    IsFourConnected S := by
  intro p hp q hq
  exact (walk4_symm (h p hp)).trans (h q hq)
private lemma isEightConnected_of_root {S : Finset (ℤ × ℤ)} {a : ℤ × ℤ} (_ha : a ∈ S)
    (h : ∀ p ∈ S, Walk8 S a p) :
    IsEightConnected S := fun u hu v hv =>
  (rtg_symm (fun _ _ e => ⟨e.2.1, e.1, adj8_symm e.2.2⟩) (h u hu)).trans (h v hv)
private lemma isFourConnected_union {A B : Finset (ℤ × ℤ)}
    (hA : IsFourConnected A) (hB : IsFourConnected B)
    (hAB : ∃ a ∈ A, ∃ b ∈ B, Adj4 a b) :
    IsFourConnected (A ∪ B) := by
  rcases hAB with ⟨a₀, ha₀, b₀, hb₀, hab⟩
  have step : Relation.ReflTransGen
      (fun u v => u ∈ A ∪ B ∧ v ∈ A ∪ B ∧ Adj4 u v) a₀ b₀ :=
    Relation.ReflTransGen.single
      ⟨mem_union_left B ha₀, mem_union_right A hb₀, hab⟩
  refine isFourConnected_of_root (mem_union_left B ha₀) fun p hp => ?_
  rcases mem_union.mp hp with hpA | hpB
  · exact walk4_mono subset_union_left (hA a₀ ha₀ p hpA)
  · exact step.trans (walk4_mono subset_union_right (hB b₀ hb₀ p hpB))
private lemma isFourConnected_union_of_all_touch {A B : Finset (ℤ × ℤ)}
    (hA : IsFourConnected A) (hB : ∀ b ∈ B, ∃ a ∈ A, Adj4 a b) :
    IsFourConnected (A ∪ B) := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨r, hr⟩
  · have hBe : B = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro b hb
      rcases hB b hb with ⟨a, ha, _⟩
      exact Finset.notMem_empty a ha
    subst hBe
    intro p hp
    simp at hp
  · refine isFourConnected_of_root (mem_union_left B hr) fun p hp => ?_
    rcases mem_union.mp hp with hpA | hpB
    · exact walk4_mono subset_union_left (hA r hr p hpA)
    · rcases hB p hpB with ⟨a, ha, hap⟩
      exact (walk4_mono subset_union_left (hA r hr a ha)).trans
        (Relation.ReflTransGen.single
          ⟨mem_union_left B ha, mem_union_right A hpB, hap⟩)
private lemma hole_disjoint_of_ne {P H₁ H₂ : Finset (ℤ × ℤ)}
    (h₁ : IsHole P H₁) (h₂ : IsHole P H₂) (hne : H₁ ≠ H₂) :
    Disjoint H₁ H₂ := by
  refine disjoint_left.mpr fun p hp₁ hp₂ => ?_
  apply hne
  have sub : ∀ {A B : Finset (ℤ × ℤ)}, IsHole P A → IsHole P B → p ∈ A → p ∈ B → A ⊆ B := by
    intro A B hA hB hpA hpB q hqA
    have hw := hA.2.1.2 p hpA q hqA
    induction hw with
    | refl => exact hpB
    | @tail u w _ hstep ih =>
      rcases hB.2.2 u (ih hstep.1) w hstep.2.2 with hqB | hqP
      · exact hqB
      · exact absurd hstep.2.1 (disjoint_left.mp hA.1 hqP)
  exact Finset.Subset.antisymm (sub h₁ h₂ hp₁ hp₂) (sub h₂ h₁ hp₂ hp₁)
private lemma hole_adj_mem_polyomino {P H : Finset (ℤ × ℤ)} (hH : IsHole P H)
    {u v : ℤ × ℤ} (hu : u ∈ H) (hv : v ∉ H) (huv : Adj4 u v) : v ∈ P := by
  rcases hH.2.2 u hu v huv with hvH | hvP
  · exact absurd hvH hv
  · exact hvP
private lemma hole_touches_polyomino {P H : Finset (ℤ × ℤ)} (hH : IsHole P H) :
    ∃ u ∈ H, ∃ v ∈ P, Adj4 u v := by
  have hne := hH.2.1.1
  let xm := (H.image Prod.fst).max' (hne.image Prod.fst)
  obtain ⟨u, hu, hux⟩ := mem_image.mp (max'_mem (H.image Prod.fst) _)
  refine ⟨u, hu, (u.1 + 1, u.2), ?_, ?_⟩
  · refine hole_adj_mem_polyomino hH hu (fun hmem => ?_) ?_
    · have hle : u.1 + 1 ≤ xm :=
        Finset.le_max' (H.image Prod.fst) (u.1 + 1) (mem_image_of_mem Prod.fst hmem)
      omega
    · rw [adj4_cases]
      exact Or.inl rfl
  · rw [adj4_cases]
    exact Or.inl rfl

/-- Exact equivalence between `IsHole P H` and the topological definition of a hole as a finite
`4`-connected component of the complement `(ℤ × ℤ) \ P`. -/
theorem isHole_iff_complement_component (P H : Finset (ℤ × ℤ)) :
    IsHole P H ↔ ∃ p ∉ P, (H : Set (ℤ × ℤ)) = complementComponent4 P p := by
  constructor
  · intro hH
    rcases hH.2.1.1 with ⟨p, hp⟩
    have hpP : p ∉ P := disjoint_right.mp hH.1 hp
    refine ⟨p, hpP, Set.ext fun q => ?_⟩
    simp only [mem_coe, complementComponent4]; constructor
    · intro hq
      exact rtg_mono
        (fun u v huv =>
          ⟨disjoint_right.mp hH.1 huv.1, disjoint_right.mp hH.1 huv.2.1, huv.2.2⟩)
        (hH.2.1.2 p hp q hq)
    · intro hw
      induction hw with
      | refl => exact hp
      | tail _ hstep ih =>
        rcases hH.2.2 _ ih _ hstep.2.2 with hqH | hqP
        · exact hqH
        · exact absurd hqP hstep.2.1
  · rintro ⟨p, hpP, hEq⟩
    have mem_iff : ∀ q, q ∈ H ↔ q ∈ complementComponent4 P p := fun q => by
      rw [← mem_coe, hEq]
    have hpH : p ∈ H := (mem_iff p).mpr Relation.ReflTransGen.refl
    have hdisj : Disjoint P H := by
      rw [disjoint_right]
      intro q hq
      rcases Relation.ReflTransGen.cases_tail ((mem_iff q).mp hq) with rfl | ⟨_, _, hstep⟩
      · exact hpP
      · exact hstep.2.1
    have hwalk : ∀ q ∈ H,
        Walk4 H p q := by
      intro q hq
      have hw := (mem_iff q).mp hq
      induction hw with
      | refl => exact Relation.ReflTransGen.refl
      | @tail b c hpb hstep ih =>
        have hbH : b ∈ H := (mem_iff b).mpr hpb
        have hcH : c ∈ H := (mem_iff c).mpr (hpb.tail hstep)
        exact (ih hbH).tail ⟨hbH, hcH, hstep.2.2⟩
    refine ⟨hdisj, ⟨⟨p, hpH⟩, isFourConnected_of_root hpH hwalk⟩, ?_⟩
    intro u hu v huv
    by_cases hvP : v ∈ P
    · exact Or.inr hvP
    · left
      rw [mem_iff]; exact ((mem_iff u).mp hu).tail ⟨disjoint_right.mp hdisj hu, hvP, huv⟩
private lemma mem_directedBoundary {S : Finset (ℤ × ℤ)} {e : (ℤ × ℤ) × (ℤ × ℤ)} :
    e ∈ directedBoundary S ↔ e.1 ∈ S ∧ e.2 ∉ S ∧ Adj4 e.1 e.2 := by
  rcases e with ⟨u, v⟩
  simp only [directedBoundary, mem_filter, mem_biUnion, mem_image, Prod.mk.injEq, mem_neighbors4]
  constructor
  · rintro ⟨⟨u', hu', v', hv', rfl, rfl⟩, hvS⟩
    exact ⟨hu', hvS, hv'⟩
  · rintro ⟨hu, hv, huv⟩
    exact ⟨⟨u, hu, v, huv, rfl, rfl⟩, hv⟩
private lemma mem_directedInternal {S : Finset (ℤ × ℤ)} {e : (ℤ × ℤ) × (ℤ × ℤ)} :
    e ∈ directedInternal S ↔ e.1 ∈ S ∧ e.2 ∈ S ∧ Adj4 e.1 e.2 := by
  rcases e with ⟨u, v⟩
  simp only [directedInternal, mem_filter, mem_biUnion, mem_image, Prod.mk.injEq, mem_neighbors4]
  constructor
  · rintro ⟨⟨u', hu', v', hv', rfl, rfl⟩, hvS⟩
    exact ⟨hu', hvS, hv'⟩
  · rintro ⟨hu, hv, huv⟩
    exact ⟨⟨u, hu, v, huv, rfl, rfl⟩, hv⟩
private lemma perimeter_add_internal (S : Finset (ℤ × ℤ)) :
    edgePerimeter S + (directedInternal S).card = 4 * S.card := by
  unfold edgePerimeter directedBoundary directedInternal
  rw [add_comm, card_filter_add_card_filter_not]; rw [card_biUnion]
  · have hcard : ∀ u ∈ S, ((neighbors4 u).image fun v => (u, v)).card = 4 := by
      intro u _
      rw [card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]; exact card_neighbors4 u
    rw [sum_congr rfl hcard, sum_const, smul_eq_mul, mul_comm]
  · intro u₁ _ u₂ _ hne
    refine disjoint_left.mpr fun e he₁ he₂ => ?_
    simp only [mem_image] at he₁ he₂; rcases he₁ with ⟨_, _, rfl⟩
    rcases he₂ with ⟨_, _, h⟩
    exact hne (Prod.mk.inj h).1.symm
private lemma directedInternal_erase (S : Finset (ℤ × ℤ)) {x : ℤ × ℤ} (hx : x ∈ S) :
    (directedInternal S).card =
      (directedInternal (S.erase x)).card + 2 * deg4In (S.erase x) x := by
  let T := S.erase x
  let A := ((neighbors4 x).filter (· ∈ T)).image fun v => (x, v)
  let B := ((neighbors4 x).filter (· ∈ T)).image fun v => (v, x)
  have hpart : directedInternal S = directedInternal T ∪ (A ∪ B) := by
    ext ⟨u, v⟩
    simp only [T, A, B, mem_union, mem_directedInternal, mem_erase,
      mem_image, mem_filter, mem_neighbors4, Prod.mk.injEq]
    constructor
    · rintro ⟨hu, hv, huv⟩
      by_cases hux : u = x
      · subst hux
        have hvx : v ≠ u := fun h => adj4_irrefl u (h ▸ huv)
        exact Or.inr (Or.inl ⟨v, ⟨huv, hvx, hv⟩, rfl, rfl⟩)
      · by_cases hvx : v = x
        · subst hvx
          exact Or.inr (Or.inr ⟨u, ⟨adj4_symm huv, hux, hu⟩, rfl, rfl⟩)
        · exact Or.inl ⟨⟨hux, hu⟩, ⟨hvx, hv⟩, huv⟩
    · rintro (⟨⟨_, hu⟩, ⟨_, hv⟩, huv⟩ | ⟨w, ⟨hxw, _, hw⟩, rfl, rfl⟩ |
        ⟨w, ⟨hxw, _, hw⟩, rfl, rfl⟩)
      · exact ⟨hu, hv, huv⟩
      · exact ⟨hx, hw, hxw⟩
      · exact ⟨hw, hx, adj4_symm hxw⟩
  have hdisj1 : Disjoint (directedInternal T) (A ∪ B) := by
    refine disjoint_left.mpr ?_
    rintro ⟨u, v⟩ hT hAB
    simp only [T, A, B, mem_directedInternal, mem_erase, mem_union,
      mem_image, Prod.mk.injEq] at hT hAB
    rcases hAB with ⟨_, _, rfl, rfl⟩ | ⟨_, _, rfl, rfl⟩
    · exact hT.1.1 rfl
    · exact hT.2.1.1 rfl
  have hdisj2 : Disjoint A B := by
    refine disjoint_left.mpr ?_
    rintro ⟨u, v⟩ hA hB
    simp only [T, A, B, mem_image, mem_filter, mem_erase, Prod.mk.injEq] at hA hB
    rcases hA with ⟨_, ⟨_, hne, _⟩, rfl, rfl⟩
    rcases hB with ⟨_, _, _, hEq⟩
    exact hne hEq.symm
  have hAcard : A.card = deg4In T x :=
    card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).2
  have hBcard : B.card = deg4In T x :=
    card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).1
  rw [hpart, card_union_of_disjoint hdisj1, card_union_of_disjoint hdisj2, hAcard, hBcard]; ring1
private lemma polyomino_internal_ge {P : Finset (ℤ × ℤ)} (hP : IsPolyomino P) :
    2 * (P.card - 1) ≤ (directedInternal P).card := by
  classical
  rcases hP with ⟨⟨r, hr⟩, hconn⟩
  suffices ∀ (T : Finset (ℤ × ℤ)), r ∈ T → T ⊆ P →
      2 * (T.card - 1) ≤ (directedInternal T).card →
      2 * (P.card - 1) ≤ (directedInternal P).card by
    apply this {r} (mem_singleton_self r) (singleton_subset_iff.mpr hr)
    simp
  intro T hrT hTP hTcard
  obtain ⟨k, hk⟩ : ∃ k, k = P.card - T.card := ⟨_, rfl⟩
  induction k generalizing T with
  | zero =>
    have hEq : T = P := eq_of_subset_of_card_le hTP (by
      have := card_le_card hTP; omega)
    simpa [hEq] using hTcard
  | succ k ih =>
    have hss : T ⊂ P := Finset.ssubset_iff_subset_ne.mpr ⟨hTP, fun hEq => by subst hEq; omega⟩
    obtain ⟨q, hqP, hqT⟩ := exists_of_ssubset hss
    have hstep : ∃ u ∈ T, ∃ v ∈ P, v ∉ T ∧ Adj4 u v := by
      have hw := hconn r (hTP hrT) q hqP
      induction hw with
      | refl => exact absurd hrT hqT
      | @tail b c _ hbc ihw =>
        by_cases hbT : b ∈ T
        · exact ⟨b, hbT, c, hbc.2.1, hqT, hbc.2.2⟩
        · exact ihw hbc.1 hbT
    rcases hstep with ⟨u, huT, v, hvP, hvT, huv⟩
    let T' := insert v T
    have hvT' : v ∈ T' := mem_insert_self v T
    have herase : T'.erase v = T := erase_insert hvT
    have hdeg : 1 ≤ deg4In T v :=
      card_pos.mpr ⟨u, mem_filter.mpr ⟨mem_neighbors4.mpr (adj4_symm huv), huT⟩⟩
    have hinc := directedInternal_erase T' hvT'
    rw [herase] at hinc; have hcard' : T'.card = T.card + 1 := card_insert_of_notMem hvT
    have hTP' : T' ⊆ P := insert_subset_iff.mpr ⟨hvP, hTP⟩
    have hTpos : 1 ≤ T.card := card_pos.mpr ⟨r, hrT⟩
    apply ih T' (mem_insert_of_mem hrT) hTP'
    · omega
    · omega
private lemma polyomino_perimeter_le {P : Finset (ℤ × ℤ)} (hP : IsPolyomino P) :
    edgePerimeter P ≤ 2 * P.card + 2 := by
  have h1 := perimeter_add_internal P
  have h2 := polyomino_internal_ge hP
  have hpos : 1 ≤ P.card := card_pos.mpr hP.1
  omega
private lemma polyomino_perimeter_eq_iff_tree {P : Finset (ℤ × ℤ)} (hP : IsPolyomino P) :
    edgePerimeter P = 2 * P.card + 2 ↔ IsTreePolyomino P := by
  have h1 := perimeter_add_internal P
  have hpos : 1 ≤ P.card := card_pos.mpr hP.1
  simp only [IsTreePolyomino, hP, true_and]; omega
private lemma directedInternal_even (S : Finset (ℤ × ℤ)) :
    Even (directedInternal S).card := by
  induction S using Finset.induction_on with
  | empty =>
    have : (directedInternal ∅).card = 0 := by simp [directedInternal]
    rw [this]; exact Even.zero
  | @insert x T hx ih =>
    have h := directedInternal_erase (insert x T) (mem_insert_self x T)
    rw [erase_insert hx] at h; rw [h]; exact ih.add ⟨deg4In T x, by ring1⟩
private lemma isCyclicPolyomino_iff_not_tree {P : Finset (ℤ × ℤ)} (hP : IsPolyomino P) :
    IsCyclicPolyomino P ↔ ¬ IsTreePolyomino P := by
  have hge := polyomino_internal_ge hP
  rcases directedInternal_even P with ⟨k, hk⟩
  have hpos : 1 ≤ P.card := card_pos.mpr hP.1
  simp only [IsCyclicPolyomino, IsTreePolyomino, hP, true_and]; omega
private lemma cyclicPolyomino_perimeter_le {P : Finset (ℤ × ℤ)} (hP : IsCyclicPolyomino P) :
    edgePerimeter P ≤ 2 * P.card := by
  have h1 := perimeter_add_internal P
  have h2 := hP.2
  omega
private lemma boundary_decomposition_multi {P : Finset (ℤ × ℤ)}
    {Hs : Finset (Finset (ℤ × ℤ))} (hHs : ∀ H ∈ Hs, IsHole P H) :
    edgePerimeter (P ∪ Hs.biUnion id) + ∑ H ∈ Hs, edgePerimeter H ≤ edgePerimeter P := by
  let F := P ∪ Hs.biUnion id
  let rev : Finset (ℤ × ℤ) → Finset ((ℤ × ℤ) × (ℤ × ℤ)) :=
    fun H => (directedBoundary H).image Prod.swap
  have hF_sub : directedBoundary F ⊆ directedBoundary P := by
    intro ⟨u, v⟩ he
    rw [mem_directedBoundary] at he ⊢; rcases he with ⟨huF, hvF, huv⟩
    have huP : u ∈ P := by
      rcases mem_union.mp huF with huP | huU
      · exact huP
      · rw [mem_biUnion] at huU
        rcases huU with ⟨H, hHmem, huH⟩
        rcases (hHs H hHmem).2.2 u huH v huv with hvH | hvP
        · exact absurd (mem_union_right P (mem_biUnion.mpr ⟨H, hHmem, hvH⟩)) hvF
        · exact absurd (mem_union_left _ hvP) hvF
    exact ⟨huP, fun hvP => hvF (mem_union_left _ hvP), huv⟩
  have hH_sub : ∀ H ∈ Hs, rev H ⊆ directedBoundary P := by
    intro H hHmem e he
    simp only [rev, mem_image] at he; rcases he with ⟨⟨u, v⟩, huvB, rfl⟩
    rw [mem_directedBoundary] at huvB ⊢; rcases huvB with ⟨huH, hvH, huv⟩
    have hH := hHs H hHmem
    exact ⟨hole_adj_mem_polyomino hH huH hvH huv, disjoint_right.mp hH.1 huH, adj4_symm huv⟩
  have hH_disj : (Hs : Set (Finset (ℤ × ℤ))).PairwiseDisjoint rev := by
    intro H₁ h₁ H₂ h₂ hne
    refine disjoint_left.mpr fun e he₁ he₂ => ?_
    simp only [rev, mem_image] at he₁ he₂; rcases he₁ with ⟨⟨u₁, v₁⟩, hb₁, rfl⟩
    rcases he₂ with ⟨⟨u₂, v₂⟩, hb₂, hEq⟩
    simp only [Prod.swap, Prod.mk.injEq] at hEq; rw [mem_directedBoundary] at hb₁ hb₂
    exact disjoint_left.mp (hole_disjoint_of_ne (hHs H₁ h₁) (hHs H₂ h₂) hne)
      hb₁.1 (hEq.2 ▸ hb₂.1)
  have hFH_disj : Disjoint (directedBoundary F) (Hs.biUnion rev) := by
    refine disjoint_left.mpr fun e heF heU => ?_
    rw [mem_biUnion] at heU; rcases heU with ⟨H, hHmem, heH⟩
    simp only [rev, mem_image] at heH; rcases heH with ⟨⟨u, v⟩, hb, rfl⟩
    rw [mem_directedBoundary] at heF hb
    exact heF.2.1 (mem_union.mpr (Or.inr (mem_biUnion.mpr ⟨H, hHmem, hb.1⟩)))
  have hunion_sub : directedBoundary F ∪ Hs.biUnion rev ⊆ directedBoundary P :=
    union_subset hF_sub (biUnion_subset.mpr hH_sub)
  have hle := card_le_card hunion_sub
  rw [card_union_of_disjoint hFH_disj, card_biUnion hH_disj] at hle
  have hrev : ∀ H ∈ Hs, (rev H).card = edgePerimeter H := fun H _ =>
    card_image_of_injective _ Prod.swap_injective
  rw [sum_congr rfl hrev] at hle; exact hle
private lemma boundary_decomposition_single {P H : Finset (ℤ × ℤ)} (hH : IsHole P H) :
    edgePerimeter (P ∪ H) + edgePerimeter H ≤ edgePerimeter P := by
  have h := boundary_decomposition_multi (P := P) (Hs := {H}) (fun H' hH' => by
    rw [mem_singleton] at hH'; rwa [hH'])
  simpa using h

private def xMin (S : Finset (ℤ × ℤ)) (h : S.Nonempty) : ℤ :=
  (S.image Prod.fst).min' (h.image Prod.fst)

private def xMax (S : Finset (ℤ × ℤ)) (h : S.Nonempty) : ℤ :=
  (S.image Prod.fst).max' (h.image Prod.fst)

private def yMin (S : Finset (ℤ × ℤ)) (h : S.Nonempty) : ℤ :=
  (S.image Prod.snd).min' (h.image Prod.snd)

private def yMax (S : Finset (ℤ × ℤ)) (h : S.Nonempty) : ℤ :=
  (S.image Prod.snd).max' (h.image Prod.snd)
private lemma mem_xMin_le {S : Finset (ℤ × ℤ)} (h : S.Nonempty) {p : ℤ × ℤ} (hp : p ∈ S) :
    xMin S h ≤ p.1 :=
  min'_le _ _ (mem_image_of_mem Prod.fst hp)
private lemma mem_le_xMax {S : Finset (ℤ × ℤ)} (h : S.Nonempty) {p : ℤ × ℤ} (hp : p ∈ S) :
    p.1 ≤ xMax S h :=
  Finset.le_max' _ _ (mem_image_of_mem Prod.fst hp)
private lemma mem_yMin_le {S : Finset (ℤ × ℤ)} (h : S.Nonempty) {p : ℤ × ℤ} (hp : p ∈ S) :
    yMin S h ≤ p.2 :=
  min'_le _ _ (mem_image_of_mem Prod.snd hp)
private lemma mem_le_yMax {S : Finset (ℤ × ℤ)} (h : S.Nonempty) {p : ℤ × ℤ} (hp : p ∈ S) :
    p.2 ≤ yMax S h :=
  Finset.le_max' _ _ (mem_image_of_mem Prod.snd hp)
private lemma exists_xMin {S : Finset (ℤ × ℤ)} (h : S.Nonempty) :
    ∃ y : ℤ, (xMin S h, y) ∈ S := by
  obtain ⟨⟨x, y⟩, hp, hx⟩ := mem_image.mp (min'_mem (S.image Prod.fst) _)
  change _ = xMin S h at hx; exact ⟨y, hx ▸ hp⟩
private lemma exists_xMax {S : Finset (ℤ × ℤ)} (h : S.Nonempty) :
    ∃ y : ℤ, (xMax S h, y) ∈ S := by
  obtain ⟨⟨x, y⟩, hp, hx⟩ := mem_image.mp (max'_mem (S.image Prod.fst) _)
  change x = xMax S h at hx; exact ⟨y, hx ▸ hp⟩
private lemma exists_yMin {S : Finset (ℤ × ℤ)} (h : S.Nonempty) :
    ∃ x : ℤ, (x, yMin S h) ∈ S := by
  obtain ⟨⟨x, y⟩, hp, hy⟩ := mem_image.mp (min'_mem (S.image Prod.snd) _)
  change y = yMin S h at hy; exact ⟨x, hy ▸ hp⟩
private lemma exists_yMax {S : Finset (ℤ × ℤ)} (h : S.Nonempty) :
    ∃ x : ℤ, (x, yMax S h) ∈ S := by
  obtain ⟨⟨x, y⟩, hp, hy⟩ := mem_image.mp (max'_mem (S.image Prod.snd) _)
  change y = yMax S h at hy; exact ⟨x, hy ▸ hp⟩
private lemma xSpan_eq {S : Finset (ℤ × ℤ)} (h : S.Nonempty) :
    (xSpan S : ℤ) = xMax S h - xMin S h + 1 := by
  rcases h with ⟨p, hp⟩
  have h1 := mem_xMin_le ⟨p, hp⟩ hp
  have h2 := mem_le_xMax ⟨p, hp⟩ hp
  unfold xSpan xMax xMin at *
  rw [dif_pos ⟨p, hp⟩]; omega
private lemma ySpan_eq {S : Finset (ℤ × ℤ)} (h : S.Nonempty) :
    (ySpan S : ℤ) = yMax S h - yMin S h + 1 := by
  rcases h with ⟨p, hp⟩
  have h1 := mem_yMin_le ⟨p, hp⟩ hp
  have h2 := mem_le_yMax ⟨p, hp⟩ hp
  unfold ySpan yMax yMin at *
  rw [dif_pos ⟨p, hp⟩]; omega
private lemma card_le_xSpan_mul_ySpan (S : Finset (ℤ × ℤ)) :
    S.card ≤ xSpan S * ySpan S := by
  rcases S.eq_empty_or_nonempty with rfl | h
  · simp
  · have hsub : S ⊆ Icc (xMin S h) (xMax S h) ×ˢ Icc (yMin S h) (yMax S h) := by
      intro p hp
      exact mem_product.mpr
        ⟨mem_Icc.mpr ⟨mem_xMin_le h hp, mem_le_xMax h hp⟩,
         mem_Icc.mpr ⟨mem_yMin_le h hp, mem_le_yMax h hp⟩⟩
    have hle := card_le_card hsub
    rw [card_product, Int.card_Icc, Int.card_Icc] at hle; have hx := xSpan_eq h
    have hy := ySpan_eq h
    have hwx : (xMax S h + 1 - xMin S h).toNat = xSpan S := by omega
    have hwy : (yMax S h + 1 - yMin S h).toNat = ySpan S := by omega
    rwa [hwx, hwy] at hle
private lemma card_eq_xSpan_mul_ySpan_iff {S : Finset (ℤ × ℤ)} (h : S.Nonempty) :
    S.card = xSpan S * ySpan S ↔
      S = Icc (xMin S h) (xMax S h) ×ˢ Icc (yMin S h) (yMax S h) := by
  let B := Icc (xMin S h) (xMax S h) ×ˢ Icc (yMin S h) (yMax S h)
  have hsub : S ⊆ B := fun p hp =>
    mem_product.mpr
      ⟨mem_Icc.mpr ⟨mem_xMin_le h hp, mem_le_xMax h hp⟩,
       mem_Icc.mpr ⟨mem_yMin_le h hp, mem_le_yMax h hp⟩⟩
  have hBcard : B.card = xSpan S * ySpan S := by
    simp only [B, card_product, Int.card_Icc]; have hx := xSpan_eq h
    have hy := ySpan_eq h
    have hwx : (xMax S h + 1 - xMin S h).toNat = xSpan S := by omega
    have hwy : (yMax S h + 1 - yMin S h).toNat = ySpan S := by omega
    rw [hwx, hwy]
  rw [← hBcard]; exact ⟨fun hc => eq_of_subset_of_card_le hsub hc.ge, fun hEq => by rw [hEq]⟩
private lemma walk_intermediate_fst {S : Finset (ℤ × ℤ)} {p q : ℤ × ℤ}
    (step_le : ∀ u v, u ∈ S → v ∈ S → (u.1 - v.1).natAbs ≤ 1 → True)
    {R : (ℤ × ℤ) → (ℤ × ℤ) → Prop}
    (hR : ∀ u v, R u v → u ∈ S ∧ v ∈ S ∧ (u.1 - v.1).natAbs ≤ 1)
    (hw : Relation.ReflTransGen R p q) (hp : p ∈ S)
    {x : ℤ} (hpx : p.1 ≤ x) (hxq : x ≤ q.1) :
    ∃ y : ℤ, (x, y) ∈ S := by
  let _ := step_le
  induction hw with
  | refl =>
    have hEq : p.1 = x := by omega
    exact ⟨p.2, hEq ▸ hp⟩
  | @tail b c _ hbc ih =>
    rcases hR b c hbc with ⟨_, hcS, hdx⟩
    by_cases hxb : x ≤ b.1
    · exact ih hxb
    · have hcx : c.1 = x := by omega
      exact ⟨c.2, hcx ▸ hcS⟩
private lemma polyomino_col_nonempty {S : Finset (ℤ × ℤ)} (hS : IsPolyomino S)
    {x : ℤ} (hx1 : xMin S hS.1 ≤ x) (hx2 : x ≤ xMax S hS.1) :
    ∃ y : ℤ, (x, y) ∈ S := by
  obtain ⟨y₁, hy₁⟩ := exists_xMin hS.1
  obtain ⟨y₂, hy₂⟩ := exists_xMax hS.1
  exact walk_intermediate_fst (fun _ _ _ _ _ => trivial)
    (fun u v huv => ⟨huv.1, huv.2.1, by unfold Adj4 at huv; omega⟩)
    (hS.2 _ hy₁ _ hy₂) hy₁ hx1 hx2
private lemma polyomino_row_nonempty {S : Finset (ℤ × ℤ)} (hS : IsPolyomino S)
    {y : ℤ} (hy1 : yMin S hS.1 ≤ y) (hy2 : y ≤ yMax S hS.1) :
    ∃ x : ℤ, (x, y) ∈ S := by
  obtain ⟨x₁, hx₁⟩ := exists_yMin hS.1
  obtain ⟨x₂, hx₂⟩ := exists_yMax hS.1
  have go : ∀ p q : ℤ × ℤ, Walk4 S p q →
      p ∈ S → p.2 ≤ y → y ≤ q.2 → ∃ x : ℤ, (x, y) ∈ S := by
    intro p q hw hp hpy
    induction hw with
    | refl =>
        intro hqp; rcases p with ⟨px, py⟩
        obtain rfl : py = y := by dsimp only at *; omega
        exact ⟨px, hp⟩
    | @tail b c _ hbc ih =>
      intro hcy
      by_cases hyb : y ≤ b.2
      · exact ih hyb
      · have hdy : (b.2 - c.2).natAbs ≤ 1 := by have h := hbc.2.2; unfold Adj4 at h; omega
        have hcy' : c.2 = y := by omega
        exact ⟨c.1, by rw [← hcy']; exact hbc.2.1⟩
  exact go _ _ (hS.2 _ hx₁ _ hx₂) hx₁ hy1 hy2
private lemma perimeter_ge_of_slices {S : Finset (ℤ × ℤ)} (h : S.Nonempty)
    (hcol : ∀ x ∈ Icc (xMin S h) (xMax S h), ∃ y, (x, y) ∈ S)
    (hrow : ∀ y ∈ Icc (yMin S h) (yMax S h), ∃ x, (x, y) ∈ S) :
    2 * (xSpan S + ySpan S) ≤ edgePerimeter S ∧
      (edgePerimeter S = 2 * (xSpan S + ySpan S) ↔ IsOrthogonallyConvex S) := by
  let Bup := (directedBoundary S).filter fun e => e.2 = (e.1.1, e.1.2 + 1)
  let Bdn := (directedBoundary S).filter fun e => e.2 = (e.1.1, e.1.2 - 1)
  let Brt := (directedBoundary S).filter fun e => e.2 = (e.1.1 + 1, e.1.2)
  let Blt := (directedBoundary S).filter fun e => e.2 = (e.1.1 - 1, e.1.2)
  have hpart : edgePerimeter S = Bup.card + Bdn.card + Brt.card + Blt.card := by
    have hunion : directedBoundary S = (Bup ∪ Bdn) ∪ (Brt ∪ Blt) := by
      ext ⟨u, v⟩
      simp only [Bup, Bdn, Brt, Blt, mem_union, mem_filter, mem_directedBoundary]; constructor
      · rintro ⟨hu, hv, huv⟩
        rw [adj4_cases] at huv; rcases huv with h1 | h2 | h3 | h4
        · exact Or.inr (Or.inl ⟨⟨hu, hv, adj4_cases.mpr (Or.inl h1)⟩, h1⟩)
        · exact Or.inr (Or.inr ⟨⟨hu, hv, adj4_cases.mpr (Or.inr (Or.inl h2))⟩, h2⟩)
        · exact Or.inl (Or.inl ⟨⟨hu, hv, adj4_cases.mpr (Or.inr (Or.inr (Or.inl h3)))⟩, h3⟩)
        · exact Or.inl (Or.inr ⟨⟨hu, hv, adj4_cases.mpr (Or.inr (Or.inr (Or.inr h4)))⟩, h4⟩)
      · rintro ((⟨hb, _⟩ | ⟨hb, _⟩) | (⟨hb, _⟩ | ⟨hb, _⟩)) <;> exact hb
    have hd1 : Disjoint Bup Bdn := disjoint_filter.mpr fun _ _ h1 h2 => by
      rw [h1] at h2; injection h2 with _ hy; omega
    have hd2 : Disjoint Brt Blt := disjoint_filter.mpr fun _ _ h1 h2 => by
      rw [h1] at h2; injection h2 with hx _; omega
    have hd3 : Disjoint (Bup ∪ Bdn) (Brt ∪ Blt) := by
      refine disjoint_left.mpr fun e h1 h2 => ?_
      simp only [Bup, Bdn, Brt, Blt, mem_union, mem_filter] at h1 h2
      rcases h1 with ⟨_, ha⟩ | ⟨_, ha⟩ <;> rcases h2 with ⟨_, hb⟩ | ⟨_, hb⟩ <;>
        (rw [ha] at hb; injection hb with hx hy; omega)
    unfold edgePerimeter
    rw [hunion, card_union_of_disjoint hd3, card_union_of_disjoint hd1, card_union_of_disjoint hd2]
    ring1
  let Ix := Icc (xMin S h) (xMax S h)
  let Iy := Icc (yMin S h) (yMax S h)
  have hIx : Ix.card = xSpan S := by
    simp only [Ix, Int.card_Icc]; have hx := xSpan_eq h
    omega
  have hIy : Iy.card = ySpan S := by
    simp only [Iy, Int.card_Icc]; have hy := ySpan_eq h
    omega
  have colTop : ∀ x, (∃ y, (x, y) ∈ S) →
      ∃ y, ((x, y), (x, y + 1)) ∈ Bup ∧ ∀ z, (x, z) ∈ S → z ≤ y := by
    intro x ⟨y₀, hy₀⟩
    let Ys := (S.filter fun p => p.1 = x).image Prod.snd
    have hYne : Ys.Nonempty :=
      ⟨y₀, mem_image.mpr ⟨(x, y₀), mem_filter.mpr ⟨hy₀, rfl⟩, rfl⟩⟩
    let ym := Ys.max' hYne
    have hymS : (x, ym) ∈ S := by
      obtain ⟨⟨x', y'⟩, hp, hy'⟩ := mem_image.mp (max'_mem Ys hYne)
      simp only [mem_filter] at hp; dsimp only at hp hy'; have hxm : x' = x := hp.2
      have hym : y' = ym := hy'
      exact hxm ▸ hym ▸ hp.1
    have hmax : ∀ z, (x, z) ∈ S → z ≤ ym := fun z hz =>
      Finset.le_max' Ys z (mem_image.mpr ⟨(x, z), mem_filter.mpr ⟨hz, rfl⟩, rfl⟩)
    refine ⟨ym, mem_filter.mpr ⟨mem_directedBoundary.mpr ⟨hymS, fun h1 => ?_, ?_⟩, rfl⟩, hmax⟩
    · have := hmax (ym + 1) h1; omega
    · rw [adj4_cases]; exact Or.inr (Or.inr (Or.inl rfl))
  have colBot : ∀ x, (∃ y, (x, y) ∈ S) →
      ∃ y, ((x, y), (x, y - 1)) ∈ Bdn ∧ ∀ z, (x, z) ∈ S → y ≤ z := by
    intro x ⟨y₀, hy₀⟩
    let Ys := (S.filter fun p => p.1 = x).image Prod.snd
    have hYne : Ys.Nonempty :=
      ⟨y₀, mem_image.mpr ⟨(x, y₀), mem_filter.mpr ⟨hy₀, rfl⟩, rfl⟩⟩
    let ym := Ys.min' hYne
    have hymS : (x, ym) ∈ S := by
      obtain ⟨⟨x', y'⟩, hp, hy'⟩ := mem_image.mp (min'_mem Ys hYne)
      simp only [mem_filter] at hp; dsimp only at hp hy'; have hxm : x' = x := hp.2
      have hym : y' = ym := hy'
      exact hxm ▸ hym ▸ hp.1
    have hmin : ∀ z, (x, z) ∈ S → ym ≤ z := fun z hz =>
      min'_le Ys z (mem_image.mpr ⟨(x, z), mem_filter.mpr ⟨hz, rfl⟩, rfl⟩)
    refine ⟨ym, mem_filter.mpr ⟨mem_directedBoundary.mpr ⟨hymS, fun h1 => ?_, ?_⟩, rfl⟩, hmin⟩
    · have := hmin (ym - 1) h1; omega
    · rw [adj4_cases]; exact Or.inr (Or.inr (Or.inr rfl))
  have rowRt : ∀ y, (∃ x, (x, y) ∈ S) →
      ∃ x, ((x, y), (x + 1, y)) ∈ Brt ∧ ∀ z, (z, y) ∈ S → z ≤ x := by
    intro y ⟨x₀, hx₀⟩
    let Xs := (S.filter fun p => p.2 = y).image Prod.fst
    have hXne : Xs.Nonempty :=
      ⟨x₀, mem_image.mpr ⟨(x₀, y), mem_filter.mpr ⟨hx₀, rfl⟩, rfl⟩⟩
    let xm := Xs.max' hXne
    have hxmS : (xm, y) ∈ S := by
      obtain ⟨⟨x', y'⟩, hp, hx'⟩ := mem_image.mp (max'_mem Xs hXne)
      simp only [mem_filter] at hp; dsimp only at hp hx'; have hym : y' = y := hp.2
      have hxm : x' = xm := hx'
      exact hxm ▸ hym ▸ hp.1
    have hmax : ∀ z, (z, y) ∈ S → z ≤ xm := fun z hz =>
      Finset.le_max' Xs z (mem_image.mpr ⟨(z, y), mem_filter.mpr ⟨hz, rfl⟩, rfl⟩)
    refine ⟨xm, mem_filter.mpr ⟨mem_directedBoundary.mpr ⟨hxmS, fun h1 => ?_, ?_⟩, rfl⟩, hmax⟩
    · have := hmax (xm + 1) h1; omega
    · rw [adj4_cases]; exact Or.inl rfl
  have rowLt : ∀ y, (∃ x, (x, y) ∈ S) →
      ∃ x, ((x, y), (x - 1, y)) ∈ Blt ∧ ∀ z, (z, y) ∈ S → x ≤ z := by
    intro y ⟨x₀, hx₀⟩
    let Xs := (S.filter fun p => p.2 = y).image Prod.fst
    have hXne : Xs.Nonempty :=
      ⟨x₀, mem_image.mpr ⟨(x₀, y), mem_filter.mpr ⟨hx₀, rfl⟩, rfl⟩⟩
    let xm := Xs.min' hXne
    have hxmS : (xm, y) ∈ S := by
      obtain ⟨⟨x', y'⟩, hp, hx'⟩ := mem_image.mp (min'_mem Xs hXne)
      simp only [mem_filter] at hp; dsimp only at hp hx'; have hym : y' = y := hp.2
      have hxm : x' = xm := hx'
      exact hxm ▸ hym ▸ hp.1
    have hmin : ∀ z, (z, y) ∈ S → xm ≤ z := fun z hz =>
      min'_le Xs z (mem_image.mpr ⟨(z, y), mem_filter.mpr ⟨hz, rfl⟩, rfl⟩)
    refine ⟨xm, mem_filter.mpr ⟨mem_directedBoundary.mpr ⟨hxmS, fun h1 => ?_, ?_⟩, rfl⟩, hmin⟩
    · have := hmin (xm - 1) h1; omega
    · rw [adj4_cases]; exact Or.inr (Or.inl rfl)
  have hBup_img : Ix = Bup.image (fun e => e.1.1) := by
    ext x
    simp only [mem_image]; constructor
    · intro hx
      obtain ⟨y, hy, _⟩ := colTop x (hcol x hx)
      exact ⟨_, hy, rfl⟩
    · rintro ⟨e, he, rfl⟩
      have heS := (mem_directedBoundary.mp (mem_filter.mp he).1).1
      exact mem_Icc.mpr ⟨mem_xMin_le h heS, mem_le_xMax h heS⟩
  have hBdn_img : Ix = Bdn.image (fun e => e.1.1) := by
    ext x
    simp only [mem_image]; constructor
    · intro hx
      obtain ⟨y, hy, _⟩ := colBot x (hcol x hx)
      exact ⟨_, hy, rfl⟩
    · rintro ⟨e, he, rfl⟩
      have heS := (mem_directedBoundary.mp (mem_filter.mp he).1).1
      exact mem_Icc.mpr ⟨mem_xMin_le h heS, mem_le_xMax h heS⟩
  have hBrt_img : Iy = Brt.image (fun e => e.1.2) := by
    ext y
    simp only [mem_image]; constructor
    · intro hy
      obtain ⟨x, hx, _⟩ := rowRt y (hrow y hy)
      exact ⟨_, hx, rfl⟩
    · rintro ⟨e, he, rfl⟩
      have heS := (mem_directedBoundary.mp (mem_filter.mp he).1).1
      exact mem_Icc.mpr ⟨mem_yMin_le h heS, mem_le_yMax h heS⟩
  have hBlt_img : Iy = Blt.image (fun e => e.1.2) := by
    ext y
    simp only [mem_image]; constructor
    · intro hy
      obtain ⟨x, hx, _⟩ := rowLt y (hrow y hy)
      exact ⟨_, hx, rfl⟩
    · rintro ⟨e, he, rfl⟩
      have heS := (mem_directedBoundary.mp (mem_filter.mp he).1).1
      exact mem_Icc.mpr ⟨mem_yMin_le h heS, mem_le_yMax h heS⟩
  have hc1 : xSpan S ≤ Bup.card := by rw [← hIx, hBup_img]; exact card_image_le
  have hc2 : xSpan S ≤ Bdn.card := by rw [← hIx, hBdn_img]; exact card_image_le
  have hc3 : ySpan S ≤ Brt.card := by rw [← hIy, hBrt_img]; exact card_image_le
  have hc4 : ySpan S ≤ Blt.card := by rw [← hIy, hBlt_img]; exact card_image_le
  refine ⟨by omega, ?_⟩
  constructor
  · intro hEq
    have h1 : (Bup.image (fun e => e.1.1)).card = Bup.card := by
      rw [← hBup_img, hIx]; omega
    have h3 : (Brt.image (fun e => e.1.2)).card = Brt.card := by
      rw [← hBrt_img, hIy]; omega
    have hinj1 := injOn_of_card_image_eq h1
    have hinj3 := injOn_of_card_image_eq h3
    refine ⟨?_, ?_⟩
    · intro x y₁ y₂ y hy₁ hy₂ hle₁ hle₂
      by_contra hyS
      obtain ⟨d, hd⟩ : ∃ d : ℕ, y = y₁ + d := ⟨(y - y₁).toNat, by omega⟩
      have hex : ∃ z, y₁ ≤ z ∧ z < y ∧ (x, z) ∈ S ∧ (x, z + 1) ∉ S := by
        have go : ∀ k : ℕ, (x, y₁ + (k : ℤ)) ∉ S →
            ∃ z, y₁ ≤ z ∧ z < y₁ + (k : ℤ) ∧ (x, z) ∈ S ∧ (x, z + 1) ∉ S := by
          intro k; induction k with
          | zero => intro hk; simp only [Nat.cast_zero, add_zero] at hk; exact absurd hy₁ hk
          | succ k ihk =>
            intro hk
            by_cases hprev : (x, y₁ + (k : ℤ)) ∈ S
            · exact ⟨y₁ + k, by omega, by omega, hprev, by push_cast at hk; rwa [← add_assoc] at hk⟩
            · rcases ihk hprev with ⟨z, hz1, hz2, hzS, hzN⟩
              exact ⟨z, hz1, by omega, hzS, hzN⟩
        exact hd ▸ go d (hd ▸ hyS)
      rcases hex with ⟨z, _, hzy, hzS, hzN⟩
      have he₁ : ((x, z), (x, z + 1)) ∈ Bup :=
        mem_filter.mpr ⟨mem_directedBoundary.mpr
          ⟨hzS, hzN, adj4_cases.mpr (Or.inr (Or.inr (Or.inl rfl)))⟩, rfl⟩
      obtain ⟨ym, he₂, hmax⟩ := colTop x ⟨y₂, hy₂⟩
      have hEqE := hinj1 he₁ he₂ rfl
      have hzym : z = ym := by injection hEqE with hp _; injection hp
      have := hmax y₂ hy₂
      omega
    · intro y x₁ x₂ x hx₁ hx₂ hle₁ hle₂
      by_contra hxS
      obtain ⟨d, hd⟩ : ∃ d : ℕ, x = x₁ + d := ⟨(x - x₁).toNat, by omega⟩
      have hex : ∃ z, x₁ ≤ z ∧ z < x ∧ (z, y) ∈ S ∧ (z + 1, y) ∉ S := by
        have go : ∀ k : ℕ, (x₁ + (k : ℤ), y) ∉ S →
            ∃ z, x₁ ≤ z ∧ z < x₁ + (k : ℤ) ∧ (z, y) ∈ S ∧ (z + 1, y) ∉ S := by
          intro k; induction k with
          | zero => intro hk; simp only [Nat.cast_zero, add_zero] at hk; exact absurd hx₁ hk
          | succ k ihk =>
            intro hk
            by_cases hprev : (x₁ + (k : ℤ), y) ∈ S
            · exact ⟨x₁ + k, by omega, by omega, hprev, by push_cast at hk; rwa [← add_assoc] at hk⟩
            · rcases ihk hprev with ⟨z, hz1, hz2, hzS, hzN⟩
              exact ⟨z, hz1, by omega, hzS, hzN⟩
        exact hd ▸ go d (hd ▸ hxS)
      rcases hex with ⟨z, _, hzx, hzS, hzN⟩
      have he₁ : ((z, y), (z + 1, y)) ∈ Brt :=
        mem_filter.mpr ⟨mem_directedBoundary.mpr
          ⟨hzS, hzN, adj4_cases.mpr (Or.inl rfl)⟩, rfl⟩
      obtain ⟨xm, he₂, hmax⟩ := rowRt y ⟨x₂, hx₂⟩
      have hEqE := hinj3 he₁ he₂ rfl
      have hzxm : z = xm := by injection hEqE with hp _; injection hp
      have := hmax x₂ hx₂
      omega
  · rintro ⟨hvconv, hhconv⟩
    have eq1 : Bup.card = xSpan S := by
      rw [← hIx, hBup_img]
      symm
      refine card_image_of_injOn fun e₁ he₁ e₂ he₂ hfst => ?_
      rcases e₁ with ⟨⟨x₁, y₁⟩, v₁⟩
      rcases e₂ with ⟨⟨x₂, y₂⟩, v₂⟩
      simp only at hfst
      subst hfst; rcases mem_filter.mp he₁ with ⟨hb₁, hv₁⟩
      rcases mem_filter.mp he₂ with ⟨hb₂, hv₂⟩
      dsimp only at hv₁ hv₂; subst hv₁; subst hv₂
      rcases mem_directedBoundary.mp hb₁ with ⟨hs₁, hn₁, _⟩
      rcases mem_directedBoundary.mp hb₂ with ⟨hs₂, hn₂, _⟩
      have hy : y₁ = y₂ := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hn₁ (hvconv x₁ y₁ y₂ (y₁ + 1) hs₁ hs₂ (by omega) (by omega))
        · exact hn₂ (hvconv x₁ y₂ y₁ (y₂ + 1) hs₂ hs₁ (by omega) (by omega))
      subst hy; rfl
    have eq2 : Bdn.card = xSpan S := by
      rw [← hIx, hBdn_img]
      symm
      refine card_image_of_injOn fun e₁ he₁ e₂ he₂ hfst => ?_
      rcases e₁ with ⟨⟨x₁, y₁⟩, v₁⟩
      rcases e₂ with ⟨⟨x₂, y₂⟩, v₂⟩
      simp only at hfst
      subst hfst; rcases mem_filter.mp he₁ with ⟨hb₁, hv₁⟩
      rcases mem_filter.mp he₂ with ⟨hb₂, hv₂⟩
      dsimp only at hv₁ hv₂; subst hv₁; subst hv₂
      rcases mem_directedBoundary.mp hb₁ with ⟨hs₁, hn₁, _⟩
      rcases mem_directedBoundary.mp hb₂ with ⟨hs₂, hn₂, _⟩
      have hy : y₁ = y₂ := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hn₂ (hvconv x₁ y₁ y₂ (y₂ - 1) hs₁ hs₂ (by omega) (by omega))
        · exact hn₁ (hvconv x₁ y₂ y₁ (y₁ - 1) hs₂ hs₁ (by omega) (by omega))
      subst hy; rfl
    have eq3 : Brt.card = ySpan S := by
      rw [← hIy, hBrt_img]
      symm
      refine card_image_of_injOn fun e₁ he₁ e₂ he₂ hsnd => ?_
      rcases e₁ with ⟨⟨x₁, y₁⟩, v₁⟩
      rcases e₂ with ⟨⟨x₂, y₂⟩, v₂⟩
      simp only at hsnd
      subst hsnd; rcases mem_filter.mp he₁ with ⟨hb₁, hv₁⟩
      rcases mem_filter.mp he₂ with ⟨hb₂, hv₂⟩
      dsimp only at hv₁ hv₂; subst hv₁; subst hv₂
      rcases mem_directedBoundary.mp hb₁ with ⟨hs₁, hn₁, _⟩
      rcases mem_directedBoundary.mp hb₂ with ⟨hs₂, hn₂, _⟩
      have hx : x₁ = x₂ := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hn₁ (hhconv y₁ x₁ x₂ (x₁ + 1) hs₁ hs₂ (by omega) (by omega))
        · exact hn₂ (hhconv y₁ x₂ x₁ (x₂ + 1) hs₂ hs₁ (by omega) (by omega))
      subst hx; rfl
    have eq4 : Blt.card = ySpan S := by
      rw [← hIy, hBlt_img]
      symm
      refine card_image_of_injOn fun e₁ he₁ e₂ he₂ hsnd => ?_
      rcases e₁ with ⟨⟨x₁, y₁⟩, v₁⟩
      rcases e₂ with ⟨⟨x₂, y₂⟩, v₂⟩
      simp only at hsnd
      subst hsnd; rcases mem_filter.mp he₁ with ⟨hb₁, hv₁⟩
      rcases mem_filter.mp he₂ with ⟨hb₂, hv₂⟩
      dsimp only at hv₁ hv₂; subst hv₁; subst hv₂
      rcases mem_directedBoundary.mp hb₁ with ⟨hs₁, hn₁, _⟩
      rcases mem_directedBoundary.mp hb₂ with ⟨hs₂, hn₂, _⟩
      have hx : x₁ = x₂ := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact hn₂ (hhconv y₁ x₁ x₂ (x₂ - 1) hs₁ hs₂ (by omega) (by omega))
        · exact hn₁ (hhconv y₁ x₂ x₁ (x₁ - 1) hs₂ hs₁ (by omega) (by omega))
      subst hx; rfl
    omega
private lemma polyomino_perimeter_ge {S : Finset (ℤ × ℤ)} (hS : IsPolyomino S) :
    2 * (xSpan S + ySpan S) ≤ edgePerimeter S :=
  (perimeter_ge_of_slices hS.1
    (fun _ hx => polyomino_col_nonempty hS (mem_Icc.mp hx).1 (mem_Icc.mp hx).2)
    (fun _ hy => polyomino_row_nonempty hS (mem_Icc.mp hy).1 (mem_Icc.mp hy).2)).1
private lemma polyomino_perimeter_eq_iff {S : Finset (ℤ × ℤ)} (hS : IsPolyomino S) :
    edgePerimeter S = 2 * (xSpan S + ySpan S) ↔ IsOrthogonallyConvex S :=
  (perimeter_ge_of_slices hS.1
    (fun _ hx => polyomino_col_nonempty hS (mem_Icc.mp hx).1 (mem_Icc.mp hx).2)
    (fun _ hy => polyomino_row_nonempty hS (mem_Icc.mp hy).1 (mem_Icc.mp hy).2)).2
private lemma polyplet_perimeter_ge_and_iff {S : Finset (ℤ × ℤ)} (hS : IsPolyplet S) :
    2 * (xSpan S + ySpan S) ≤ edgePerimeter S ∧
      (edgePerimeter S = 2 * (xSpan S + ySpan S) ↔ IsOrthogonallyConvex S) := by
  refine perimeter_ge_of_slices hS.1 (fun x hx => ?_) (fun y hy => ?_)
  · rcases mem_Icc.mp hx with ⟨hx1, hx2⟩
    obtain ⟨y₁, hy₁⟩ := exists_xMin hS.1
    obtain ⟨y₂, hy₂⟩ := exists_xMax hS.1
    exact walk_intermediate_fst (fun _ _ _ _ _ => trivial)
      (fun u v huv => ⟨huv.1, huv.2.1, by simp only [Adj8] at huv; omega⟩)
      (hS.2 _ hy₁ _ hy₂) hy₁ hx1 hx2
  · rcases mem_Icc.mp hy with ⟨hy1, hy2⟩
    obtain ⟨x₁, hx₁⟩ := exists_yMin hS.1
    obtain ⟨x₂, hx₂⟩ := exists_yMax hS.1
    have go : ∀ p q : ℤ × ℤ, Walk8 S p q →
        p ∈ S → p.2 ≤ y → y ≤ q.2 → ∃ x : ℤ, (x, y) ∈ S := by
      intro p q hw hp hpy
      induction hw with
      | refl =>
        intro hqp; rcases p with ⟨px, py⟩
        obtain rfl : py = y := by dsimp only at *; omega
        exact ⟨px, hp⟩
      | @tail b c _ hbc ih =>
        intro hcy
        by_cases hyb : y ≤ b.2
        · exact ih hyb
        · have hdy : (b.2 - c.2).natAbs ≤ 1 := by have h := hbc.2.2; unfold Adj8 at h; omega
          have hcy' : c.2 = y := by omega
          exact ⟨c.1, by rw [← hcy']; exact hbc.2.1⟩
    exact go _ _ (hS.2 _ hx₁ _ hx₂) hx₁ hy1 hy2
private lemma hole_inside_fill_box {P H F : Finset (ℤ × ℤ)}
    (hHP : ∀ u ∈ H, ∀ v, Adj4 u v → v ∈ H ∨ v ∈ P)
    (hPF : P ⊆ F) (hHF : H ⊆ F) (hHne : H.Nonempty) (hFne : F.Nonempty) :
    xMin F hFne + 1 ≤ xMin H hHne ∧ xMax H hHne + 1 ≤ xMax F hFne ∧
      yMin F hFne + 1 ≤ yMin H hHne ∧ yMax H hHne + 1 ≤ yMax F hFne := by
  have sub_or : ∀ u ∈ H, ∀ v, Adj4 u v → v ∈ F := fun u hu v huv =>
    (hHP u hu v huv).elim (fun h => hHF h) (fun h => hPF h)
  obtain ⟨y₁, hy₁⟩ := exists_xMin hHne
  obtain ⟨y₂, hy₂⟩ := exists_xMax hHne
  obtain ⟨x₁, hx₁⟩ := exists_yMin hHne
  obtain ⟨x₂, hx₂⟩ := exists_yMax hHne
  have h1 := mem_xMin_le hFne (sub_or _ hy₁ (xMin H hHne - 1, y₁)
    (adj4_cases.mpr (Or.inr (Or.inl rfl))))
  have h2 := mem_le_xMax hFne (sub_or _ hy₂ (xMax H hHne + 1, y₂)
    (adj4_cases.mpr (Or.inl rfl)))
  have h3 := mem_yMin_le hFne (sub_or _ hx₁ (x₁, yMin H hHne - 1)
    (adj4_cases.mpr (Or.inr (Or.inr (Or.inr rfl)))))
  have h4 := mem_le_yMax hFne (sub_or _ hx₂ (x₂, yMax H hHne + 1)
    (adj4_cases.mpr (Or.inr (Or.inr (Or.inl rfl)))))
  exact ⟨by omega, by omega, by omega, by omega⟩
private lemma span_fill_ge {P H F : Finset (ℤ × ℤ)}
    (hHP : ∀ u ∈ H, ∀ v, Adj4 u v → v ∈ H ∨ v ∈ P)
    (hPF : P ⊆ F) (hHF : H ⊆ F) (hHne : H.Nonempty) :
    xSpan H + 2 ≤ xSpan F ∧ ySpan H + 2 ≤ ySpan F := by
  have hFne : F.Nonempty := hHne.mono hHF
  rcases hole_inside_fill_box hHP hPF hHF hHne hFne with ⟨h1, h2, h3, h4⟩
  have hxH := xSpan_eq hHne
  have hxF := xSpan_eq hFne
  have hyH := ySpan_eq hHne
  have hyF := ySpan_eq hFne
  exact ⟨by omega, by omega⟩
private lemma fill_isPolyomino {P : Finset (ℤ × ℤ)} (hP : IsPolyomino P)
    {Hs : Finset (Finset (ℤ × ℤ))} (hHs : ∀ H ∈ Hs, IsHole P H) :
    IsPolyomino (P ∪ Hs.biUnion id) := by
  classical
  induction Hs using Finset.induction_on with
  | empty => simpa using hP
  | @insert H Ts hHT ih =>
    have hH : IsHole P H := hHs H (mem_insert_self H Ts)
    have ihP : IsPolyomino (P ∪ Ts.biUnion id) :=
      ih fun K hK => hHs K (mem_insert_of_mem hK)
    have hEq : P ∪ (insert H Ts).biUnion id = (P ∪ Ts.biUnion id) ∪ H := by
      ext p; simp only [mem_union, mem_biUnion, mem_insert, id_eq]
      constructor
      · rintro (hp | ⟨A, rfl | hA, hp⟩)
        · exact Or.inl (Or.inl hp)
        · exact Or.inr hp
        · exact Or.inl (Or.inr ⟨A, hA, hp⟩)
      · rintro ((hp | ⟨A, hA, hp⟩) | hp)
        · exact Or.inl hp
        · exact Or.inr ⟨A, Or.inr hA, hp⟩
        · exact Or.inr ⟨H, Or.inl rfl, hp⟩
    rw [hEq]; rcases hole_touches_polyomino hH with ⟨u, hu, v, hv, huv⟩
    exact ⟨ihP.1.mono subset_union_left, isFourConnected_union ihP.2 hH.2.1.2
        ⟨v, mem_union_left _ hv, u, hu, adj4_symm huv⟩⟩
private lemma polyomino_hole_card_ge_spans {P H : Finset (ℤ × ℤ)}
    (hP : IsPolyomino P) (hH : IsHole P H) :
    2 * (xSpan H + ySpan H) + 3 ≤ P.card := by
  have hF : IsPolyomino (P ∪ H) := by
    have := fill_isPolyomino hP (Hs := {H}) (fun K hK => by
      rw [mem_singleton] at hK; rwa [hK])
    simpa using this
  have hdec := boundary_decomposition_single hH
  have hpP := polyomino_perimeter_le hP
  have hpH := polyomino_perimeter_ge hH.2.1
  have hpF := polyomino_perimeter_ge hF
  rcases span_fill_ge hH.2.2 subset_union_left subset_union_right hH.2.1.1
    with ⟨hx, hy⟩
  omega

/-! #### Arithmetic properties of `s(n) = ⌈2 * √n⌉₊` -/

private noncomputable def sNat (n : ℕ) : ℕ :=
  ⌈2 * Real.sqrt (n : ℝ)⌉₊
private lemma ceil_two_sqrt_le_iff {n k : ℕ} :
    sNat n ≤ k ↔ 4 * n ≤ k ^ 2 := by
  unfold sNat; rw [Nat.ceil_le]; have hnn : (0 : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by positivity
  have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  constructor
  · intro h
    have hsq : (2 * Real.sqrt (n : ℝ)) ^ 2 ≤ (k : ℝ) ^ 2 :=
      pow_le_pow_left₀ hnn h 2
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)] at hsq
    exact_mod_cast hsq
  · intro h
    have hsq : (2 * Real.sqrt (n : ℝ)) ^ 2 ≤ (k : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
      exact_mod_cast h
    exact le_of_sq_le_sq hsq hk
private lemma ceil_two_sqrt_eq_iff {n k : ℕ} (hn : 1 ≤ n) :
    sNat n = k ↔ 1 ≤ k ∧ (k - 1) ^ 2 < 4 * n ∧ 4 * n ≤ k ^ 2 := by
  constructor
  · rintro rfl
    have hk : 1 ≤ sNat n := by
      by_contra h0
      have hz : sNat n ≤ 0 := by omega
      rw [ceil_two_sqrt_le_iff] at hz; omega
    have hhi : 4 * n ≤ (sNat n) ^ 2 := ceil_two_sqrt_le_iff.mp le_rfl
    have hlo : ¬ sNat n ≤ sNat n - 1 := by omega
    rw [ceil_two_sqrt_le_iff] at hlo; exact ⟨hk, by omega, hhi⟩
  · rintro ⟨hk, hlo, hhi⟩
    have h1 : sNat n ≤ k := ceil_two_sqrt_le_iff.mpr hhi
    have h2 : ¬ sNat n ≤ k - 1 := by rw [ceil_two_sqrt_le_iff]; omega
    omega

/-- Exact integer-square-root identity `⌈2 * √n⌉₊ = Nat.sqrt (4 * n - 1) + 1` for every `n ≥ 1`. -/
theorem ceil_two_sqrt_eq_nat_sqrt (n : ℕ) (hn : 1 ≤ n) :
    ⌈2 * Real.sqrt (n : ℝ)⌉₊ = Nat.sqrt (4 * n - 1) + 1 := by
  change sNat n = Nat.sqrt (4 * n - 1) + 1
  rw [ceil_two_sqrt_eq_iff hn]; have h1 := Nat.sqrt_le (4 * n - 1)
  have h2 := Nat.lt_succ_sqrt (4 * n - 1)
  refine ⟨by omega, ?_, ?_⟩
  · simp only [add_tsub_cancel_right, sq]; omega
  · have : 4 * n - 1 < (Nat.sqrt (4 * n - 1) + 1) ^ 2 := by simpa [sq] using h2
    omega
private lemma ceil_two_sqrt_le_add {n w l : ℕ} (h : n ≤ w * l) :
    sNat n ≤ w + l := by
  rw [ceil_two_sqrt_le_iff]; have ham : 4 * (w * l) ≤ (w + l) ^ 2 := by
    have hsq : 0 ≤ ((w : ℤ) - (l : ℤ)) ^ 2 := sq_nonneg _
    have hz : 4 * ((w : ℤ) * l) ≤ ((w : ℤ) + l) ^ 2 := by linarith
    exact_mod_cast hz
  omega
private lemma quasiSquare_params {n : ℕ} (hn : 1 ≤ n) :
    let s := sNat n
    let w := (s + 1) / 2
    let l := s / 2
    2 ≤ s ∧ w + l = s ∧ 1 ≤ l ∧ l ≤ w ∧ w ≤ l + 1 ∧ w * (l - 1) < n ∧ n ≤ w * l := by
  intro s w l
  have hs_iff := (ceil_two_sqrt_eq_iff hn).mp (rfl : sNat n = s)
  rcases hs_iff with ⟨_, hlo, hhi⟩
  change (s - 1) ^ 2 < 4 * n at hlo; change 4 * n ≤ s ^ 2 at hhi
  have hs2 : 2 ≤ s := by
    by_contra hlt
    have hs1 : s ≤ 1 := by omega
    rcases (show s = 0 ∨ s = 1 by omega) with hs | hs <;> (rw [hs] at hhi; omega)
  have hwl : w + l = s := by omega
  have hl1 : 1 ≤ l := by omega
  have hlw : l ≤ w := by omega
  have hwl1 : w ≤ l + 1 := by omega
  have hprod_hi : s ^ 2 ≤ 4 * (w * l) + 1 := by
    by_cases he : s % 2 = 0
    · rw [show w = l by omega, show s = 2 * l by omega,
        show (2 * l) ^ 2 = 4 * (l * l) by ring1]; omega
    · rw [show w = l + 1 by omega, show s = 2 * l + 1 by omega,
        show (2 * l + 1) ^ 2 = 4 * ((l + 1) * l) + 1 by ring1]
  have hn_hi : n ≤ w * l := by omega
  have hprod_lo : 4 * (w * (l - 1)) ≤ (s - 1) ^ 2 := by
    rw [show s - 1 = w + (l - 1) by omega]; zify
    have h0 := sq_nonneg ((w : ℤ) - ((l - 1 : ℕ) : ℤ))
    have hid : ((w : ℤ) + (l - 1 : ℕ)) ^ 2 - 4 * (w * (l - 1 : ℕ)) =
      (w - (l - 1 : ℕ)) ^ 2 := by ring1
    omega
  have hn_lo : w * (l - 1) < n := by omega
  exact ⟨hs2, hwl, hl1, hlw, hwl1, hn_lo, hn_hi⟩

/-! #### Unified quasi-square hole and optimal enclosing polyomino construction -/

private noncomputable def quasiHole (w l r : ℕ) : Finset (ℤ × ℤ) :=
  (Ico (0 : ℤ) (w : ℤ) ×ˢ Ico (0 : ℤ) ((l - 1 : ℕ) : ℤ)) ∪
    (Ico (0 : ℤ) (r : ℤ) ×ˢ {((l - 1 : ℕ) : ℤ)})

private noncomputable def quasiFill (w l r : ℕ) : Finset (ℤ × ℤ) :=
  ((Icc (-1 : ℤ) (w : ℤ) ×ˢ Ico (-1 : ℤ) (l : ℤ)) ∪
    (Icc (-1 : ℤ) (r : ℤ) ×ˢ {(l : ℤ)})).erase ((w : ℤ), (-1 : ℤ))

private noncomputable def quasiFrame (w l r : ℕ) : Finset (ℤ × ℤ) :=
  quasiFill w l r \ quasiHole w l r
private lemma mem_quasiHole {w l r : ℕ} {p : ℤ × ℤ} :
    p ∈ quasiHole w l r ↔
      (0 ≤ p.1 ∧ p.1 < (w : ℤ) ∧ 0 ≤ p.2 ∧ p.2 < ((l - 1 : ℕ) : ℤ)) ∨
        (0 ≤ p.1 ∧ p.1 < (r : ℤ) ∧ p.2 = ((l - 1 : ℕ) : ℤ)) := by
  rcases p with ⟨x, y⟩
  simp only [quasiHole, mem_union, mem_product, mem_Ico, mem_singleton, and_assoc]
private lemma mem_quasiFill {w l r : ℕ} {p : ℤ × ℤ} :
    p ∈ quasiFill w l r ↔
      p ≠ ((w : ℤ), (-1 : ℤ)) ∧
        ((-1 ≤ p.1 ∧ p.1 ≤ (w : ℤ) ∧ -1 ≤ p.2 ∧ p.2 < (l : ℤ)) ∨
          (-1 ≤ p.1 ∧ p.1 ≤ (r : ℤ) ∧ p.2 = (l : ℤ))) := by
  rcases p with ⟨x, y⟩
  simp only [quasiFill, mem_erase, mem_union, mem_product,
    mem_Icc, mem_Ico, mem_singleton, and_assoc]
private lemma card_quasiHole {w l r : ℕ} :
    (quasiHole w l r).card = w * (l - 1) + r := by
  unfold quasiHole; rw [card_union_of_disjoint]
  · simp [Int.card_Ico]
  · rw [disjoint_left]
    intro p hp1 hp2
    simp only [mem_product, mem_Ico, mem_singleton] at hp1 hp2; omega
private lemma card_quasiFill {w l r : ℕ} (hl : 1 ≤ l) :
    (quasiFill w l r).card = (w + 2) * (l + 1) + (r + 2) - 1 := by
  unfold quasiFill; have hmem : ((w : ℤ), (-1 : ℤ)) ∈
      (Icc (-1 : ℤ) (w : ℤ) ×ˢ Ico (-1 : ℤ) (l : ℤ)) ∪
        (Icc (-1 : ℤ) (r : ℤ) ×ˢ {(l : ℤ)}) := by
    apply mem_union_left
    simp only [mem_product, mem_Icc, mem_Ico]; omega
  rw [card_erase_of_mem hmem, card_union_of_disjoint]
  · simp only [card_product, Int.card_Icc, Int.card_Ico, card_singleton, mul_one]
    have h1 : ((w : ℤ) + 1 - -1).toNat = w + 2 := by omega
    have h2 : ((l : ℤ) - -1).toNat = l + 1 := by omega
    have h3 : ((r : ℤ) + 1 - -1).toNat = r + 2 := by omega
    rw [h1, h2, h3]
  · rw [disjoint_left]
    intro p hp1 hp2
    simp only [mem_product, mem_Ico, mem_singleton] at hp1 hp2; omega
private lemma walk4_horiz {S : Finset (ℤ × ℤ)} {y x₁ x₂ : ℤ} (hle : x₁ ≤ x₂)
    (hmem : ∀ x, x₁ ≤ x → x ≤ x₂ → (x, y) ∈ S) :
    Walk4 S (x₁, y) (x₂, y) := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ, x₂ = x₁ + d := ⟨(x₂ - x₁).toNat, by omega⟩
  subst hd
  induction d with
  | zero => simpa using Relation.ReflTransGen.refl
  | succ d ih =>
    refine (ih (by omega) (fun x hx1 hx2 => hmem x hx1 (by omega))).tail ?_
    refine ⟨hmem (x₁ + d) (by omega) (by omega), hmem (x₁ + ↑(d + 1)) (by omega) (by omega), ?_⟩
    rw [adj4_cases]
    left
    apply Prod.ext <;> (simp; try omega)
private lemma walk4_vert {S : Finset (ℤ × ℤ)} {x y₁ y₂ : ℤ} (hle : y₁ ≤ y₂)
    (hmem : ∀ y, y₁ ≤ y → y ≤ y₂ → (x, y) ∈ S) :
    Walk4 S (x, y₁) (x, y₂) := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ, y₂ = y₁ + d := ⟨(y₂ - y₁).toNat, by omega⟩
  subst hd
  induction d with
  | zero => simpa using Relation.ReflTransGen.refl
  | succ d ih =>
    refine (ih (by omega) (fun y hy1 hy2 => hmem y hy1 (by omega))).tail ?_
    refine ⟨hmem (y₁ + d) (by omega) (by omega), hmem (y₁ + ↑(d + 1)) (by omega) (by omega), ?_⟩
    rw [adj4_cases]
    right; right; left
    apply Prod.ext <;> (simp; try omega)
private lemma walk4_horiz_any {S : Finset (ℤ × ℤ)} {y x₁ x₂ : ℤ}
    (hmem : ∀ x, min x₁ x₂ ≤ x → x ≤ max x₁ x₂ → (x, y) ∈ S) :
    Walk4 S (x₁, y) (x₂, y) := by
  rcases le_total x₁ x₂ with h | h
  · exact walk4_horiz h fun x hx1 hx2 => hmem x (by omega) (by omega)
  · exact walk4_symm (walk4_horiz h fun x hx1 hx2 => hmem x (by omega) (by omega))
private lemma walk4_vert_any {S : Finset (ℤ × ℤ)} {x y₁ y₂ : ℤ}
    (hmem : ∀ y, min y₁ y₂ ≤ y → y ≤ max y₁ y₂ → (x, y) ∈ S) :
    Walk4 S (x, y₁) (x, y₂) := by
  rcases le_total y₁ y₂ with h | h
  · exact walk4_vert h fun y hy1 hy2 => hmem y (by omega) (by omega)
  · exact walk4_symm (walk4_vert h fun y hy1 hy2 => hmem y (by omega) (by omega))
private lemma quasiHole_isPolyomino {w l r : ℕ} (hl : 1 ≤ l) (hr : 1 ≤ r) (hrw : r ≤ w) :
    IsPolyomino (quasiHole w l r) := by
  have h0 : ((0 : ℤ), (0 : ℤ)) ∈ quasiHole w l r := by
    rw [mem_quasiHole]
    by_cases hl1 : l = 1
    · right; subst hl1; simp; omega
    · left; simp; omega
  refine ⟨⟨(0, 0), h0⟩, isFourConnected_of_root h0 fun ⟨x, y⟩ hp => ?_⟩
  rw [mem_quasiHole] at hp; have hspine : ∀ z, 0 ≤ z → z ≤ y → ((0 : ℤ), z) ∈ quasiHole w l r := by
    intro z hz1 hz2
    rw [mem_quasiHole]; simp only
    omega
  have hrow : ∀ t, 0 ≤ t → t ≤ x → (t, y) ∈ quasiHole w l r := by
    intro t ht1 ht2
    rw [mem_quasiHole]; simp only
    omega
  have hy0 : 0 ≤ y := by omega
  have hx0 : 0 ≤ x := by omega
  exact (walk4_vert hy0 hspine).trans (walk4_horiz hx0 hrow)
private lemma quasiHole_orthConvex {w l r : ℕ} (hrw : r ≤ w) :
    IsOrthogonallyConvex (quasiHole w l r) := by
  refine ⟨?_, ?_⟩
  · intro x y₁ y₂ y h1 h2 hle1 hle2
    rw [mem_quasiHole] at h1 h2 ⊢; simp only at h1 h2 ⊢; omega
  · intro y x₁ x₂ x h1 h2 hle1 hle2
    rw [mem_quasiHole] at h1 h2 ⊢; simp only at h1 h2 ⊢; omega
private lemma quasiFrame_spec {w l r : ℕ} (hl : 1 ≤ l) (hr : 1 ≤ r) (hrw : r ≤ w)
    (hl1 : l = 1 → r = w) :
    IsPolyomino (quasiFrame w l r) ∧ IsHole (quasiFrame w l r) (quasiHole w l r) ∧
      (quasiHole w l r).card = w * (l - 1) + r ∧
      (quasiFrame w l r).card = 2 * (w + l) + 3 ∧
      edgePerimeter (quasiHole w l r) = 2 * (w + l) := by
  let H := quasiHole w l r
  let F := quasiFill w l r
  let P := quasiFrame w l r
  have hsub : H ⊆ F := by
    intro ⟨x, y⟩ hp
    rw [mem_quasiHole] at hp; rw [mem_quasiFill]; simp only [ne_eq, Prod.mk.injEq] at hp ⊢; omega
  have hHcard : H.card = w * (l - 1) + r := card_quasiHole
  have hFcard : F.card = (w + 2) * (l + 1) + (r + 2) - 1 := card_quasiFill hl
  have hPcard : P.card = 2 * (w + l) + 3 := by
    change (F \ H).card = 2 * (w + l) + 3
    rw [card_sdiff_of_subset hsub, hFcard, hHcard]; have hmul : w * (l - 1) + w = w * l := by
      cases l with
      | zero => omega
      | succ l' => simp [Nat.mul_succ]
    have h1 : (w + 2) * (l + 1) = w * l + w + 2 * l + 2 := by ring1
    have h2 : w * (l - 1) ≤ w * l := by omega
    omega
  have memP : ∀ x y : ℤ, (x, y) ∈ P ↔ (x, y) ∈ F ∧ (x, y) ∉ H := fun x y => mem_sdiff
  have hleft : ∀ y : ℤ, -1 ≤ y → y ≤ (l : ℤ) → ((-1 : ℤ), y) ∈ P := by
    intro y hy1 hy2
    rw [memP, mem_quasiFill, mem_quasiHole]; simp only [ne_eq, Prod.mk.injEq]; omega
  have hbot : ∀ x : ℤ, -1 ≤ x → x ≤ (w : ℤ) - 1 → (x, (-1 : ℤ)) ∈ P := by
    intro x hx1 hx2
    rw [memP, mem_quasiFill, mem_quasiHole]; simp only [ne_eq, Prod.mk.injEq]; omega
  have hl_sub : ((l - 1 : ℕ) : ℤ) = (l : ℤ) - 1 := by omega
  have htop : ∀ x : ℤ, -1 ≤ x → x ≤ (r : ℤ) → (x, (l : ℤ)) ∈ P := by
    intro x hx1 hx2
    rw [memP, mem_quasiFill, mem_quasiHole, hl_sub]
    refine ⟨⟨fun h => by have := (Prod.mk.inj h).2; omega, Or.inr ⟨hx1, hx2, rfl⟩⟩, ?_⟩
    dsimp only; omega
  have hstep_row : ∀ x : ℤ, (r : ℤ) ≤ x → x ≤ (w : ℤ) → (x, ((l - 1 : ℕ) : ℤ)) ∈ P := by
    intro x hx1 hx2
    rw [memP, mem_quasiFill, mem_quasiHole]; simp only [ne_eq, Prod.mk.injEq]; omega
  have hright : ∀ y : ℤ, 0 ≤ y → y ≤ ((l - 1 : ℕ) : ℤ) → ((w : ℤ), y) ∈ P := by
    intro y hy1 hy2
    rw [memP, mem_quasiFill, mem_quasiHole]; simp only [ne_eq, Prod.mk.injEq]; omega
  have hroot : ((-1 : ℤ), (l : ℤ)) ∈ P := hleft l (by omega) le_rfl
  have hconnP : IsFourConnected P := by
    refine isFourConnected_of_root hroot fun ⟨x, y⟩ hp => ?_
    have hp' := hp
    rw [memP, mem_quasiFill, mem_quasiHole] at hp'; simp only [ne_eq, Prod.mk.injEq] at hp'
    by_cases hx_neg : x = -1
    · subst hx_neg
      exact walk4_vert_any fun z hz1 hz2 => hleft z (by omega) (by omega)
    · by_cases hy_neg : y = -1
      · subst hy_neg
        exact (walk4_vert_any fun z hz1 hz2 => hleft z (by omega) (by omega)).trans
          (walk4_horiz (by omega) fun t ht1 ht2 => hbot t ht1 (by omega))
      · by_cases hy_top : y = (l : ℤ)
        · subst hy_top
          exact walk4_horiz (by omega) fun t ht1 ht2 => htop t ht1 (by omega)
        · have w_to_r : Walk4 P
              ((-1 : ℤ), (l : ℤ)) ((r : ℤ), ((l - 1 : ℕ) : ℤ)) :=
            (walk4_horiz (by omega) fun t ht1 ht2 => htop t ht1 (by omega)).trans
              (Relation.ReflTransGen.single
                ⟨htop r (by omega) le_rfl, hstep_row r le_rfl (by omega),
                  by rw [adj4_cases]; right; right; right; apply Prod.ext <;> (simp; try omega)⟩)
          by_cases hy_step : y = ((l - 1 : ℕ) : ℤ)
          · subst hy_step
            exact w_to_r.trans
              (walk4_horiz (by omega) fun t ht1 ht2 => hstep_row t ht1 (by omega))
          · have hx_w : x = (w : ℤ) := by omega
            subst hx_w
            exact (w_to_r.trans
              (walk4_horiz (by omega) fun t ht1 ht2 => hstep_row t ht1 (by omega))).trans
              (walk4_vert_any fun z hz1 hz2 => hright z (by omega) (by omega))
  have hPpoly : IsPolyomino P := ⟨⟨(-1, l), hroot⟩, hconnP⟩
  have hHpoly : IsPolyomino H := quasiHole_isPolyomino hl hr hrw
  have hHole : IsHole P H := by
    refine ⟨sdiff_disjoint, hHpoly, fun ⟨x, y⟩ hu ⟨x', y'⟩ huv => ?_⟩
    by_cases hvH : (x', y') ∈ H
    · exact Or.inl hvH
    · right
      refine mem_sdiff.mpr ⟨?_, hvH⟩
      rw [mem_quasiHole] at hu; rw [mem_quasiFill]; rw [adj4_cases] at huv
      simp only [ne_eq, Prod.mk.injEq] at hu huv ⊢; omega
  have hxH : xSpan H = w := by
    have hx := xSpan_eq hHpoly.1
    have h0 : ((0 : ℤ), (0 : ℤ)) ∈ H := by rw [mem_quasiHole]; simp only; omega
    have h1 := mem_xMin_le hHpoly.1 h0
    have h2 : 0 ≤ xMin H hHpoly.1 := by
      obtain ⟨y, hy⟩ := exists_xMin hHpoly.1
      rw [mem_quasiHole] at hy; simp only at hy; omega
    have h3 : xMax H hHpoly.1 ≤ (w : ℤ) - 1 := by
      obtain ⟨y, hy⟩ := exists_xMax hHpoly.1
      rw [mem_quasiHole] at hy; simp only at hy; omega
    have hw1 : ((w : ℤ) - 1, (0 : ℤ)) ∈ H := by
      rw [mem_quasiHole]; simp only
      by_cases h : l = 1
      · right; have := hl1 h; omega
      · left; omega
    have h4 := mem_le_xMax hHpoly.1 hw1
    omega
  have hyH : ySpan H = l := by
    have hy := ySpan_eq hHpoly.1
    have h0 : ((0 : ℤ), (0 : ℤ)) ∈ H := by rw [mem_quasiHole]; simp only; omega
    have ht : ((0 : ℤ), ((l - 1 : ℕ) : ℤ)) ∈ H := by
      rw [mem_quasiHole]; exact Or.inr ⟨le_refl 0, by dsimp only; omega, rfl⟩
    have h1 := mem_yMin_le hHpoly.1 h0
    have h2 : 0 ≤ yMin H hHpoly.1 := by
      obtain ⟨x, hx⟩ := exists_yMin hHpoly.1
      rw [mem_quasiHole] at hx; simp only at hx; omega
    have h3 : yMax H hHpoly.1 ≤ ((l - 1 : ℕ) : ℤ) := by
      obtain ⟨x, hx⟩ := exists_yMax hHpoly.1
      rw [mem_quasiHole] at hx; simp only at hx; omega
    have h4 := mem_le_yMax hHpoly.1 ht
    omega
  have hperim : edgePerimeter H = 2 * (w + l) := by
    rw [(polyomino_perimeter_eq_iff hHpoly).mpr (quasiHole_orthConvex hrw), hxH, hyH]
  exact ⟨hPpoly, hHole, hHcard, hPcard, hperim⟩
private lemma exists_quasiFrame (n : ℕ) (hn : 1 ≤ n) :
    let s := sNat n
    let w := (s + 1) / 2
    let l := s / 2
    let r := n - w * (l - 1)
    IsPolyomino (quasiFrame w l r) ∧ IsHole (quasiFrame w l r) (quasiHole w l r) ∧
      (quasiHole w l r).card = n ∧ (quasiFrame w l r).card = 2 * s + 3 ∧
      edgePerimeter (quasiHole w l r) = 2 * s := by
  rcases quasiSquare_params hn with ⟨_, hwl, hl1, _, _, hn_lo, hn_hi⟩
  set s := sNat n; set w := (s + 1) / 2; set l := s / 2; set r := n - w * (l - 1)
  have hr1 : 1 ≤ r := by omega
  have hrw : r ≤ w := by
    have : w * (l - 1) + w = w * l := by
      rcases Nat.exists_eq_succ_of_ne_zero (show l ≠ 0 by omega) with ⟨l', hl'⟩
      rw [hl']; simp [Nat.mul_succ]
    omega
  have hlr : l = 1 → r = w := by
    intro hl
    have hs : s = 2 ∨ s = 3 := by omega
    rcases hs with hs | hs
    · have hw : w = 1 := by omega
      have hhi : 4 * n ≤ 4 := by
        have := ceil_two_sqrt_le_iff.mp (show sNat n ≤ 2 by omega); omega
      simp [r, hl, hw]; omega
    · have hw : w = 2 := by omega
      have hlo : ¬ sNat n ≤ 2 := by omega
      rw [ceil_two_sqrt_le_iff] at hlo
      have hhi := ceil_two_sqrt_le_iff.mp (show sNat n ≤ 3 by omega)
      simp [r, hl, hw]; omega
  rcases quasiFrame_spec hl1 hr1 hrw hlr with ⟨hP, hH, hcH, hcP, hpH⟩
  exact ⟨hP, hH, by rw [hcH]; omega, by rw [hcP, hwl], by rw [hpH, hwl]⟩

/-- Self-contained proof of the Harary-Harborth minimum-perimeter theorem (OEIS A027709): for
every `n ≥ 1`, the least edge perimeter of an `n`-cell polyomino is `2 * ⌈2 * √n⌉₊`. -/
theorem min_polyomino_perimeter (n : ℕ) (hn : 1 ≤ n) :
    IsLeast {p : ℕ | ∃ H : Finset (ℤ × ℤ), IsPolyomino H ∧ H.card = n ∧ edgePerimeter H = p}
      (2 * ⌈2 * Real.sqrt (n : ℝ)⌉₊) := by
  refine ⟨?_, ?_⟩
  · rcases exists_quasiFrame n hn with ⟨_, hH, hcH, _, hpH⟩
    exact ⟨_, hH.2.1, hcH, hpH⟩
  · rintro _ ⟨H, hH, rfl, rfl⟩
    have hp := polyomino_perimeter_ge hH
    have hs := ceil_two_sqrt_le_add (card_le_xSpan_mul_ySpan H)
    change 2 * sNat H.card ≤ edgePerimeter H
    omega

/-- **Main Theorem 1 (Resolution of OEIS A283056 — Conjecture of Dmitry Kamenetsky, 2017, and
Peter Exley, 2026)**: for every `n ≥ 1`, the least cardinality of a polyomino in `ℤ × ℤ` admitting
a hole of size `n` is `2 * ⌈2 * √n⌉₊ + 3`. -/
theorem oeis_a283056 (n : ℕ) (hn : 1 ≤ n) :
    IsLeast (enclosingSizes n) (2 * ⌈2 * Real.sqrt (n : ℝ)⌉₊ + 3) := by
  refine ⟨?_, ?_⟩
  · rcases exists_quasiFrame n hn with ⟨hP, hH, hcH, hcP, _⟩
    exact ⟨_, _, hP, hH, hcH, hcP⟩
  · rintro _ ⟨P, H, hP, hH, rfl, rfl⟩
    have hcard := polyomino_hole_card_ge_spans hP hH
    have hs := ceil_two_sqrt_le_add (card_le_xSpan_mul_ySpan H)
    change 2 * sNat H.card + 3 ≤ P.card
    omega

/-- Explicit formula for `minEnclosingSize n` (OEIS A283056) in both real-ceiling and
integer-square-root forms, together with universal oddness for all `n ≥ 1`. -/
theorem minEnclosingSize_eq_and_odd (n : ℕ) (hn : 1 ≤ n) :
    minEnclosingSize n = 2 * ⌈2 * Real.sqrt (n : ℝ)⌉₊ + 3 ∧
      minEnclosingSize n = 2 * Nat.sqrt (4 * n - 1) + 5 ∧
      Odd (minEnclosingSize n) := by
  have h1 : minEnclosingSize n = 2 * ⌈2 * Real.sqrt (n : ℝ)⌉₊ + 3 := by
    unfold minEnclosingSize; rw [if_neg (by omega)]
    exact (oeis_a283056 n hn).csInf_eq
  have h2 : minEnclosingSize n = 2 * Nat.sqrt (4 * n - 1) + 5 := by
    rw [h1, ceil_two_sqrt_eq_nat_sqrt n hn]; ring1
  exact ⟨h1, h2, ⟨Nat.sqrt (4 * n - 1) + 2, by rw [h2]; ring1⟩⟩

/-- Verification of all `50` tabulated entries `a(0), a(1), ..., a(49)` of OEIS A283056
(Kamenetsky's `a(0)..a(6)` and Exley's `a(7)..a(49)`). -/
theorem minEnclosingSize_initial_fifty :
    (List.range 50).map minEnclosingSize =
      [0, 7, 9, 11, 11, 13, 13, 15, 15, 15, 17, 17, 17, 19, 19, 19, 19,
       21, 21, 21, 21, 23, 23, 23, 23, 23, 25, 25, 25, 25, 25, 27, 27, 27, 27, 27, 27,
       29, 29, 29, 29, 29, 29, 31, 31, 31, 31, 31, 31, 31] := by
  have v : ∀ n k : ℕ, 1 ≤ n → k * k ≤ 4 * n - 1 → 4 * n - 1 < (k + 1) * (k + 1) →
      minEnclosingSize n = 2 * k + 5 := fun n k hn hlo hhi => by
    rw [(minEnclosingSize_eq_and_odd n hn).2.1,
      le_antisymm (Nat.le_of_lt_succ (Nat.sqrt_lt.mpr hhi)) (Nat.le_sqrt.mpr hlo)]
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  rw [List.getElem_map, List.getElem_range]; simp only [List.length_map, List.length_range] at h1
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ (3 ≤ i ∧ i ≤ 4) ∨ (5 ≤ i ∧ i ≤ 6) ∨ (7 ≤ i ∧ i ≤ 9) ∨
      (10 ≤ i ∧ i ≤ 12) ∨ (13 ≤ i ∧ i ≤ 16) ∨ (17 ≤ i ∧ i ≤ 20) ∨ (21 ≤ i ∧ i ≤ 25) ∨
      (26 ≤ i ∧ i ≤ 30) ∨ (31 ≤ i ∧ i ≤ 36) ∨ (37 ≤ i ∧ i ≤ 42) ∨ (43 ≤ i ∧ i ≤ 49) by omega) with
    rfl | rfl | rfl | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ |
      ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
  · simp [minEnclosingSize]
  · exact v 1 1 (by omega) (by omega) (by omega)
  · exact v 2 2 (by omega) (by omega) (by omega)
  · rw [v i 3 (by omega) (by omega) (by omega)]
    rcases (show i = 3 ∨ i = 4 by omega) with rfl | rfl <;> rfl
  · rw [v i 4 (by omega) (by omega) (by omega)]
    rcases (show i = 5 ∨ i = 6 by omega) with rfl | rfl <;> rfl
  · rw [v i 5 (by omega) (by omega) (by omega)]
    rcases (show i = 7 ∨ i = 8 ∨ i = 9 by omega) with rfl | rfl | rfl <;> rfl
  · rw [v i 6 (by omega) (by omega) (by omega)]
    rcases (show i = 10 ∨ i = 11 ∨ i = 12 by omega) with rfl | rfl | rfl <;> rfl
  · rw [v i 7 (by omega) (by omega) (by omega)]
    rcases (show i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 by omega) with rfl | rfl | rfl | rfl <;> rfl
  · rw [v i 8 (by omega) (by omega) (by omega)]
    rcases (show i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 by omega) with rfl | rfl | rfl | rfl <;> rfl
  · rw [v i 9 (by omega) (by omega) (by omega)]
    rcases (show i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 by omega) with
      rfl | rfl | rfl | rfl | rfl <;> rfl
  · rw [v i 10 (by omega) (by omega) (by omega)]
    rcases (show i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 by omega) with
      rfl | rfl | rfl | rfl | rfl <;> rfl
  · rw [v i 11 (by omega) (by omega) (by omega)]
    rcases (show i = 31 ∨ i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · rw [v i 12 (by omega) (by omega) (by omega)]
    rcases (show i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · rw [v i 13 (by omega) (by omega) (by omega)]
    rcases (show i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 ∨ i = 48 ∨ i = 49 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- No polyomino of size at most `6` encloses a hole, and for every `m ≥ 7` the greatest hole size
enclosed by any `m`-omino is the exact quarter-square `((m - 3) / 2) ^ 2 / 4`
(OEIS A002620 at `⌊(m - 3) / 2⌋`). -/
theorem dual_max_enclosed_hole :
    (∀ P H : Finset (ℤ × ℤ), IsPolyomino P → IsHole P H → 7 ≤ P.card) ∧
      ∀ m : ℕ, 7 ≤ m →
        IsGreatest
          {n : ℕ | ∃ P H : Finset (ℤ × ℤ),
            IsPolyomino P ∧ IsHole P H ∧ P.card = m ∧ H.card = n}
          (((m - 3) / 2) ^ 2 / 4) := by
  refine ⟨?_, ?_⟩
  · intro P H hP hH
    have hn : 1 ≤ H.card := card_pos.mpr hH.2.1.1
    have hle : 2 * sNat H.card + 3 ≤ P.card :=
      (oeis_a283056 H.card hn).2 ⟨P, H, hP, hH, rfl, rfl⟩
    have hs : 2 ≤ sNat H.card := (quasiSquare_params hn).1
    omega
  · intro m hm
    set k := (m - 3) / 2; set N := k ^ 2 / 4; have hk2 : 2 ≤ k := by omega
    have hN1 : 1 ≤ N := by
      have : 4 ≤ k ^ 2 := by simpa using Nat.pow_le_pow_left (show 2 ≤ k by omega) 2
      omega
    refine ⟨?_, ?_⟩
    · have hsN : sNat N ≤ k := ceil_two_sqrt_le_iff.mpr (by omega)
      rcases exists_quasiFrame N hN1 with ⟨hP₀, hH₀, hcH₀, hcP₀, _⟩
      set P₀ := quasiFrame ((sNat N + 1) / 2) (sNat N / 2)
        (N - ((sNat N + 1) / 2) * (sNat N / 2 - 1))
      set H₀ := quasiHole ((sNat N + 1) / 2) (sNat N / 2)
        (N - ((sNat N + 1) / 2) * (sNat N / 2 - 1))
      have hle_m : P₀.card ≤ m := by omega
      set t := m - P₀.card
      let tail : Finset (ℤ × ℤ) := (Icc (-1 - (t : ℤ)) (-2 : ℤ)) ×ˢ {(0 : ℤ)}
      have hdisj_tP : Disjoint P₀ tail := by
        rw [disjoint_right]
        intro ⟨x, y⟩ ht
        simp only [tail, mem_product, mem_Icc, mem_singleton] at ht
        intro hp
        have hf := (mem_sdiff.mp hp).1
        rw [mem_quasiFill] at hf; omega
      have hdisj_tH : Disjoint tail H₀ := by
        rw [disjoint_left]; rintro ⟨x, y⟩ ht hh
        simp only [tail, mem_product, mem_Icc, mem_singleton] at ht; rw [mem_quasiHole] at hh
        simp only at hh; omega
      have htail_card : tail.card = t := by
        simp only [tail, card_product, Int.card_Icc, card_singleton, mul_one]; omega
      have hm10 : ((-1 : ℤ), (0 : ℤ)) ∈ P₀ := by
        have hl : 1 ≤ sNat N / 2 := (quasiSquare_params hN1).2.2.1
        refine mem_sdiff.mpr ⟨?_, ?_⟩
        · rw [mem_quasiFill]; simp only [ne_eq, Prod.mk.injEq]; omega
        · rw [mem_quasiHole]; simp only; omega
      have hconn_union : IsFourConnected (P₀ ∪ tail) := by
        rcases Nat.eq_zero_or_pos t with ht0 | htpos
        · have hte : tail = ∅ := card_eq_zero.mp (htail_card.trans ht0)
          simpa [hte] using hP₀.2
        · have hconn_t : IsFourConnected tail := by
            have hr : ((-2 : ℤ), (0 : ℤ)) ∈ tail := by
              exact mem_product.mpr
                ⟨mem_Icc.mpr ⟨by omega, by omega⟩, mem_singleton_self 0⟩
            apply isFourConnected_of_root hr; rintro ⟨x, y⟩ hxy
            simp only [tail, mem_product, mem_Icc, mem_singleton] at hxy
            rcases hxy with ⟨hxy, rfl⟩
            exact walk4_horiz_any fun z hz1 hz2 => by
              exact mem_product.mpr
                ⟨mem_Icc.mpr ⟨by omega, by omega⟩, mem_singleton_self 0⟩
          refine isFourConnected_union hP₀.2 hconn_t ⟨(-1, 0), hm10, (-2, 0), ?_, ?_⟩
          · exact mem_product.mpr
                ⟨mem_Icc.mpr ⟨by omega, by omega⟩, mem_singleton_self 0⟩
          · rw [adj4_cases]; right; left; apply Prod.ext <;> simp
      refine ⟨P₀ ∪ tail, H₀, ⟨⟨(-1, 0), mem_union_left _ hm10⟩, hconn_union⟩, ?_, ?_, hcH₀⟩
      · refine ⟨disjoint_union_left.mpr ⟨hH₀.1, hdisj_tH⟩, hH₀.2.1, fun u hu v huv => ?_⟩
        exact (hH₀.2.2 u hu v huv).imp_right fun hv => mem_union_left tail hv
      · rw [card_union_of_disjoint hdisj_tP, htail_card]; omega
    · rintro n ⟨P, H, hP, hH, rfl, rfl⟩
      have hn : 1 ≤ H.card := card_pos.mpr hH.2.1.1
      have hle : 2 * sNat H.card + 3 ≤ P.card :=
        (oeis_a283056 H.card hn).2 ⟨P, H, hP, hH, rfl, rfl⟩
      have hsk : sNat H.card ≤ k := by omega
      have h4 := ceil_two_sqrt_le_iff.mp hsk
      omega

/-! ### Section 2: Complete extremal rigidity, 2-regular 8-corona cycle, and corona-bridge law -/

/-- **Main Theorem 2a (Complete Extremal Rigidity)**: for `n ≥ 1`, a polyomino-hole pair `(P, H)`
with `|H| = n` achieves the minimum cardinality `|P| = minEnclosingSize n` if and only if `P` is a
tree polyomino, `H` is the unique hole of `P`, both `H` and `P ∪ H` are orthogonally convex,
`xSpan H + ySpan H = ⌈2 * √n⌉₊`, `xSpan (P ∪ H) = xSpan H + 2`, and
`ySpan (P ∪ H) = ySpan H + 2`. -/
theorem extremal_enclosing_iff {P H : Finset (ℤ × ℤ)} {n : ℕ}
    (hn : 1 ≤ n) (hP : IsPolyomino P) (hH : IsHole P H) (hcard : H.card = n) :
    P.card = minEnclosingSize n ↔
      IsTreePolyomino P ∧
        (∀ H' : Finset (ℤ × ℤ), IsHole P H' → H' = H) ∧
        IsOrthogonallyConvex H ∧
        IsOrthogonallyConvex (P ∪ H) ∧
        xSpan H + ySpan H = ⌈2 * Real.sqrt (n : ℝ)⌉₊ ∧
        xSpan (P ∪ H) = xSpan H + 2 ∧
        ySpan (P ∪ H) = ySpan H + 2 := by
  rw [(minEnclosingSize_eq_and_odd n hn).1]; have hF : IsPolyomino (P ∪ H) := by
    have := fill_isPolyomino hP (Hs := {H}) (fun K hK => by
      rw [mem_singleton] at hK; rwa [hK])
    simpa using this
  have hdec := boundary_decomposition_single hH
  have hpP := polyomino_perimeter_le hP
  have hpH := polyomino_perimeter_ge hH.2.1
  have hpF := polyomino_perimeter_ge hF
  rcases span_fill_ge hH.2.2 subset_union_left subset_union_right hH.2.1.1
    with ⟨hxF, hyF⟩
  have hs : sNat n ≤ xSpan H + ySpan H :=
    ceil_two_sqrt_le_add (hcard ▸ card_le_xSpan_mul_ySpan H)
  change P.card = 2 * sNat n + 3 ↔
    IsTreePolyomino P ∧ (∀ H', IsHole P H' → H' = H) ∧ IsOrthogonallyConvex H ∧
      IsOrthogonallyConvex (P ∪ H) ∧ xSpan H + ySpan H = sNat n ∧
      xSpan (P ∪ H) = xSpan H + 2 ∧ ySpan (P ∪ H) = ySpan H + 2
  constructor
  · intro hPeq
    have htree : IsTreePolyomino P := (polyomino_perimeter_eq_iff_tree hP).mp (by omega)
    have hocH : IsOrthogonallyConvex H := (polyomino_perimeter_eq_iff hH.2.1).mp (by omega)
    have hocF : IsOrthogonallyConvex (P ∪ H) := (polyomino_perimeter_eq_iff hF).mp (by omega)
    have huniq : ∀ H', IsHole P H' → H' = H := by
      classical
      intro H' hH'
      by_contra hne
      have hne' : H ≠ H' := Ne.symm hne
      let Hs : Finset (Finset (ℤ × ℤ)) := {H, H'}
      have hHs : ∀ K ∈ Hs, IsHole P K := by
        intro K hK
        simp only [Hs, mem_insert, mem_singleton] at hK; rcases hK with rfl | rfl <;> assumption
      have hdec2 := boundary_decomposition_multi hHs
      rw [sum_pair hne'] at hdec2; have hF2 := fill_isPolyomino hP hHs
      have hpF2 := polyomino_perimeter_ge hF2
      have hHsub : H ⊆ P ∪ Hs.biUnion id := fun u hu =>
        mem_union_right P (mem_biUnion.mpr ⟨H, mem_insert_self H {H'}, hu⟩)
      rcases span_fill_ge hH.2.2 subset_union_left hHsub hH.2.1.1 with ⟨hx2, hy2⟩
      have hpH' := polyomino_perimeter_ge hH'.2.1
      have hposH' : 1 ≤ xSpan H' := by
        have := xSpan_eq hH'.2.1.1
        rcases hH'.2.1.1 with ⟨q, hq⟩
        have := mem_xMin_le ⟨q, hq⟩ hq
        have := mem_le_xMax ⟨q, hq⟩ hq
        omega
      omega
    exact ⟨htree, huniq, hocH, hocF, by omega, by omega, by omega⟩
  · rintro ⟨htree, huniq, hocH, hocF, hsp, hxf, hyf⟩
    have hpP_eq : edgePerimeter P = 2 * P.card + 2 :=
      (polyomino_perimeter_eq_iff_tree hP).mpr htree
    have hpH_eq : edgePerimeter H = 2 * (xSpan H + ySpan H) :=
      (polyomino_perimeter_eq_iff hH.2.1).mpr hocH
    have hpF_eq : edgePerimeter (P ∪ H) = 2 * (xSpan (P ∪ H) + ySpan (P ∪ H)) :=
      (polyomino_perimeter_eq_iff hF).mpr hocF
    have _ := huniq
    have hsub : directedBoundary P ⊆
        directedBoundary (P ∪ H) ∪ (directedBoundary H).image Prod.swap := by
      intro ⟨u, v⟩ he
      rw [mem_directedBoundary] at he; rcases he with ⟨huP, hvP, huv⟩
      by_cases hvH : v ∈ H
      · apply mem_union_right
        refine mem_image.mpr ⟨(v, u), ?_, rfl⟩
        rw [mem_directedBoundary]; exact ⟨hvH, disjoint_left.mp hH.1 huP, adj4_symm huv⟩
      · apply mem_union_left
        rw [mem_directedBoundary]
        exact ⟨mem_union_left H huP, fun h => (mem_union.mp h).elim hvP hvH, huv⟩
    have hle := (card_le_card hsub).trans (card_union_le _ _)
    rw [card_image_of_injective _ Prod.swap_injective] at hle
    change edgePerimeter P ≤ edgePerimeter (P ∪ H) + edgePerimeter H at hle
    omega

/-! #### Exact corona-bridge structure of orthogonally convex polyominoes -/
private lemma mem_corona4 {H : Finset (ℤ × ℤ)} {v : ℤ × ℤ} :
    v ∈ corona4 H ↔ v ∉ H ∧ ∃ u ∈ H, Adj4 u v := by
  simp only [corona4, mem_sdiff, mem_biUnion, mem_neighbors4, and_comm]
private lemma mem_corona8 {H : Finset (ℤ × ℤ)} {v : ℤ × ℤ} :
    v ∈ corona8 H ↔ v ∉ H ∧ ∃ u ∈ H, Adj8 u v := by
  simp only [corona8, mem_sdiff, mem_biUnion, mem_neighbors8, and_comm]
private lemma corona4_subset_corona8 (H : Finset (ℤ × ℤ)) : corona4 H ⊆ corona8 H := by
  intro v hv
  rw [mem_corona4] at hv; rw [mem_corona8]; rcases hv with ⟨hvH, u, huH, huv⟩
  exact ⟨hvH, u, huH, adj4_imp_adj8 huv⟩
private lemma corona4_subset_of_hole {P H : Finset (ℤ × ℤ)} (hH : IsHole P H) :
    corona4 H ⊆ P := by
  intro v hv
  rcases mem_corona4.mp hv with ⟨hvH, u, huH, huv⟩
  exact hole_adj_mem_polyomino hH huH hvH huv
private lemma orthConvex_corona4_deg {H : Finset (ℤ × ℤ)} (hH : IsOrthogonallyConvex H)
    {v : ℤ × ℤ} (hv : v ∈ corona4 H) :
    deg4In H v = 1 ∨ deg4In H v = 2 := by
  rcases v with ⟨x, y⟩
  rcases mem_corona4.mp hv with ⟨hvH, u, huH, huv⟩
  have hno_h : ¬ ((x - 1, y) ∈ H ∧ (x + 1, y) ∈ H) := fun ⟨h1, h2⟩ =>
    hvH (hH.2 y (x - 1) (x + 1) x h1 h2 (by omega) (by omega))
  have hno_v : ¬ ((x, y - 1) ∈ H ∧ (x, y + 1) ∈ H) := fun ⟨h1, h2⟩ =>
    hvH (hH.1 x (y - 1) (y + 1) y h1 h2 (by omega) (by omega))
  have hpos : 1 ≤ deg4In H (x, y) :=
    card_pos.mpr ⟨u, mem_filter.mpr ⟨mem_neighbors4.mpr (adj4_symm huv), huH⟩⟩
  have hle2 : deg4In H (x, y) ≤ 2 := by
    have hsplit : (neighbors4 (x, y)).filter (· ∈ H) =
        ({(x + 1, y), (x - 1, y)} : Finset (ℤ × ℤ)).filter (· ∈ H) ∪
          ({(x, y + 1), (x, y - 1)} : Finset (ℤ × ℤ)).filter (· ∈ H) := by
      ext q
      simp only [neighbors4, mem_filter, mem_union, mem_insert, mem_singleton, ← or_and_right,
        or_assoc]
    have hc1 : (({(x + 1, y), (x - 1, y)} : Finset (ℤ × ℤ)).filter (· ∈ H)).card ≤ 1 := by
      rw [card_le_one]
      intro a ha b hb
      simp only [mem_filter, mem_insert, mem_singleton] at ha hb
      rcases ha with ⟨rfl | rfl, haH⟩ <;> rcases hb with ⟨rfl | rfl, hbH⟩
      · rfl
      · exact absurd ⟨hbH, haH⟩ hno_h
      · exact absurd ⟨haH, hbH⟩ hno_h
      · rfl
    have hc2 : (({(x, y + 1), (x, y - 1)} : Finset (ℤ × ℤ)).filter (· ∈ H)).card ≤ 1 := by
      rw [card_le_one]
      intro a ha b hb
      simp only [mem_filter, mem_insert, mem_singleton] at ha hb
      rcases ha with ⟨rfl | rfl, haH⟩ <;> rcases hb with ⟨rfl | rfl, hbH⟩
      · rfl
      · exact absurd ⟨hbH, haH⟩ hno_v
      · exact absurd ⟨haH, hbH⟩ hno_v
      · rfl
    unfold deg4In; rw [hsplit]; exact (card_union_le _ _).trans (by omega)
  omega
private lemma perimeter_eq_sum_corona4_deg (H : Finset (ℤ × ℤ)) :
    edgePerimeter H = ∑ v ∈ corona4 H, deg4In H v := by
  unfold edgePerimeter deg4In; have hbij : (directedBoundary H).card =
      ((corona4 H).biUnion fun v =>
        ((neighbors4 v).filter (· ∈ H)).image fun u => (u, v)).card := by
    congr 1
    ext ⟨u, v⟩
    simp only [mem_directedBoundary, mem_biUnion, mem_image, mem_filter,
      mem_corona4, mem_neighbors4, Prod.mk.injEq]
    constructor
    · rintro ⟨hu, hv, huv⟩
      exact ⟨v, ⟨hv, u, hu, huv⟩, u, ⟨adj4_symm huv, hu⟩, rfl, rfl⟩
    · rintro ⟨_, ⟨hv, _⟩, _, ⟨hvu, hu⟩, rfl, rfl⟩
      exact ⟨hu, hv, adj4_symm hvu⟩
  rw [hbij, card_biUnion]
  · refine sum_congr rfl fun v _ => ?_
    exact card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).1
  · intro v₁ _ v₂ _ hne
    refine disjoint_left.mpr fun e he₁ he₂ => ?_
    simp only [mem_image] at he₁ he₂; rcases he₁ with ⟨_, _, rfl⟩
    rcases he₂ with ⟨_, _, h⟩
    exact hne (Prod.mk.inj h).2.symm
private lemma orthConvex_corona4_card {H : Finset (ℤ × ℤ)}
    (hpoly : IsPolyomino H) (hoc : IsOrthogonallyConvex H) :
    (corona4 H).card + concaveCount H = 2 * (xSpan H + ySpan H) := by
  have hper := (polyomino_perimeter_eq_iff hpoly).mpr hoc
  rw [perimeter_eq_sum_corona4_deg] at hper
  let C2 := (corona4 H).filter fun v => deg4In H v = 2
  let C1 := (corona4 H).filter fun v => ¬ deg4In H v = 2
  have hsum : ∑ v ∈ corona4 H, deg4In H v = (corona4 H).card + C2.card := by
    have hcongr : ∑ v ∈ corona4 H, deg4In H v =
        ∑ v ∈ corona4 H, (1 + if deg4In H v = 2 then 1 else 0) := by
      refine sum_congr rfl fun v hv => ?_
      rcases orthConvex_corona4_deg hoc hv with h1 | h1 <;> simp [h1]
    rw [hcongr, sum_add_distrib]; simp [C2]
  change (corona4 H).card + C2.card = 2 * (xSpan H + ySpan H)
  omega
private lemma polyomino_adj_col_bridge {H : Finset (ℤ × ℤ)} (hpoly : IsPolyomino H)
    {x : ℤ} {p q : ℤ × ℤ} (hp : p ∈ H) (hq : q ∈ H) (hpx : p.1 ≤ x) (hqx : x + 1 ≤ q.1) :
    ∃ y : ℤ, (x, y) ∈ H ∧ (x + 1, y) ∈ H := by
  have go : ∀ a d : ℤ × ℤ, Walk4 H a d →
      a.1 ≤ x → x + 1 ≤ d.1 → ∃ y : ℤ, (x, y) ∈ H ∧ (x + 1, y) ∈ H := by
    intro a d hw hax
    induction hw with
    | refl => intro; omega
    | @tail b c _ hbc ih =>
      intro hcx
      by_cases hbx : x + 1 ≤ b.1
      · exact ih hbx
      · have h := hbc.2.2; unfold Adj4 at h
        have hbx' : b.1 = x := by omega
        have hcx' : c.1 = x + 1 := by omega
        have hcy' : c.2 = b.2 := by omega
        exact ⟨b.2, by rw [← hbx']; exact hbc.1, by rw [← hcx', ← hcy']; exact hbc.2.1⟩
  exact go p q (hpoly.2 p hp q hq) hpx hqx
private lemma oc_adj_cols {H : Finset (ℤ × ℤ)} (hpoly : IsPolyomino H)
    (hoc : IsOrthogonallyConvex H) {x y₁ y₂ y₀ : ℤ}
    (h1 : (x, y₁) ∈ H) (h2 : (x + 1, y₂) ∈ H) (hlo : y₁ ≤ y₀) (hhi : y₀ < y₂) :
    (x, y₀ + 1) ∈ H ∨ (x + 1, y₀) ∈ H := by
  obtain ⟨b, hb1, hb2⟩ := polyomino_adj_col_bridge hpoly h1 h2 (le_refl x) (le_refl (x + 1))
  by_cases hb : y₀ + 1 ≤ b
  · exact Or.inl (hoc.1 x y₁ b (y₀ + 1) h1 hb1 (by omega) hb)
  · exact Or.inr (hoc.1 (x + 1) b y₂ y₀ hb2 h2 (by omega) (by omega))
private lemma oc_gap2_cols {H : Finset (ℤ × ℤ)} (hpoly : IsPolyomino H)
    (hoc : IsOrthogonallyConvex H) {x y₁ y₂ : ℤ}
    (h1 : (x - 1, y₁) ∈ H) (h2 : (x + 1, y₂) ∈ H) :
    ∃ b : ℤ, min y₁ y₂ ≤ b ∧ b ≤ max y₁ y₂ ∧ (x, b) ∈ H := by
  obtain ⟨b, hbL, hb⟩ := polyomino_adj_col_bridge hpoly h1 h2 (x := x - 1) (le_refl _) (by omega)
  rw [sub_add_cancel] at hb
  obtain ⟨c, hc, hcR⟩ := polyomino_adj_col_bridge hpoly h1 h2 (by omega) (le_refl (x + 1))
  by_cases hbm : min y₁ y₂ ≤ b ∧ b ≤ max y₁ y₂
  · exact ⟨b, hbm.1, hbm.2, hb⟩
  · by_cases hcm : min y₁ y₂ ≤ c ∧ c ≤ max y₁ y₂
    · exact ⟨c, hcm.1, hcm.2, hc⟩
    · by_cases hblo : b < min y₁ y₂
      · by_cases hclo : c < min y₁ y₂
        · rcases le_total y₁ y₂ with hle | hle
          · have hR : (x + 1, y₁) ∈ H := hoc.1 (x + 1) c y₂ y₁ hcR h2 (by omega) hle
            exact ⟨y₁, by omega, by omega, hoc.2 y₁ (x - 1) (x + 1) x h1 hR (by omega) (by omega)⟩
          · have hL : (x - 1, y₂) ∈ H := hoc.1 (x - 1) b y₁ y₂ hbL h1 (by omega) hle
            exact ⟨y₂, by omega, by omega, hoc.2 y₂ (x - 1) (x + 1) x hL h2 (by omega) (by omega)⟩
        · exact ⟨min y₁ y₂, le_refl _, min_le_max,
            hoc.1 x b c (min y₁ y₂) hb hc (by omega) (by omega)⟩
      · by_cases hchi : max y₁ y₂ < c
        · rcases le_total y₁ y₂ with hle | hle
          · have hL : (x - 1, y₂) ∈ H := hoc.1 (x - 1) y₁ b y₂ h1 hbL hle (by omega)
            exact ⟨y₂, by omega, by omega, hoc.2 y₂ (x - 1) (x + 1) x hL h2 (by omega) (by omega)⟩
          · have hR : (x + 1, y₁) ∈ H := hoc.1 (x + 1) y₂ c y₁ h2 hcR hle (by omega)
            exact ⟨y₁, by omega, by omega, hoc.2 y₁ (x - 1) (x + 1) x h1 hR (by omega) (by omega)⟩
        · exact ⟨min y₁ y₂, le_refl _, min_le_max,
            hoc.1 x c b (min y₁ y₂) hc hb (by omega) (by omega)⟩

private def LatticeIsoProps (f : ℤ × ℤ → ℤ × ℤ) (H : Finset (ℤ × ℤ)) : Prop :=
  (∀ p, f p ∈ H.image f ↔ p ∈ H) ∧
    (IsPolyomino H → IsPolyomino (H.image f)) ∧
    (IsOrthogonallyConvex H → IsOrthogonallyConvex (H.image f)) ∧
    (∀ p, f p ∈ corona4 (H.image f) ↔ p ∈ corona4 H) ∧
    (∀ p, f p ∈ corona8 (H.image f) ↔ p ∈ corona8 H) ∧
    (∀ p, deg4In (H.image f) (f p) = deg4In H p)

private lemma isLatticeIso_props {f : ℤ × ℤ → ℤ × ℤ} (hinv : Function.Involutive f)
    (ha4 : ∀ u v, Adj4 (f u) (f v) ↔ Adj4 u v) (ha8 : ∀ u v, Adj8 (f u) (f v) ↔ Adj8 u v)
    (hocf : ∀ {H : Finset (ℤ × ℤ)}, IsOrthogonallyConvex H → IsOrthogonallyConvex (H.image f))
    (H : Finset (ℤ × ℤ)) :
    (∀ p, f p ∈ H.image f ↔ p ∈ H) ∧
      (IsPolyomino H → IsPolyomino (H.image f)) ∧
      (IsOrthogonallyConvex H → IsOrthogonallyConvex (H.image f)) ∧
      (∀ p, f p ∈ corona4 (H.image f) ↔ p ∈ corona4 H) ∧
      (∀ p, f p ∈ corona8 (H.image f) ↔ p ∈ corona8 H) ∧
      (∀ p, deg4In (H.image f) (f p) = deg4In H p) := by
  have hinj : Function.Injective f := hinv.injective
  have hmem : ∀ p, f p ∈ H.image f ↔ p ∈ H := fun p =>
    ⟨fun h => by rcases mem_image.mp h with ⟨q, hq, hqp⟩; exact hinj hqp ▸ hq,
      fun h => mem_image_of_mem f h⟩
  have hmem' : ∀ q, q ∈ H.image f ↔ f q ∈ H := fun q => by
    have := hmem (f q); rwa [hinv q] at this
  have hpolyf : IsPolyomino H → IsPolyomino (H.image f) := fun ⟨hne, hconn⟩ => by
    refine ⟨hne.image f, fun u hu v hv => ?_⟩
    have hw := hconn (f u) ((hmem' u).mp hu) (f v) ((hmem' v).mp hv)
    have lift : ∀ a b, Relation.ReflTransGen (fun x y => x ∈ H ∧ y ∈ H ∧ Adj4 x y) a b →
        Relation.ReflTransGen (fun x y => x ∈ H.image f ∧ y ∈ H.image f ∧ Adj4 x y) (f a) (f b) :=
          by
      intro a b h
      induction h with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hs ih =>
        exact ih.tail ⟨(hmem _).mpr hs.1, (hmem _).mpr hs.2.1, (ha4 _ _).mpr hs.2.2⟩
    simpa [hinv u, hinv v] using lift _ _ hw
  have hc4 : ∀ p, f p ∈ corona4 (H.image f) ↔ p ∈ corona4 H := fun p => by
    simp only [mem_corona4, hmem]
    refine ⟨fun ⟨hn, u, hu, ha⟩ => ⟨hn, f u, (hmem' u).mp hu,
      by simpa [hinv p] using (ha4 u (f p)).mpr ha⟩,
      fun ⟨hn, u, hu, ha⟩ => ⟨hn, f u, (hmem u).mpr hu, (ha4 u p).mpr ha⟩⟩
  have hc8 : ∀ p, f p ∈ corona8 (H.image f) ↔ p ∈ corona8 H := fun p => by
    simp only [mem_corona8, hmem]
    refine ⟨fun ⟨hn, u, hu, ha⟩ => ⟨hn, f u, (hmem' u).mp hu,
      by simpa [hinv p] using (ha8 u (f p)).mpr ha⟩,
      fun ⟨hn, u, hu, ha⟩ => ⟨hn, f u, (hmem u).mpr hu, (ha8 u p).mpr ha⟩⟩
  have hdeg : ∀ p, deg4In (H.image f) (f p) = deg4In H p := fun p => by
    unfold deg4In; have heq : (neighbors4 (f p)).filter (· ∈ H.image f) =
        ((neighbors4 p).filter (· ∈ H)).image f := by
      ext q
      simp only [mem_filter, mem_neighbors4, hmem', mem_image]
      refine ⟨fun ⟨ha, hq⟩ => ⟨f q, ⟨by simpa [hinv p] using (ha4 (f p) q).mpr ha, hq⟩, hinv q⟩,
        fun ⟨r, ⟨ha, hr⟩, hrq⟩ => ⟨hrq ▸ (ha4 p r).mpr ha, by rw [← hrq, hinv r]; exact hr⟩⟩
    rw [heq, card_image_of_injective _ hinj]
  exact ⟨hmem, hpolyf, hocf, hc4, hc8, hdeg⟩

private def flipX (p : ℤ × ℤ) : ℤ × ℤ := (-p.1, p.2)
private def flipY (p : ℤ × ℤ) : ℤ × ℤ := (p.1, -p.2)

private lemma flipX_props (H : Finset (ℤ × ℤ)) : LatticeIsoProps flipX H :=
  isLatticeIso_props (f := flipX) (fun ⟨x, y⟩ => by simp [flipX])
    (fun ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ => by simp only [Adj4, flipX]; omega)
    (fun ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ => by
      simp only [Adj8, flipX, ne_eq, Prod.mk.injEq]; omega)
    (fun {S} hoc => by
      have hm : ∀ a b, (a, b) ∈ S.image flipX ↔ (-a, b) ∈ S := fun a b => by
        simp only [mem_image, flipX, Prod.exists, Prod.mk.injEq]
        exact ⟨fun ⟨x, y, h, hx, hy⟩ => by rwa [← hx, neg_neg, ← hy],
          fun h => ⟨-a, b, h, by ring1, rfl⟩⟩
      exact ⟨fun x y₁ y₂ y h1 h2 ha hb =>
          (hm x y).mpr (hoc.1 (-x) y₁ y₂ y ((hm _ _).mp h1) ((hm _ _).mp h2) ha hb),
        fun y x₁ x₂ x h1 h2 ha hb =>
          (hm x y).mpr (hoc.2 y (-x₂) (-x₁) (-x) ((hm _ _).mp h2) ((hm _ _).mp h1)
            (by omega) (by omega))⟩) H

private lemma flipY_props (H : Finset (ℤ × ℤ)) : LatticeIsoProps flipY H :=
  isLatticeIso_props (f := flipY) (fun ⟨x, y⟩ => by simp [flipY])
    (fun ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ => by simp only [Adj4, flipY]; omega)
    (fun ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ => by
      simp only [Adj8, flipY, ne_eq, Prod.mk.injEq]; omega)
    (fun {S} hoc => by
      have hm : ∀ a b, (a, b) ∈ S.image flipY ↔ (a, -b) ∈ S := fun a b => by
        simp only [mem_image, flipY, Prod.exists, Prod.mk.injEq]
        exact ⟨fun ⟨x, y, h, hx, hy⟩ => by rwa [← hx, ← hy, neg_neg],
          fun h => ⟨a, -b, h, rfl, by ring1⟩⟩
      exact ⟨fun x y₁ y₂ y h1 h2 ha hb =>
          (hm x y).mpr (hoc.1 x (-y₂) (-y₁) (-y) ((hm _ _).mp h2) ((hm _ _).mp h1)
            (by omega) (by omega)),
        fun y x₁ x₂ x h1 h2 ha hb =>
          (hm x y).mpr (hoc.2 (-y) x₁ x₂ x ((hm _ _).mp h1) ((hm _ _).mp h2) ha hb)⟩) H

private lemma swap_props (H : Finset (ℤ × ℤ)) : LatticeIsoProps Prod.swap H :=
  isLatticeIso_props (f := Prod.swap) (fun ⟨_, _⟩ => rfl)
    (fun ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ => by simp only [Adj4, Prod.swap]; omega)
    (fun ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ => by
      simp only [Adj8, Prod.swap, ne_eq, Prod.mk.injEq]; omega)
    (fun {S} hoc => by
      have hm : ∀ a b, (a, b) ∈ S.image Prod.swap ↔ (b, a) ∈ S := fun a b => by
        simp only [mem_image, Prod.swap, Prod.exists, Prod.mk.injEq]
        exact ⟨fun ⟨x, y, h, hx, hy⟩ => by rwa [← hx, ← hy], fun h => ⟨b, a, h, rfl, rfl⟩⟩
      exact ⟨fun x y₁ y₂ y h1 h2 ha hb =>
          (hm x y).mpr (hoc.2 x y₁ y₂ y ((hm _ _).mp h1) ((hm _ _).mp h2) ha hb),
        fun y x₁ x₂ x h1 h2 ha hb =>
          (hm x y).mpr (hoc.1 y x₁ x₂ x ((hm _ _).mp h1) ((hm _ _).mp h2) ha hb)⟩) H

private lemma adj4_mk {p q : ℤ × ℤ} (h : (p.1 - q.1).natAbs + (p.2 - q.2).natAbs = 1) :
    Adj4 p q := h

private lemma adj8_mk {p q : ℤ × ℤ} (hne : p ≠ q)
    (hx : (p.1 - q.1).natAbs ≤ 1) (hy : (p.2 - q.2).natAbs ≤ 1) : Adj8 p q := by
  rcases p with ⟨a, b⟩; rcases q with ⟨c, d⟩
  simp only [Adj8, ne_eq, Prod.mk.injEq] at hne hx hy ⊢; omega

private lemma two_neighbors_deg_ge_two {S : Finset (ℤ × ℤ)} {v a b : ℤ × ℤ}
    (hne : a ≠ b) (ha : Adj4 v a) (haS : a ∈ S) (hb : Adj4 v b) (hbS : b ∈ S) :
    2 ≤ deg4In S v := by
  have hsub : ({a, b} : Finset (ℤ × ℤ)) ⊆ (neighbors4 v).filter (· ∈ S) := by
    intro q hq
    simp only [mem_insert, mem_singleton] at hq; rcases hq with rfl | rfl
    · exact mem_filter.mpr ⟨mem_neighbors4.mpr ha, haS⟩
    · exact mem_filter.mpr ⟨mem_neighbors4.mpr hb, hbS⟩
  have hle := card_le_card hsub
  rwa [card_pair hne] at hle

private lemma deg4In_eq_two_of_iff {S : Finset (ℤ × ℤ)} {x y : ℤ} {a b c d : ℤ × ℤ}
    (hset : ({a, b, c, d} : Finset (ℤ × ℤ)) = neighbors4 (x, y))
    (hab : a ≠ b) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∉ S) (hd : d ∉ S) :
    deg4In S (x, y) = 2 := by
  unfold deg4In; have heq : (neighbors4 (x, y)).filter (· ∈ S) = {a, b} := by
    rw [← hset]; ext q
    simp only [mem_filter, mem_insert, mem_singleton]; constructor
    · rintro ⟨rfl | rfl | rfl | rfl, hq⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd hq hc
      · exact absurd hq hd
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, ha⟩
      · exact ⟨Or.inr (Or.inl rfl), hb⟩
  rw [heq, card_pair hab]

private lemma orthConvex_concaveCount_zero_iff {H : Finset (ℤ × ℤ)}
    (hpoly : IsPolyomino H) (hoc : IsOrthogonallyConvex H) :
    concaveCount H = 0 ↔ H.card = xSpan H * ySpan H := by
  have hne := hpoly.1
  let B := Icc (xMin H hne) (xMax H hne) ×ˢ Icc (yMin H hne) (yMax H hne)
  have hsub : H ⊆ B := fun p hp => mem_product.mpr
    ⟨mem_Icc.mpr ⟨mem_xMin_le hne hp, mem_le_xMax hne hp⟩,
      mem_Icc.mpr ⟨mem_yMin_le hne hp, mem_le_yMax hne hp⟩⟩
  have hBcard : B.card = xSpan H * ySpan H := by
    simp only [B, card_product, Int.card_Icc]; have hx := xSpan_eq hne; have hy := ySpan_eq hne
    have h1 : (xMax H hne + 1 - xMin H hne).toNat = xSpan H := by omega
    have h2 : (yMax H hne + 1 - yMin H hne).toNat = ySpan H := by omega
    rw [h1, h2]
  constructor
  · intro hc0
    have no_deg2 : ∀ v ∈ corona4 H, deg4In H v ≠ 2 := fun v hv h2 => by
      have hpos : 0 < concaveCount H := card_pos.mpr ⟨v, mem_filter.mpr ⟨hv, h2⟩⟩
      omega
    have step_r : ∀ {G : Finset (ℤ × ℤ)}, IsPolyomino G → IsOrthogonallyConvex G →
        (∀ v ∈ corona4 G, deg4In G v ≠ 2) →
        ∀ x y₁ y₂ : ℤ, (x, y₁) ∈ G → (x + 1, y₂) ∈ G → (x + 1, y₁) ∈ G := by
      intro G hG hoG hno x y₁ y₂ h1 h2
      by_contra hmiss
      rcases lt_trichotomy y₁ y₂ with hlt | rfl | hgt
      · obtain ⟨d, hd⟩ : ∃ d : ℕ, y₂ = y₁ + 1 + d := ⟨(y₂ - y₁ - 1).toNat, by omega⟩
        have find_step : ∀ k : ℕ, (x + 1, y₁ + 1 + (k : ℤ)) ∈ G →
            ∃ z : ℤ, y₁ ≤ z ∧ (x + 1, z) ∉ G ∧ (x + 1, z + 1) ∈ G := by
          intro k
          induction k with
          | zero => intro hk; exact ⟨y₁, le_refl _, hmiss, by simpa using hk⟩
          | succ k ih =>
            intro hk
            by_cases hm : (x + 1, y₁ + 1 + (k : ℤ)) ∈ G
            · exact ih hm
            · exact ⟨y₁ + 1 + k, by omega, hm, by convert hk using 2; push_cast; ring1⟩
        obtain ⟨z, hzy, hzN, hzG⟩ := find_step d (by rwa [← hd])
        have hxz : (x, z) ∈ G := by
          rcases eq_or_lt_of_le hzy with rfl | hlt'
          · exact h1
          · rcases oc_adj_cols hG hoG h1 hzG (by omega : y₁ ≤ z - 1) (by omega) with ha | hb
            · convert ha using 2; ring1
            · exact absurd (hoG.1 (x + 1) (z - 1) (z + 1) z hb hzG (by omega) (by omega)) hzN
        have hv : (x + 1, z) ∈ corona4 G :=
          mem_corona4.mpr ⟨hzN, (x, z), hxz, adj4_mk (by simp)⟩
        have hge := two_neighbors_deg_ge_two (v := (x + 1, z)) (a := (x, z)) (b := (x + 1, z + 1))
          (fun h => by have := Prod.mk.inj h; omega) (adj4_mk (by simp)) hxz
          (adj4_mk (by simp)) hzG
        have hle := orthConvex_corona4_deg hoG hv
        exact hno _ hv (by omega)
      · exact hmiss h2
      · rcases flipY_props G with ⟨hm, hpF, hoF, hc4F, _, hdF⟩
        have hnoF : ∀ v ∈ corona4 (G.image flipY), deg4In (G.image flipY) v ≠ 2 := fun v hv => by
          have hv' : flipY v ∈ corona4 G := (hc4F (flipY v)).mp (by
            have : flipY (flipY v) = v := by rcases v with ⟨a, b⟩; simp [flipY]
            rwa [this])
          have hd' : deg4In (G.image flipY) v = deg4In G (flipY v) := by
            have := hdF (flipY v)
            have hvv : flipY (flipY v) = v := by rcases v with ⟨a, b⟩; simp [flipY]
            rwa [hvv] at this
          rw [hd']; exact hno _ hv'
        obtain ⟨d, hd⟩ : ∃ d : ℕ, -y₂ = -y₁ + 1 + d := ⟨(-y₂ - -y₁ - 1).toNat, by omega⟩
        have h1' : (x, -y₁) ∈ G.image flipY := (hm (x, y₁)).mpr h1
        have h2' : (x + 1, -y₂) ∈ G.image flipY := (hm (x + 1, y₂)).mpr h2
        have hmiss' : (x + 1, -y₁) ∉ G.image flipY := fun h => hmiss ((hm (x + 1, y₁)).mp h)
        have find_step : ∀ k : ℕ, (x + 1, -y₁ + 1 + (k : ℤ)) ∈ G.image flipY →
            ∃ z : ℤ, -y₁ ≤ z ∧ (x + 1, z) ∉ G.image flipY ∧ (x + 1, z + 1) ∈ G.image flipY := by
          intro k
          induction k with
          | zero => intro hk; exact ⟨-y₁, le_refl _, hmiss', by simpa using hk⟩
          | succ k ih =>
            intro hk
            by_cases hm' : (x + 1, -y₁ + 1 + (k : ℤ)) ∈ G.image flipY
            · exact ih hm'
            · exact ⟨-y₁ + 1 + k, by omega, hm', by convert hk using 2; push_cast; ring1⟩
        obtain ⟨z, hzy, hzN, hzG⟩ := find_step d (by rwa [← hd])
        have hxz : (x, z) ∈ G.image flipY := by
          rcases eq_or_lt_of_le hzy with rfl | hlt'
          · exact h1'
          · rcases oc_adj_cols (hpF hG) (hoF hoG) h1' hzG (by omega : -y₁ ≤ z - 1) (by omega)
              with ha | hb
            · convert ha using 2; ring1
            · exact absurd ((hoF hoG).1 (x + 1) (z - 1) (z + 1) z hb hzG (by omega) (by omega)) hzN
        have hv : (x + 1, z) ∈ corona4 (G.image flipY) :=
          mem_corona4.mpr ⟨hzN, (x, z), hxz, adj4_mk (by simp)⟩
        have hge := two_neighbors_deg_ge_two (v := (x + 1, z)) (a := (x, z)) (b := (x + 1, z + 1))
          (fun h => by have := Prod.mk.inj h; omega) (adj4_mk (by simp)) hxz
          (adj4_mk (by simp)) hzG
        have hle := orthConvex_corona4_deg (hoF hoG) hv
        exact hnoF _ hv (by omega)
    have step_l : ∀ x y₁ y₂ : ℤ, (x, y₁) ∈ H → (x - 1, y₂) ∈ H → (x - 1, y₁) ∈ H := by
      intro x y₁ y₂ h1 h2
      rcases flipX_props H with ⟨hm, hpF, hoF, hc4F, _, hdF⟩
      have hnoF : ∀ v ∈ corona4 (H.image flipX), deg4In (H.image flipX) v ≠ 2 := fun v hv => by
        have hvv : flipX (flipX v) = v := by rcases v with ⟨a, b⟩; simp [flipX]
        rw [← hvv, hdF]; exact no_deg2 _ ((hc4F _).mp (by rwa [hvv]))
      have hres := step_r (hpF hpoly) (hoF hoc) hnoF (-x) y₁ y₂ ((hm (x, y₁)).mpr h1)
        (show (-x + 1, y₂) ∈ H.image flipX by
          have h := (hm (x - 1, y₂)).mpr h2
          exact (show flipX (x - 1, y₂) = (-x + 1, y₂) from
            Prod.ext (by simp [flipX]; ring1) rfl) ▸ h)
      exact (hm (x - 1, y₁)).mp (by simp only [flipX]; convert hres using 2; ring1)
    have hEq : H = B := by
      refine Finset.Subset.antisymm hsub fun ⟨x, y⟩ hp => ?_
      rcases mem_product.mp hp with ⟨hx, hy⟩
      rcases mem_Icc.mp hx with ⟨hx1, hx2⟩
      rcases mem_Icc.mp hy with ⟨hy1, hy2⟩
      obtain ⟨x₀, hx₀⟩ := polyomino_row_nonempty hpoly hy1 hy2
      have hx₀1 := mem_xMin_le hne hx₀; have hx₀2 := mem_le_xMax hne hx₀
      rcases le_total x₀ x with hle | hle
      · have go : ∀ d : ℕ, x₀ + (d : ℤ) ≤ xMax H hne → (x₀ + (d : ℤ), y) ∈ H := by
          intro d; induction d with
          | zero => intro _; simpa using hx₀
          | succ d ih =>
            intro hhi
            obtain ⟨y', hy'⟩ := polyomino_col_nonempty hpoly
              (show xMin H hne ≤ x₀ + (d : ℤ) + 1 by omega) (by omega)
            convert step_r hpoly hoc no_deg2 (x₀ + d) y y' (ih (by omega)) hy' using 2
            push_cast; ring1
        have hEqx : x₀ + ↑(x - x₀).toNat = x := by omega
        have hg := go (x - x₀).toNat (by omega); rwa [hEqx] at hg
      · have go : ∀ d : ℕ, xMin H hne ≤ x₀ - (d : ℤ) → (x₀ - (d : ℤ), y) ∈ H := by
          intro d; induction d with
          | zero => intro _; simpa using hx₀
          | succ d ih =>
            intro hlo
            obtain ⟨y', hy'⟩ := polyomino_col_nonempty hpoly
              (by omega) (show x₀ - (d : ℤ) - 1 ≤ xMax H hne by omega)
            convert step_l (x₀ - d) y y' (ih (by omega)) hy' using 2
            push_cast; ring1
        have hEqx : x₀ - ↑(x₀ - x).toNat = x := by omega
        have hg := go (x₀ - x).toNat (by omega); rwa [hEqx] at hg
    rw [← hBcard, ← hEq]
  · intro hcard
    have hEq : H = B := eq_of_subset_of_card_le hsub (by rw [hBcard, hcard])
    unfold concaveCount; rw [card_eq_zero, filter_eq_empty_iff]
    intro ⟨x, y⟩ hv hdeg2
    have hnot : (x, y) ∉ B := hEq ▸ (mem_corona4.mp hv).1
    have hle1 : ((neighbors4 (x, y)).filter (· ∈ H)).card ≤ 1 := by
      rw [card_le_one]
      intro a ha b hb
      rcases mem_filter.mp ha with ⟨haN, haH⟩
      rcases mem_filter.mp hb with ⟨hbN, hbH⟩
      rw [hEq] at haH hbH; simp only [neighbors4, mem_insert, mem_singleton] at haN hbN
      rcases haN with rfl | rfl | rfl | rfl <;> rcases hbN with rfl | rfl | rfl | rfl <;>
        first | rfl | (exfalso; exact hnot (by
          simp only [B, mem_product, mem_Icc] at haH hbH ⊢; omega))
    change ((neighbors4 (x, y)).filter (· ∈ H)).card = 2 at hdeg2
    omega

private lemma mem_diag_corona_iff {G : Finset (ℤ × ℤ)} {x y : ℤ} :
    (x, y) ∈ corona8 G \ corona4 G ↔
      (x, y) ∉ G ∧ (x + 1, y) ∉ G ∧ (x - 1, y) ∉ G ∧ (x, y + 1) ∉ G ∧ (x, y - 1) ∉ G ∧
        ((x + 1, y + 1) ∈ G ∨ (x + 1, y - 1) ∈ G ∨ (x - 1, y + 1) ∈ G ∨ (x - 1, y - 1) ∈ G) := by
  simp only [mem_sdiff, mem_corona8, mem_corona4]; constructor
  · rintro ⟨⟨hn, ⟨a, b⟩, huG, hne, hmax⟩, hnc4⟩
    have n4 : ∀ q, Adj4 q (x, y) → q ∉ G := fun q hq hqG => hnc4 ⟨hn, q, hqG, hq⟩
    have h1 := n4 (x + 1, y) (adj4_mk (by simp))
    have h2 := n4 (x - 1, y) (adj4_mk (by simp))
    have h3 := n4 (x, y + 1) (adj4_mk (by simp))
    have h4 := n4 (x, y - 1) (adj4_mk (by simp))
    have hor : (a = x + 1 ∧ b = y + 1) ∨ (a = x + 1 ∧ b = y - 1) ∨
        (a = x - 1 ∧ b = y + 1) ∨ (a = x - 1 ∧ b = y - 1) := by
      have hax : a = x - 1 ∨ a = x ∨ a = x + 1 := by dsimp only at hmax; omega
      have hby : b = y - 1 ∨ b = y ∨ b = y + 1 := by dsimp only at hmax; omega
      rcases hax with rfl | rfl | rfl <;> rcases hby with rfl | rfl | rfl <;>
        first | contradiction | exact absurd rfl hne | omega
    refine ⟨hn, h1, h2, h3, h4, ?_⟩
    rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl huG
    · exact Or.inr (Or.inl huG)
    · exact Or.inr (Or.inr (Or.inl huG))
    · exact Or.inr (Or.inr (Or.inr huG))
  · rintro ⟨hn, h1, h2, h3, h4, hdiag⟩
    refine ⟨⟨hn, ?_⟩, fun ⟨_, ⟨a, b⟩, huG, ha⟩ => ?_⟩
    · rcases hdiag with h | h | h | h
      · exact ⟨(x + 1, y + 1), h, adj8_mk (fun e => by
        have := Prod.mk.inj e; omega) (by simp) (by simp)⟩
      · exact ⟨(x + 1, y - 1), h, adj8_mk (fun e => by
        have := Prod.mk.inj e; omega) (by simp) (by simp)⟩
      · exact ⟨(x - 1, y + 1), h, adj8_mk (fun e => by
        have := Prod.mk.inj e; omega) (by simp) (by simp)⟩
      · exact ⟨(x - 1, y - 1), h, adj8_mk (fun e => by
        have := Prod.mk.inj e; omega) (by simp) (by simp)⟩
    · have : (a = x + 1 ∧ b = y) ∨ (a = x - 1 ∧ b = y) ∨
          (a = x ∧ b = y + 1) ∨ (a = x ∧ b = y - 1) := by unfold Adj4 at ha; omega
      rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> contradiction

private lemma oc_diag_no_horiz {G : Finset (ℤ × ℤ)} (hG : IsPolyomino G)
    (hoG : IsOrthogonallyConvex G) (x y : ℤ)
    (hu : (x, y) ∈ corona8 G \ corona4 G) (hv : (x + 1, y) ∈ corona8 G \ corona4 G) : False := by
  rcases mem_diag_corona_iff.mp hu with ⟨hx0, hx1, hxm1, hxp, hxm, hdu⟩
  rcases mem_diag_corona_iff.mp hv with ⟨_, hx2, _, hx1p, hx1m, hdv⟩
  have hL : (x - 1, y + 1) ∈ G ∨ (x - 1, y - 1) ∈ G := by
    rcases hdu with h | h | h | h
    · exact absurd h hx1p
    · exact absurd h hx1m
    · exact Or.inl h
    · exact Or.inr h
  have hR : (x + 2, y + 1) ∈ G ∨ (x + 2, y - 1) ∈ G := by
    rcases hdv with h | h | h | h
    · exact Or.inl (by convert h using 2; ring1)
    · exact Or.inr (by convert h using 2; ring1)
    · exact absurd (by convert h using 2; ring1 : (x, y + 1) ∈ G) hxp
    · exact absurd (by convert h using 2; ring1 : (x, y - 1) ∈ G) hxm
  have cross : ∀ sy₁ sy₂ : ℤ, sy₁ ∈ ({1, -1} : Finset ℤ) → sy₂ ∈ ({1, -1} : Finset ℤ) →
      (x - 1, y + sy₁) ∈ G → (x + 2, y + sy₂) ∈ G → False := by
    intro sy₁ sy₂ hs1 hs2 hA hB
    simp only [mem_insert, mem_singleton] at hs1 hs2
    obtain ⟨b, hbL, hb⟩ := polyomino_adj_col_bridge hG hA hB (x := x - 1) (le_refl _) (by omega)
    rw [sub_add_cancel] at hb; have hbout : b ≤ y - 2 ∨ y + 2 ≤ b := by
      by_contra h; have hbc : b = y - 1 ∨ b = y ∨ b = y + 1 := by omega
      rcases hbc with rfl | rfl | rfl
      · exact hxm hb
      · exact hx0 hb
      · exact hxp hb
    rcases hbout with hblo | hbhi
    · have hcR : y + 2 ≤ y + sy₂ → False := fun _ => by omega
      obtain ⟨c, hc, hc2⟩ :=
        polyomino_adj_col_bridge hG hb hB (x := x + 1) (by omega) (by omega)
      rw [show x + 1 + 1 = x + 2 by ring1] at hc2
      have hcout : c ≤ y - 2 ∨ y + 2 ≤ c := by
        by_contra h; have : c = y - 1 ∨ c = y ∨ c = y + 1 := by omega
        rcases this with rfl | rfl | rfl
        · exact hx1m hc
        · exact hx1 hc
        · exact hx1p hc
      rcases hcout with hclo | hchi
      · have hR' : (x + 2, y - 1) ∈ G :=
          hoG.1 (x + 2) c (y + sy₂) (y - 1) hc2 hB (by omega)
            (by rcases hs2 with rfl | rfl <;> omega)
        have hL' : (x - 1, y - 1) ∈ G :=
          hoG.1 (x - 1) b (y + sy₁) (y - 1) hbL hA (by omega)
            (by rcases hs1 with rfl | rfl <;> omega)
        exact hxm (hoG.2 (y - 1) (x - 1) (x + 2) x hL' hR' (by omega) (by omega))
      · rcases oc_adj_cols hG hoG hb hc (by omega : b ≤ y) (by omega) with ha | hd
        · exact hxp ha
        · exact hx1 hd
    · obtain ⟨c, hc, hc2⟩ :=
        polyomino_adj_col_bridge hG hb hB (x := x + 1) (by omega) (by omega)
      rw [show x + 1 + 1 = x + 2 by ring1] at hc2
      have hcout : c ≤ y - 2 ∨ y + 2 ≤ c := by
        by_contra h; have : c = y - 1 ∨ c = y ∨ c = y + 1 := by omega
        rcases this with rfl | rfl | rfl
        · exact hx1m hc
        · exact hx1 hc
        · exact hx1p hc
      rcases hcout with hclo | hchi
      · rcases oc_adj_cols (flipY_props G |>.2.1 hG) (flipY_props G |>.2.2.1 hoG)
          ((flipY_props G |>.1 (x, b)).mpr hb) ((flipY_props G |>.1 (x + 1, c)).mpr hc)
          (by omega : -b ≤ -y) (by omega : -y < -c) with ha | hd
        · exact hxm ((flipY_props G |>.1 (x, y - 1)).mp (by simpa [flipY, sub_eq_add_neg,
          add_comm] using ha))
        · exact hx1 ((flipY_props G |>.1 (x + 1, y)).mp hd)
      · have hR' : (x + 2, y + 1) ∈ G :=
          hoG.1 (x + 2) (y + sy₂) c (y + 1) hB hc2 (by rcases hs2 with rfl | rfl <;> omega)
            (by omega)
        have hL' : (x - 1, y + 1) ∈ G :=
          hoG.1 (x - 1) (y + sy₁) b (y + 1) hA hbL (by rcases hs1 with rfl | rfl <;> omega)
            (by omega)
        exact hxp (hoG.2 (y + 1) (x - 1) (x + 2) x hL' hR' (by omega) (by omega))
  rcases hL with hL | hL <;> rcases hR with hR | hR
  · exact cross 1 1 (by simp) (by simp) hL hR
  · exact cross 1 (-1) (by simp) (by simp) hL hR
  · exact cross (-1) 1 (by simp) (by simp) hL hR
  · exact cross (-1) (-1) (by simp) (by simp) hL hR

private lemma oc_diag_indep {G : Finset (ℤ × ℤ)} (hG : IsPolyomino G)
    (hoG : IsOrthogonallyConvex G) :
    ∀ u ∈ corona8 G \ corona4 G, ∀ v ∈ corona8 G \ corona4 G, ¬ Adj4 u v := by
  rintro ⟨x₁, y₁⟩ hu ⟨x₂, y₂⟩ hv huv
  have hcases : (x₂ = x₁ + 1 ∧ y₂ = y₁) ∨ (x₁ = x₂ + 1 ∧ y₁ = y₂) ∨
      (y₂ = y₁ + 1 ∧ x₂ = x₁) ∨ (y₁ = y₂ + 1 ∧ x₁ = x₂) := by unfold Adj4 at huv; omega
  have swapD : ∀ a b, (a, b) ∈ corona8 G \ corona4 G →
      (b, a) ∈ corona8 (G.image Prod.swap) \ corona4 (G.image Prod.swap) := fun a b h => by
    rcases swap_props G with ⟨_, _, _, hc4, hc8, _⟩
    exact mem_sdiff.mpr ⟨(hc8 (a, b)).mpr (mem_sdiff.mp h).1,
      fun h4 => (mem_sdiff.mp h).2 ((hc4 (a, b)).mp h4)⟩
  rcases hcases with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hy, hx⟩ | ⟨hy, hx⟩
  · rw [hx, hy] at hv; exact oc_diag_no_horiz hG hoG x₁ y₁ hu hv
  · rw [hx, hy] at hu; exact oc_diag_no_horiz hG hoG x₂ y₂ hv hu
  · rw [hx, hy] at hv
    exact oc_diag_no_horiz ((swap_props G).2.1 hG) ((swap_props G).2.2.1 hoG) y₁ x₁
      (swapD _ _ hu) (swapD _ _ hv)
  · rw [hx, hy] at hu
    exact oc_diag_no_horiz ((swap_props G).2.1 hG) ((swap_props G).2.2.1 hoG) y₂ x₂
      (swapD _ _ hv) (swapD _ _ hu)

private lemma oc_deg2_diag_ne {G : Finset (ℤ × ℤ)} (hG : IsPolyomino G)
    (hoG : IsOrthogonallyConvex G) {x y : ℤ}
    (hv : (x, y) ∈ corona8 G \ corona4 G) (hne : (x + 1, y + 1) ∈ G) :
    deg4In (corona8 G) (x, y) = 2 := by
  rcases mem_diag_corona_iff.mp hv with ⟨hx0, hx1, hxm1, hxp, hxm, _⟩
  have ha : (x + 1, y) ∈ corona8 G :=
    corona4_subset_corona8 G (mem_corona4.mpr ⟨hx1, (x + 1, y + 1), hne, adj4_mk (by simp)⟩)
  have hb : (x, y + 1) ∈ corona8 G :=
    corona4_subset_corona8 G (mem_corona4.mpr ⟨hxp, (x + 1, y + 1), hne, adj4_mk (by simp)⟩)
  have not_left : ∀ {K : Finset (ℤ × ℤ)}, IsPolyomino K → IsOrthogonallyConvex K →
      ∀ a b : ℤ, (a, b) ∈ corona8 K \ corona4 K → (a + 1, b + 1) ∈ K →
      (a - 1, b) ∉ corona8 K := by
    intro K hK hoK a b hab hneK hmem
    rcases mem_diag_corona_iff.mp hab with ⟨h0, h1, hm1, hp, hm, _⟩
    by_cases hc4 : (a - 1, b) ∈ corona4 K
    · rcases mem_corona4.mp hc4 with ⟨_, ⟨u, w⟩, huK, hadj⟩
      have hpos : (u = a ∧ w = b) ∨ (u = a - 1 ∧ w = b + 1) ∨
          (u = a - 1 ∧ w = b - 1) ∨ (u = a - 2 ∧ w = b) := by unfold Adj4 at hadj; omega
      rcases hpos with ⟨hu, hw⟩ | ⟨hu, hw⟩ | ⟨hu, hw⟩ | ⟨hu, hw⟩ <;> rw [hu, hw] at huK
      · exact h0 huK
      · exact hp (hoK.2 (b + 1) (a - 1) (a + 1) a huK hneK (by omega) (by omega))
      · obtain ⟨z, hz1, hz2, hzK⟩ := oc_gap2_cols hK hoK huK hneK
        have hzc : z = b - 1 ∨ z = b ∨ z = b + 1 := by omega
        rcases hzc with rfl | rfl | rfl
        · exact hm hzK
        · exact h0 hzK
        · exact hp hzK
      · obtain ⟨z, hza, hzK⟩ :=
          polyomino_adj_col_bridge hK huK hneK (x := a - 1) (by omega) (by omega)
        rw [sub_add_cancel] at hzK; have : z ≤ b - 1 ∨ b + 2 ≤ z := by
          by_contra h; have hzc : z = b ∨ z = b + 1 := by omega
          rcases hzc with rfl | rfl
          · exact h0 hzK
          · exact hp hzK
        rcases this with hzlo | hzhi
        · rcases oc_adj_cols hK hoK hzK hneK (by omega : z ≤ b) (by omega) with hA | hB
          · exact hp hA
          · exact h1 hB
        · obtain ⟨t, htL, ht⟩ :=
            polyomino_adj_col_bridge hK huK hza (x := a - 2) (le_refl _) (by omega)
          rw [show a - 2 + 1 = a - 1 by ring1] at ht
          have htout : t ≤ b ∨ b + 2 ≤ t := by
            by_cases hte : t = b + 1
            · exact absurd (hoK.2 (b + 1) (a - 1) (a + 1) a (hte ▸ ht) hneK (by omega)
              (by omega)) hp
            · omega
          rcases htout with htlo | hthi
          · rcases oc_adj_cols hK hoK ht (by simpa [sub_add_cancel] using hzK) (by omega : t ≤
            b) (by omega) with hA | hB
            · exact absurd (hoK.2 (b + 1) (a - 1) (a + 1) a hA hneK
                (by omega) (by omega)) hp
            · exact h0 (by simpa [sub_add_cancel] using hB)
          · have hL' : (a - 2, b + 1) ∈ K := hoK.1 (a - 2) b t (b + 1) huK htL (by omega) (by omega)
            exact hp (hoK.2 (b + 1) (a - 2) (a + 1) a hL' hneK (by omega) (by omega))
    · exact oc_diag_indep hK hoK (a, b) hab (a - 1, b) (mem_sdiff.mpr ⟨hmem, hc4⟩)
        (adj4_mk (by simp))
  have hc : (x - 1, y) ∉ corona8 G := not_left hG hoG x y hv hne
  have hd : (x, y - 1) ∉ corona8 G := fun hmem => by
    rcases swap_props G with ⟨hm, hpS, hoS, hc4S, hc8S, _⟩
    have hvS : (y, x) ∈ corona8 (G.image Prod.swap) \ corona4 (G.image Prod.swap) :=
      mem_sdiff.mpr ⟨(hc8S (x, y)).mpr (mem_sdiff.mp hv).1,
        fun h4 => (mem_sdiff.mp hv).2 ((hc4S (x, y)).mp h4)⟩
    exact not_left (hpS hG) (hoS hoG) y x hvS ((hm (x + 1, y + 1)).mpr hne)
      ((hc8S (x, y - 1)).mpr hmem)
  exact deg4In_eq_two_of_iff (by ext q; simp only [neighbors4, mem_insert, mem_singleton]; exact
    ⟨by rintro (rfl | rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl | rfl) <;> simp⟩)
    (fun h => by
        have := Prod.mk.inj h; omega) ha hb hc hd

private lemma oc_deg2_c4_one {G : Finset (ℤ × ℤ)} (hG : IsPolyomino G)
    (hoG : IsOrthogonallyConvex G) {x y : ℤ}
    (hx0 : (x, y) ∉ G) (hm : (x, y - 1) ∈ G)
    (hx1 : (x + 1, y) ∉ G) (hxm1 : (x - 1, y) ∉ G) (hp : (x, y + 1) ∉ G) :
    deg4In (corona8 G) (x, y) = 2 := by
  have ha : (x + 1, y) ∈ corona8 G := mem_corona8.mpr
    ⟨hx1, (x, y - 1), hm, adj8_mk (fun e => by
        have := Prod.mk.inj e; omega) (by simp) (by simp)⟩
  have hb : (x - 1, y) ∈ corona8 G := mem_corona8.mpr
    ⟨hxm1, (x, y - 1), hm, adj8_mk (fun e => by
        have := Prod.mk.inj e; omega) (by simp) (by simp)⟩
  have hc : (x, y - 1) ∉ corona8 G := fun h => (mem_corona8.mp h).1 hm
  have hd : (x, y + 1) ∉ corona8 G := fun h => by
    rcases mem_corona8.mp h with ⟨_, ⟨u, w⟩, huG, _, hmax⟩
    have hux : u = x - 1 ∨ u = x ∨ u = x + 1 := by omega
    have hwgt : y ≤ w := by omega
    rcases eq_or_lt_of_le hwgt with rfl | hlt
    · rcases hux with rfl | rfl | rfl <;> contradiction
    · rcases hux with rfl | rfl | rfl
      · rcases flipX_props G with ⟨hmF, hpF, hoF, _, _, _⟩
        rcases oc_adj_cols (hpF hG) (hoF hoG) ((hmF (x, y - 1)).mpr hm)
          (show (-x + 1, w) ∈ G.image flipX by
            convert (hmF (x - 1, w)).mpr huG using 1
            exact Prod.ext (by simp [flipX]; ring1) (by simp [flipX]))
          (by omega : y - 1 ≤ y - 1) (by omega) with hA | hB
        · exact hx0 ((hmF (x, y)).mp (by simpa [flipX, sub_eq_add_neg] using hA))
        · have hB' : (x - 1, y - 1) ∈ G :=
            (hmF (x - 1, y - 1)).mp (by
                convert hB using 1
                exact Prod.ext (by simp [flipX]; try omega) (by simp [flipX]; try omega))
          exact hxm1 (hoG.1 (x - 1) (y - 1) w y hB' huG (by omega) (by omega))
      · exact hx0 (hoG.1 u (y - 1) w y hm huG (by omega) (by omega))
      · rcases oc_adj_cols hG hoG hm huG (by omega : y - 1 ≤ y - 1) (by omega) with hA | hB
        · exact hx0 (by simpa [sub_add_cancel] using hA)
        · exact hx1 (hoG.1 (x + 1) (y - 1) w y hB huG (by omega) (by omega))
  exact deg4In_eq_two_of_iff (by ext q; simp only [neighbors4, mem_insert, mem_singleton]; exact
    ⟨by rintro (rfl | rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl | rfl) <;> simp⟩)
    (fun e => by
        have := Prod.mk.inj e; omega) ha hb hc hd

/-- For every orthogonally convex polyomino `H`, its `8`-corona `corona8 H` is `2`-regular in the
`4`-adjacency graph, `corona8 H \ corona4 H` is a `4`-independent set of cardinality
`4 + concaveCount H`, and `(corona8 H).card = 2 * (xSpan H + ySpan H) + 4`. -/
theorem orthogonallyConvex_corona8_structure {H : Finset (ℤ × ℤ)}
    (hpoly : IsPolyomino H) (hoc : IsOrthogonallyConvex H) :
    (corona8 H).card = 2 * (xSpan H + ySpan H) + 4 ∧
      (corona8 H \ corona4 H).card = 4 + concaveCount H ∧
      (∀ v ∈ corona8 H, deg4In (corona8 H) v = 2) ∧
      (∀ u ∈ corona8 H \ corona4 H, ∀ v ∈ corona8 H \ corona4 H, ¬ Adj4 u v) := by
  have hD_indep := oc_diag_indep hpoly hoc
  have hdeg2 : ∀ v ∈ corona8 H, deg4In (corona8 H) v = 2 := by
    rintro ⟨x, y⟩ hv
    by_cases hc4 : (x, y) ∈ corona4 H
    · have hx0 := (mem_corona4.mp hc4).1
      have not_bx : ¬ ((x + 1, y) ∈ H ∧ (x - 1, y) ∈ H) := fun ⟨h1, h2⟩ =>
        hx0 (hoc.2 y (x - 1) (x + 1) x h2 h1 (by omega) (by omega))
      have not_by : ¬ ((x, y + 1) ∈ H ∧ (x, y - 1) ∈ H) := fun ⟨h1, h2⟩ =>
        hx0 (hoc.1 x (y - 1) (y + 1) y h2 h1 (by omega) (by omega))
      have c4_two : ∀ sx sy : ℤ, (sx = 1 ∨ sx = -1) → (sy = 1 ∨ sy = -1) →
          (x + sx, y) ∈ H → (x, y + sy) ∈ H → deg4In (corona8 H) (x, y) = 2 := by
        intro sx sy hsx hsy hA hB
        have hnA : (x - sx, y) ∉ H := fun h => by
          rcases hsx with rfl | rfl
          · exact not_bx ⟨hA, h⟩
          · exact not_bx ⟨by convert h using 2; ring1, by convert hA using 2; ring1⟩
        have hnB : (x, y - sy) ∉ H := fun h => by
          rcases hsy with rfl | rfl
          · exact not_by ⟨hB, h⟩
          · exact not_by ⟨by convert h using 2; ring1, by convert hB using 2; ring1⟩
        have ha : (x - sx, y) ∈ corona8 H := mem_corona8.mpr
          ⟨hnA, (x, y + sy), hB, adj8_mk (fun e => by
        have := Prod.mk.inj e; omega)
            (by rcases hsx with rfl | rfl <;> simp) (by rcases hsy with rfl | rfl <;> simp)⟩
        have hb : (x, y - sy) ∈ corona8 H := mem_corona8.mpr
          ⟨hnB, (x + sx, y), hA, adj8_mk (fun e => by
        have := Prod.mk.inj e; omega)
            (by rcases hsx with rfl | rfl <;> simp) (by rcases hsy with rfl | rfl <;> simp)⟩
        exact deg4In_eq_two_of_iff
          (by rcases hsx with rfl | rfl <;> rcases hsy with rfl | rfl <;>
            (ext q; simp only [neighbors4, mem_insert, mem_singleton, sub_eq_add_neg]; exact
              ⟨by rintro (rfl | rfl | rfl | rfl) <;> simp,
               by rintro (rfl | rfl | rfl | rfl) <;> simp⟩))
          (fun e => by
        have := Prod.mk.inj e; omega) ha hb
          (fun h => (mem_corona8.mp h).1 hA) (fun h => (mem_corona8.mp h).1 hB)
      by_cases h1 : (x + 1, y) ∈ H
      · by_cases h3 : (x, y + 1) ∈ H
        · exact c4_two 1 1 (Or.inl rfl) (Or.inl rfl) h1 h3
        · by_cases h4 : (x, y - 1) ∈ H
          · exact c4_two 1 (-1) (Or.inl rfl) (Or.inr rfl) h1 (by simpa [sub_eq_add_neg] using h4)
          · have h2 : (x - 1, y) ∉ H := fun h => not_bx ⟨h1, h⟩
            rcases swap_props H with ⟨hm, hpS, hoS, _, hc8S, _⟩
            rcases flipY_props (H.image Prod.swap) with ⟨hmY, hpY, hoY, _, hc8Y, _⟩
            have hd := oc_deg2_c4_one (hpY (hpS hpoly)) (hoY (hoS hoc)) (x := y) (y := -x)
              (fun h => hx0 ((hm _).mp ((hmY (y, x)).mp h)))
              (by
                convert (hmY (y, x + 1)).mpr ((hm (x + 1, y)).mpr h1) using 1
                exact Prod.ext (by simp [flipY]; try omega) (by simp [flipY]; try omega))
              (fun h => h3 ((hm _).mp ((hmY (y + 1, x)).mp h)))
              (fun h => h4 ((hm _).mp ((hmY (y - 1, x)).mp h)))
              (fun h => h2 ((hm _).mp ((hmY (y, x - 1)).mp (by
                convert h using 1
                exact Prod.ext (by simp [flipY]; try omega) (by simp [flipY]; try omega)))))
            have hc8eq : corona8 (H.image Prod.swap) = (corona8 H).image Prod.swap := by
              ext ⟨a, b⟩; simp only [mem_image, Prod.swap, Prod.exists, Prod.mk.injEq]
              exact ⟨fun h => ⟨b, a, (hc8S (b, a)).mp h, rfl, rfl⟩,
                fun ⟨u, w, h, hu, hw⟩ => hu ▸ hw ▸ (hc8S (u, w)).mpr h⟩
            have hc8eqY : corona8 ((H.image Prod.swap).image flipY) =
                (corona8 (H.image Prod.swap)).image flipY := by
              ext ⟨a, b⟩; simp only [mem_image, flipY, Prod.exists, Prod.mk.injEq]
              exact ⟨fun h => ⟨a, -b, (hc8Y (a, -b)).mp (by simpa [flipY] using h), rfl, by ring1⟩,
                fun ⟨u, w, h, hu, hw⟩ => hu ▸ hw ▸ (hc8Y (u, w)).mpr h⟩
            change deg4In _ (flipY (y, x)) = 2 at hd
            rw [hc8eqY, (flipY_props (corona8 (H.image Prod.swap))).2.2.2.2.2 (y, x)] at hd
            change deg4In _ (Prod.swap (x, y)) = 2 at hd
            rw [hc8eq, (swap_props (corona8 H)).2.2.2.2.2 (x, y)] at hd; exact hd
      · by_cases h2 : (x - 1, y) ∈ H
        · by_cases h3 : (x, y + 1) ∈ H
          · exact c4_two (-1) 1 (Or.inr rfl) (Or.inl rfl) (by simpa [sub_eq_add_neg] using h2) h3
          · by_cases h4 : (x, y - 1) ∈ H
            · exact c4_two (-1) (-1) (Or.inr rfl) (Or.inr rfl)
                (by simpa [sub_eq_add_neg] using h2) (by simpa [sub_eq_add_neg] using h4)
            · rcases swap_props H with ⟨hm, hpS, hoS, _, hc8S, _⟩
              have hc8eq : corona8 (H.image Prod.swap) = (corona8 H).image Prod.swap := by
                ext ⟨a, b⟩; simp only [mem_image, Prod.swap, Prod.exists, Prod.mk.injEq]
                exact ⟨fun h => ⟨b, a, (hc8S (b, a)).mp h, rfl, rfl⟩,
                  fun ⟨u, w, h, hu, hw⟩ => hu ▸ hw ▸ (hc8S (u, w)).mpr h⟩
              have hd := oc_deg2_c4_one (hpS hpoly) (hoS hoc) (x := y) (y := x)
                (fun h => hx0 ((hm _).mp h)) ((hm _).mpr h2)
                (fun h => h3 ((hm _).mp h)) (fun h => h4 ((hm _).mp h)) (fun h => h1 ((hm _).mp h))
              change deg4In _ (Prod.swap (x, y)) = 2 at hd
              rwa [hc8eq, (swap_props (corona8 H)).2.2.2.2.2 (x, y)] at hd
        · by_cases h4 : (x, y - 1) ∈ H
          · exact oc_deg2_c4_one hpoly hoc hx0 h4 h1 h2 (fun h3 => not_by ⟨h3, h4⟩)
          · have h3 : (x, y + 1) ∈ H := by
              rcases mem_corona4.mp hc4 with ⟨_, ⟨a, b⟩, haH, hadj⟩
              have : (a = x + 1 ∧ b = y) ∨ (a = x - 1 ∧ b = y) ∨
                  (a = x ∧ b = y + 1) ∨ (a = x ∧ b = y - 1) := by unfold Adj4 at hadj; omega
              rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
                first | contradiction | exact haH
            rcases flipY_props H with ⟨hm, hpY, hoY, _, hc8Y, _⟩
            have hc8eq : corona8 (H.image flipY) = (corona8 H).image flipY := by
              ext ⟨a, b⟩; simp only [mem_image, flipY, Prod.exists, Prod.mk.injEq]
              exact ⟨fun h => ⟨a, -b, (hc8Y (a, -b)).mp (by simpa [flipY] using h), rfl, by ring1⟩,
                fun ⟨u, w, h, hu, hw⟩ => hu ▸ hw ▸ (hc8Y (u, w)).mpr h⟩
            have hd := oc_deg2_c4_one (hpY hpoly) (hoY hoc) (x := x) (y := -y)
              (fun h => hx0 ((hm _).mp h))
              (by
                convert (hm (x, y + 1)).mpr h3 using 1
                exact Prod.ext (by simp [flipY]; try omega) (by simp [flipY]; try omega))
              (fun h => h1 ((hm _).mp h)) (fun h => h2 ((hm _).mp h))
              (fun h => h4 ((hm (x, y - 1)).mp (by
                convert h using 1
                exact Prod.ext (by simp [flipY]; try omega) (by simp [flipY]; try omega))))
            change deg4In _ (flipY (x, y)) = 2 at hd
            rwa [hc8eq, (flipY_props (corona8 H)).2.2.2.2.2 (x, y)] at hd
    · have hvD : (x, y) ∈ corona8 H \ corona4 H := mem_sdiff.mpr ⟨hv, hc4⟩
      have liftX : ∀ {K : Finset (ℤ × ℤ)}, IsPolyomino K → IsOrthogonallyConvex K →
          ∀ a b, (a, b) ∈ corona8 K \ corona4 K → (a - 1, b + 1) ∈ K →
          deg4In (corona8 K) (a, b) = 2 := by
        intro K hK hoK a b hD hnw
        rcases flipX_props K with ⟨hm, hpX, hoX, hc4X, hc8X, _⟩
        have hc8eq : corona8 (K.image flipX) = (corona8 K).image flipX := by
          ext ⟨u, w⟩; simp only [mem_image, flipX, Prod.exists, Prod.mk.injEq]
          exact ⟨fun h => ⟨-u, w, (hc8X (-u, w)).mp (by simpa [flipX] using h), by ring1, rfl⟩,
            fun ⟨r, t, h, hr, ht⟩ => hr ▸ ht ▸ (hc8X (r, t)).mpr h⟩
        have hDX : (-a, b) ∈ corona8 (K.image flipX) \ corona4 (K.image flipX) :=
          mem_sdiff.mpr ⟨(hc8X (a, b)).mpr (mem_sdiff.mp hD).1,
            fun h4 => (mem_sdiff.mp hD).2 ((hc4X (a, b)).mp h4)⟩
        have hd := oc_deg2_diag_ne (hpX hK) (hoX hoK) hDX
          (by
                convert (hm (a - 1, b + 1)).mpr hnw using 1
                exact Prod.ext (by simp [flipX]; try omega) (by simp [flipX]; try omega))
        change deg4In _ (flipX (a, b)) = 2 at hd
        rwa [hc8eq, (flipX_props (corona8 K)).2.2.2.2.2 (a, b)] at hd
      rcases (mem_diag_corona_iff.mp hvD).2.2.2.2.2 with h | h | h | h
      · exact oc_deg2_diag_ne hpoly hoc hvD h
      · rcases flipY_props H with ⟨hm, hpY, hoY, hc4Y, hc8Y, _⟩
        have hc8eq : corona8 (H.image flipY) = (corona8 H).image flipY := by
          ext ⟨u, w⟩; simp only [mem_image, flipY, Prod.exists, Prod.mk.injEq]
          exact ⟨fun h' => ⟨u, -w, (hc8Y (u, -w)).mp (by simpa [flipY] using h'), rfl, by ring1⟩,
            fun ⟨r, t, h', hr, ht⟩ => hr ▸ ht ▸ (hc8Y (r, t)).mpr h'⟩
        have hDY : (x, -y) ∈ corona8 (H.image flipY) \ corona4 (H.image flipY) :=
          mem_sdiff.mpr ⟨(hc8Y (x, y)).mpr (mem_sdiff.mp hvD).1,
            fun h4 => (mem_sdiff.mp hvD).2 ((hc4Y (x, y)).mp h4)⟩
        have hd := oc_deg2_diag_ne (hpY hpoly) (hoY hoc) hDY
          (by
                convert (hm (x + 1, y - 1)).mpr h using 1
                exact Prod.ext (by simp [flipY]; try omega) (by simp [flipY]; try omega))
        change deg4In _ (flipY (x, y)) = 2 at hd
        rwa [hc8eq, (flipY_props (corona8 H)).2.2.2.2.2 (x, y)] at hd
      · exact liftX hpoly hoc x y hvD h
      · rcases flipY_props H with ⟨hm, hpY, hoY, hc4Y, hc8Y, _⟩
        have hc8eq : corona8 (H.image flipY) = (corona8 H).image flipY := by
          ext ⟨u, w⟩; simp only [mem_image, flipY, Prod.exists, Prod.mk.injEq]
          exact ⟨fun h' => ⟨u, -w, (hc8Y (u, -w)).mp (by simpa [flipY] using h'), rfl, by ring1⟩,
            fun ⟨r, t, h', hr, ht⟩ => hr ▸ ht ▸ (hc8Y (r, t)).mpr h'⟩
        have hDY : (x, -y) ∈ corona8 (H.image flipY) \ corona4 (H.image flipY) :=
          mem_sdiff.mpr ⟨(hc8Y (x, y)).mpr (mem_sdiff.mp hvD).1,
            fun h4 => (mem_sdiff.mp hvD).2 ((hc4Y (x, y)).mp h4)⟩
        have hd := liftX (hpY hpoly) (hoY hoc) x (-y) hDY
          (by
                convert (hm (x - 1, y - 1)).mpr h using 1
                exact Prod.ext (by simp [flipY]; try omega) (by simp [flipY]; try omega))
        change deg4In _ (flipY (x, y)) = 2 at hd
        rwa [hc8eq, (flipY_props (corona8 H)).2.2.2.2.2 (x, y)] at hd
  have hinternal_c8 : (directedInternal (corona8 H)).card = 2 * (corona8 H).card := by
    have heq : directedInternal (corona8 H) =
        (corona8 H).biUnion fun v =>
          ((neighbors4 v).filter (· ∈ corona8 H)).image fun u => (v, u) := by
      ext ⟨u, v⟩
      simp only [mem_directedInternal, mem_biUnion, mem_image, mem_filter,
        mem_neighbors4, Prod.mk.injEq]
      exact ⟨fun ⟨hu, hv, huv⟩ => ⟨u, hu, v, ⟨huv, hv⟩, rfl, rfl⟩,
        fun ⟨_, hu, _, ⟨huv, hv⟩, rfl, rfl⟩ => ⟨hu, hv, huv⟩⟩
    rw [heq, card_biUnion]
    · calc ∑ v ∈ corona8 H, (((neighbors4 v).filter (· ∈ corona8 H)).image fun u => (v, u)).card
          = ∑ v ∈ corona8 H, deg4In (corona8 H) v := sum_congr rfl fun v _ =>
              card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).2
        _ = ∑ _v ∈ corona8 H, 2 := sum_congr rfl fun v hv => hdeg2 v hv
        _ = 2 * (corona8 H).card := by rw [sum_const, smul_eq_mul, mul_comm]
    · intro v₁ _ v₂ _ hne
      refine disjoint_left.mpr fun e he₁ he₂ => ?_
      simp only [mem_image] at he₁ he₂; rcases he₁ with ⟨_, _, rfl⟩; rcases he₂ with ⟨_, _, h⟩
      exact hne (Prod.mk.inj h).1.symm
  have hper_c8 : edgePerimeter (corona8 H) = 2 * (corona8 H).card := by
    have := perimeter_add_internal (corona8 H); omega
  let F := corona8 H ∪ H
  have hHole_c8 : IsHole (corona8 H) H := ⟨sdiff_disjoint, hpoly, fun u hu v huv =>
    if hv : v ∈ H then Or.inl hv else Or.inr (corona4_subset_corona8 H (mem_corona4.mpr ⟨hv, u,
      hu, huv⟩))⟩
  have hper_c8_eq : edgePerimeter (corona8 H) = edgePerimeter F + edgePerimeter H := by
    refine le_antisymm ?_ (boundary_decomposition_single hHole_c8)
    have hsub : directedBoundary (corona8 H) ⊆
        directedBoundary F ∪ (directedBoundary H).image Prod.swap := by
      intro ⟨u, v⟩ he
      rcases mem_directedBoundary.mp he with ⟨hu, hv, huv⟩
      by_cases hvH : v ∈ H
      · exact mem_union_right _ (mem_image.mpr ⟨(v, u),
          mem_directedBoundary.mpr ⟨hvH, (mem_corona8.mp hu).1, adj4_symm huv⟩, rfl⟩)
      · exact mem_union_left _ (mem_directedBoundary.mpr
          ⟨mem_union_left H hu, fun h => (mem_union.mp h).elim hv hvH, huv⟩)
    refine (card_le_card hsub).trans ?_
    simpa [edgePerimeter, card_image_of_injective _ Prod.swap_injective] using
      card_union_le (directedBoundary F) ((directedBoundary H).image Prod.swap)
  have hFne : F.Nonempty := hpoly.1.mono subset_union_right
  have memF : ∀ a b : ℤ, (a, b) ∈ F ↔
      ∃ u ∈ H, (u.1 - a).natAbs ≤ 1 ∧ (u.2 - b).natAbs ≤ 1 := by
    intro a b
    simp only [F, mem_union, mem_corona8, Adj8]; constructor
    · rintro (⟨_, u, hu, _, hmax⟩ | hH)
      · exact ⟨u, hu, by omega, by omega⟩
      · exact ⟨(a, b), hH, by simp, by simp⟩
    · rintro ⟨⟨r, t⟩, hu, hx, hy⟩
      by_cases hH : (a, b) ∈ H
      · exact Or.inr hH
      · have hne : ¬ (r = a ∧ t = b) := fun ⟨e1, e2⟩ => hH (e1 ▸ e2 ▸ hu)
        exact Or.inl ⟨hH, (r, t), hu, fun e => hH (e ▸ hu), by dsimp only at hx hy ⊢; omega⟩
  have hF_box : xMin F hFne = xMin H hpoly.1 - 1 ∧ xMax F hFne = xMax H hpoly.1 + 1 ∧
      yMin F hFne = yMin H hpoly.1 - 1 ∧ yMax F hFne = yMax H hpoly.1 + 1 := by
    rcases hole_inside_fill_box hHole_c8.2.2 subset_union_left subset_union_right
      hpoly.1 hFne with ⟨h1, h2, h3, h4⟩
    have bd : ∀ p ∈ F, xMin H hpoly.1 - 1 ≤ p.1 ∧ p.1 ≤ xMax H hpoly.1 + 1 ∧
        yMin H hpoly.1 - 1 ≤ p.2 ∧ p.2 ≤ yMax H hpoly.1 + 1 := by
      rintro ⟨a, b⟩ hp
      rcases (memF a b).mp hp with ⟨u, hu, hx, hy⟩
      have := mem_xMin_le hpoly.1 hu; have := mem_le_xMax hpoly.1 hu
      have := mem_yMin_le hpoly.1 hu; have := mem_le_yMax hpoly.1 hu
      exact ⟨by omega, by omega, by omega, by omega⟩
    obtain ⟨y₁, hy₁⟩ := exists_xMin hFne; obtain ⟨y₂, hy₂⟩ := exists_xMax hFne
    obtain ⟨x₁, hx₁⟩ := exists_yMin hFne; obtain ⟨x₂, hx₂⟩ := exists_yMax hFne
    have b1 : xMin H hpoly.1 - 1 ≤ xMin F hFne := (bd _ hy₁).1
    have b2 : xMax F hFne ≤ xMax H hpoly.1 + 1 := (bd _ hy₂).2.1
    have b3 : yMin H hpoly.1 - 1 ≤ yMin F hFne := (bd _ hx₁).2.2.1
    have b4 : yMax F hFne ≤ yMax H hpoly.1 + 1 := (bd _ hx₂).2.2.2
    change xMin H hpoly.1 ≥ xMin F hFne + 1 at h1
    change xMax H hpoly.1 + 1 ≤ xMax F hFne at h2
    change yMin H hpoly.1 ≥ yMin F hFne + 1 at h3
    change yMax H hpoly.1 + 1 ≤ yMax F hFne at h4
    exact ⟨by omega, by omega, by omega, by omega⟩
  have hF_spans : xSpan F = xSpan H + 2 ∧ ySpan F = ySpan H + 2 := by
    have := xSpan_eq hFne; have := xSpan_eq hpoly.1
    have := ySpan_eq hFne; have := ySpan_eq hpoly.1
    omega
  have vconv : ∀ {K : Finset (ℤ × ℤ)}, IsPolyomino K → IsOrthogonallyConvex K →
      ∀ x y₁ y₂ y : ℤ,
      (∃ u ∈ K, (u.1 - x).natAbs ≤ 1 ∧ (u.2 - y₁).natAbs ≤ 1) →
      (∃ u ∈ K, (u.1 - x).natAbs ≤ 1 ∧ (u.2 - y₂).natAbs ≤ 1) →
      y₁ ≤ y → y ≤ y₂ → ∃ u ∈ K, (u.1 - x).natAbs ≤ 1 ∧ (u.2 - y).natAbs ≤ 1 := by
    intro K hK hoK x y₁ y₂ y ⟨⟨a₁, b₁⟩, h1, hx1, hy1⟩ ⟨⟨a₂, b₂⟩, h2, hx2, hy2⟩ hlo hhi
    by_cases hb1 : y - 1 ≤ b₁
    · exact ⟨(a₁, b₁), h1, hx1, by omega⟩
    · by_cases hb2 : b₂ ≤ y + 1
      · exact ⟨(a₂, b₂), h2, hx2, by omega⟩
      · have adj_hit : ∀ c b' b'' : ℤ, (c - x).natAbs ≤ 1 → ((c + 1) - x).natAbs ≤ 1 →
            b' ≤ y - 1 → y ≤ b'' → (c, b') ∈ K → (c + 1, b'') ∈ K →
            ∃ u ∈ K, (u.1 - x).natAbs ≤ 1 ∧ (u.2 - y).natAbs ≤ 1 := by
          intro c b' b'' hc1 hc2 h' h'' hA hB
          rcases oc_adj_cols hK hoK hA hB h' (by omega) with ha | hb
          · exact ⟨(c, y), by convert ha using 2; ring1, hc1, by simp⟩
          · exact ⟨(c + 1, y - 1), hb, hc2, by simp⟩
        have adj_rev : ∀ c b' b'' : ℤ, ((c + 1) - x).natAbs ≤ 1 → (c - x).natAbs ≤ 1 →
            b' ≤ y - 1 → y ≤ b'' → (c + 1, b') ∈ K → (c, b'') ∈ K →
            ∃ u ∈ K, (u.1 - x).natAbs ≤ 1 ∧ (u.2 - y).natAbs ≤ 1 := by
          intro c b' b'' hc1 hc2 h' h'' hA hB
          rcases flipX_props K with ⟨hm, hpX, hoX, _, _, _⟩
          rcases oc_adj_cols (hpX hK) (hoX hoK) ((hm (c + 1, b')).mpr hA)
            (by
                convert (hm (c, b'')).mpr hB using 1
                exact Prod.ext (by simp [flipX]) rfl) h' (by dsimp [flipX]; omega) with ha | hb
          · exact ⟨(c + 1, y), (hm _).mp (by
                convert ha using 1
                exact Prod.ext (by simp [flipX]) (by simp [flipX])), hc1, by simp⟩
          · exact ⟨(c, y - 1), (hm _).mp (by
                convert hb using 1
                exact Prod.ext (by simp [flipX]) (by simp [flipX])), hc2, by simp⟩
        by_cases heq : a₁ = a₂
        · subst heq; exact ⟨(a₁, y), hoK.1 a₁ b₁ b₂ y h1 h2 (by omega) (by omega), hx1, by simp⟩
        · by_cases hd1 : a₂ = a₁ + 1
          · subst hd1; exact adj_hit a₁ b₁ b₂ hx1 hx2 (by omega) (by omega) h1 h2
          · by_cases hd2 : a₁ = a₂ + 1
            · subst hd2; exact adj_rev a₂ b₁ b₂ hx1 hx2 (by omega) (by omega) h1 h2
            · by_cases hlt : a₁ < a₂
              · have ha1 : a₁ = x - 1 := by omega
                have ha2 : a₂ = x + 1 := by omega
                subst ha1; subst ha2; obtain ⟨b, _, _, hbK⟩ := oc_gap2_cols hK hoK h1 h2
                by_cases hbm : (b - y).natAbs ≤ 1
                · exact ⟨(x, b), hbK, by simp, hbm⟩
                · by_cases hblo : b ≤ y - 1
                  · exact adj_hit x b b₂ (by simp) (by simp) hblo (by omega) hbK h2
                  · exact adj_hit (x - 1) b₁ b (by simp) (by simp) (by omega) (by omega) h1
                      (by convert hbK using 2; ring1)
              · have ha1 : a₁ = x + 1 := by omega
                have ha2 : a₂ = x - 1 := by omega
                subst ha1; subst ha2; obtain ⟨b, _, _, hbK⟩ := oc_gap2_cols hK hoK h2 h1
                by_cases hbm : (b - y).natAbs ≤ 1
                · exact ⟨(x, b), hbK, by simp, hbm⟩
                · by_cases hblo : b ≤ y - 1
                  · exact adj_rev (x - 1) b b₂ (by simp) (by simp) hblo (by omega)
                      (by convert hbK using 2; ring1) h2
                  · exact adj_rev x b₁ b (by simp) (by simp) (by omega) (by omega) h1 hbK
  have hF_oc : IsOrthogonallyConvex F := by
    refine ⟨fun x y₁ y₂ y h1 h2 hlo hhi =>
      (memF x y).mpr (vconv hpoly hoc x y₁ y₂ y ((memF _ _).mp h1) ((memF _ _).mp h2) hlo hhi),
      fun y x₁ x₂ x h1 h2 hlo hhi => ?_⟩
    rcases swap_props H with ⟨hm, hpS, hoS, _, _, _⟩
    have toS : ∀ a b, (a, b) ∈ F →
        ∃ u ∈ H.image Prod.swap, (u.1 - b).natAbs ≤ 1 ∧ (u.2 - a).natAbs ≤ 1 := by
      intro a b h; rcases (memF a b).mp h with ⟨⟨r, t⟩, hr, hx, hy⟩
      exact ⟨(t, r), (hm (r, t)).mpr hr, hy, hx⟩
    rcases vconv (hpS hpoly) (hoS hoc) y x₁ x₂ x (toS _ _ h1) (toS _ _ h2) hlo hhi with
      ⟨⟨t, r⟩, htr, hy, hx⟩
    exact (memF x y).mpr ⟨(r, t), (hm (r, t)).mp htr, hx, hy⟩
  have hF_slices : edgePerimeter F = 2 * (xSpan F + ySpan F) := by
    refine (perimeter_ge_of_slices hFne (fun x hx => ?_) (fun y hy => ?_)).2.mpr hF_oc
    · rcases mem_Icc.mp hx with ⟨hx1, hx2⟩
      have hx1' : xMin H hpoly.1 - 1 ≤ x := hF_box.1 ▸ hx1
      have hx2' : x ≤ xMax H hpoly.1 + 1 := hF_box.2.1 ▸ hx2
      by_cases hxl : x = xMin H hpoly.1 - 1
      · obtain ⟨y, hy⟩ := exists_xMin hpoly.1
        exact ⟨y, (memF x y).mpr ⟨_, hy, by dsimp only; omega, by simp⟩⟩
      · by_cases hxr : x = xMax H hpoly.1 + 1
        · obtain ⟨y, hy⟩ := exists_xMax hpoly.1
          exact ⟨y, (memF x y).mpr ⟨_, hy, by dsimp only; omega, by simp⟩⟩
        · obtain ⟨y, hy⟩ := polyomino_col_nonempty hpoly
            (show xMin H hpoly.1 ≤ x by omega) (show x ≤ xMax H hpoly.1 by omega)
          exact ⟨y, mem_union_right _ hy⟩
    · rcases mem_Icc.mp hy with ⟨hy1, hy2⟩
      have hy1' : yMin H hpoly.1 - 1 ≤ y := hF_box.2.2.1 ▸ hy1
      have hy2' : y ≤ yMax H hpoly.1 + 1 := hF_box.2.2.2 ▸ hy2
      by_cases hyb : y = yMin H hpoly.1 - 1
      · obtain ⟨x, hx⟩ := exists_yMin hpoly.1
        exact ⟨x, (memF x y).mpr ⟨_, hx, by simp, by dsimp only; omega⟩⟩
      · by_cases hyt : y = yMax H hpoly.1 + 1
        · obtain ⟨x, hx⟩ := exists_yMax hpoly.1
          exact ⟨x, (memF x y).mpr ⟨_, hx, by simp, by dsimp only; omega⟩⟩
        · obtain ⟨x, hx⟩ := polyomino_row_nonempty hpoly
            (show yMin H hpoly.1 ≤ y by omega) (show y ≤ yMax H hpoly.1 by omega)
          exact ⟨x, mem_union_right _ hx⟩
  have hperH := (polyomino_perimeter_eq_iff hpoly).mpr hoc
  have hc8_card : (corona8 H).card = 2 * (xSpan H + ySpan H) + 4 := by omega
  have hc4_card := orthConvex_corona4_card hpoly hoc
  have hD_card : (corona8 H \ corona4 H).card = 4 + concaveCount H := by
    rw [card_sdiff_of_subset (corona4_subset_corona8 H)]; omega
  exact ⟨hc8_card, hD_card, hdeg2, hD_indep⟩

private lemma forest_numComponents4 {S : Finset (ℤ × ℤ)}
    (hacyc : ∀ C ∈ components4 S, IsTreePolyomino C) :
    2 * numComponents4 S + (directedInternal S).card = 2 * S.card := by
  classical
  let rel : (ℤ × ℤ) → (ℤ × ℤ) → Prop := fun u v => u ∈ S ∧ v ∈ S ∧ Adj4 u v
  let compOf : (ℤ × ℤ) → Finset (ℤ × ℤ) := fun p =>
    @Finset.filter (ℤ × ℤ) (fun q => Relation.ReflTransGen rel p q)
      (fun _ => Classical.propDecidable _) S
  have mem_comp : ∀ p q, q ∈ compOf p ↔ q ∈ S ∧ Relation.ReflTransGen rel p q := fun p q =>
    @mem_filter _ _ (fun _ => Classical.propDecidable _) S q
  have comp_eq : ∀ {p q}, p ∈ S → q ∈ compOf p → compOf q = compOf p := by
    intro p q hp hq
    rcases (mem_comp p q).mp hq with ⟨_, hpq⟩
    ext z
    rw [mem_comp, mem_comp]; exact and_congr_right fun _ =>
      ⟨fun hqz => hpq.trans hqz, fun hpz => (walk4_symm hpq).trans hpz⟩
  have hdisj : (components4 S : Set (Finset (ℤ × ℤ))).PairwiseDisjoint id := by
    intro C₁ h₁ C₂ h₂ hne
    simp only [components4, mem_coe, mem_image] at h₁ h₂; rcases h₁ with ⟨p₁, hp₁, rfl⟩
    rcases h₂ with ⟨p₂, hp₂, rfl⟩
    refine disjoint_left.mpr fun z hz₁ hz₂ => ?_
    apply hne
    change compOf p₁ = compOf p₂
    rw [← comp_eq hp₁ hz₁, ← comp_eq hp₂ hz₂]
  have hunion : (components4 S).biUnion id = S := by
    ext z
    simp only [mem_biUnion, id_eq, components4, mem_image]
    exact ⟨fun ⟨_, ⟨p, _, rfl⟩, hz⟩ => ((mem_comp p z).mp hz).1,
      fun hz => ⟨compOf z, ⟨z, hz, rfl⟩, (mem_comp z z).mpr ⟨hz, Relation.ReflTransGen.refl⟩⟩⟩
  have hcardS : S.card = ∑ C ∈ components4 S, C.card := by
    conv_lhs => rw [← hunion]
    exact card_biUnion hdisj
  have hintS : (directedInternal S).card = ∑ C ∈ components4 S, (directedInternal C).card := by
    have heq : directedInternal S = (components4 S).biUnion directedInternal := by
      ext ⟨u, v⟩
      simp only [mem_biUnion, mem_directedInternal, components4, mem_image]; constructor
      · rintro ⟨hu, hv, huv⟩
        refine ⟨compOf u, ⟨u, hu, rfl⟩, (mem_comp u u).mpr ⟨hu, Relation.ReflTransGen.refl⟩,
          (mem_comp u v).mpr ⟨hv, Relation.ReflTransGen.single ⟨hu, hv, huv⟩⟩, huv⟩
      · rintro ⟨_, ⟨p, _, rfl⟩, hu, hv, huv⟩
        exact ⟨((mem_comp p u).mp hu).1, ((mem_comp p v).mp hv).1, huv⟩
    rw [heq, card_biUnion]
    intro C₁ h₁ C₂ h₂ hne
    refine disjoint_left.mpr ?_
    rintro ⟨u, v⟩ he₁ he₂
    exact disjoint_left.mp (hdisj h₁ h₂ hne)
      (mem_directedInternal.mp he₁).1 (mem_directedInternal.mp he₂).1
  have hsum : ∑ C ∈ components4 S, ((directedInternal C).card + 2) =
      ∑ C ∈ components4 S, (2 * C.card) :=
    sum_congr rfl fun C hC => (hacyc C hC).2
  rw [sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum] at hsum; unfold numComponents4; omega

private lemma orthConvex_numComponents4_corona4 {H : Finset (ℤ × ℤ)}
    (hpoly : IsPolyomino H) (hoc : IsOrthogonallyConvex H) :
    numComponents4 (corona4 H) = 4 + concaveCount H := by
  rcases orthogonallyConvex_corona8_structure hpoly hoc with ⟨hc8, hD, hdeg2, hDind⟩
  let D := corona8 H \ corona4 H
  have htree : ∀ C ∈ components4 (corona4 H), IsTreePolyomino C := by
    intro C hC
    simp only [components4, mem_image] at hC; rcases hC with ⟨p₀, hp₀, rfl⟩
    let rel : (ℤ × ℤ) → (ℤ × ℤ) → Prop :=
      fun u v => u ∈ corona4 H ∧ v ∈ corona4 H ∧ Adj4 u v
    let C : Finset (ℤ × ℤ) :=
      @Finset.filter (ℤ × ℤ) (fun q => Relation.ReflTransGen rel p₀ q)
        (fun _ => Classical.propDecidable _) (corona4 H)
    have memC : ∀ q, q ∈ C ↔ q ∈ corona4 H ∧ Relation.ReflTransGen rel p₀ q := fun q =>
      @mem_filter _ _ (fun _ => Classical.propDecidable _) (corona4 H) q
    have hp₀C : p₀ ∈ C := (memC p₀).mpr ⟨hp₀, Relation.ReflTransGen.refl⟩
    have hCpoly : IsPolyomino C := by
      refine ⟨⟨p₀, hp₀C⟩, isFourConnected_of_root hp₀C fun q hq => ?_⟩
      have hw := ((memC q).mp hq).2
      induction hw with
      | refl => exact Relation.ReflTransGen.refl
      | @tail b c hpb hbc ih =>
        exact (ih ((memC b).mpr ⟨hbc.1, hpb⟩)).tail ⟨(memC b).mpr ⟨hbc.1, hpb⟩,
          (memC c).mpr ⟨hbc.2.1, hpb.tail hbc⟩, hbc.2.2⟩
    have hge := polyomino_internal_ge hCpoly
    have hdeg_le : ∀ v ∈ C, deg4In C v ≤ 2 := by
      intro v hv
      have hsub : C ⊆ corona8 H := fun q hq => corona4_subset_corona8 H ((memC q).mp hq).1
      rw [← hdeg2 v (hsub hv)]; exact card_le_card fun q hq => by
        simp only [mem_filter] at hq ⊢; exact ⟨hq.1, hsub hq.2⟩
    let xm := xMin C hCpoly.1
    let Ys := (C.filter fun q => q.1 = xm).image Prod.snd
    have hYne : Ys.Nonempty := by
      obtain ⟨y, hy⟩ := exists_xMin hCpoly.1
      exact ⟨y, mem_image.mpr ⟨(xm, y), mem_filter.mpr ⟨hy, rfl⟩, rfl⟩⟩
    let ym := Ys.max' hYne
    have htopC : (xm, ym) ∈ C := by
      obtain ⟨⟨a, b⟩, hab, rfl⟩ := mem_image.mp (max'_mem Ys hYne)
      simp only [mem_filter] at hab; rw [← hab.2]; exact hab.1
    have hW_notC : (xm - 1, ym) ∉ C := fun h => by
      have := mem_xMin_le hCpoly.1 h; omega
    have hN_notC : (xm, ym + 1) ∉ C := fun h => by
      have := Finset.le_max' Ys (ym + 1)
        (mem_image.mpr ⟨(xm, ym + 1), mem_filter.mpr ⟨h, rfl⟩, rfl⟩)
      omega
    have hex_lt2 : ∃ v ∈ C, deg4In C v < 2 := by
      by_cases hlt : deg4In C (xm, ym) < 2
      · exact ⟨(xm, ym), htopC, hlt⟩
      · have hEq2 : deg4In C (xm, ym) = 2 := by have := hdeg_le _ htopC; omega
        have hsub_es : (neighbors4 (xm, ym)).filter (· ∈ C) ⊆ {(xm + 1, ym), (xm, ym - 1)} := by
          intro q hq
          simp only [mem_filter, neighbors4, mem_insert, mem_singleton] at hq ⊢
          rcases hq with ⟨rfl | rfl | rfl | rfl, hqC⟩
          · exact Or.inl rfl
          · exact absurd hqC hW_notC
          · exact absurd hqC hN_notC
          · exact Or.inr rfl
        have hEq_es := eq_of_subset_of_card_le hsub_es (by
          rw [card_pair (by intro h; injection h; omega)]; exact hEq2.ge)
        have hEC : (xm + 1, ym) ∈ C :=
          (mem_filter.mp (hEq_es ▸ mem_insert_self _ _)).2
        have hSC : (xm, ym - 1) ∈ C := (mem_filter.mp
          (hEq_es ▸ mem_insert_of_mem (mem_singleton_self _))).2
        have no3 : ∀ q : ℤ × ℤ, q ∈ corona8 H → q ≠ (xm + 1, ym) → q ≠ (xm, ym - 1) →
            Adj4 (xm, ym) q → False := by
          intro q hq h1 h2 hadj
          have hsub3 : ({q, (xm + 1, ym), (xm, ym - 1)} : Finset (ℤ × ℤ)) ⊆
              (neighbors4 (xm, ym)).filter (· ∈ corona8 H) := by
            intro z hz
            simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl | rfl
            · exact mem_filter.mpr ⟨mem_neighbors4.mpr hadj, hq⟩
            · exact mem_filter.mpr ⟨mem_neighbors4.mpr (adj4_cases.mpr (Or.inl rfl)),
                corona4_subset_corona8 H ((memC _).mp hEC).1⟩
            · exact mem_filter.mpr
                ⟨mem_neighbors4.mpr (adj4_cases.mpr (Or.inr (Or.inr (Or.inr rfl)))),
                  corona4_subset_corona8 H ((memC _).mp hSC).1⟩
          have hc3 : ({q, (xm + 1, ym), (xm, ym - 1)} : Finset (ℤ × ℤ)).card = 3 := by
            rw [card_insert_of_notMem, card_pair]
            · intro h; injection h; omega
            · simp [h1, h2]
          have hle3 := card_le_card hsub3
          rw [hc3] at hle3
          have hd2 := hdeg2 (xm, ym) (corona4_subset_corona8 H ((memC _).mp htopC).1)
          change ((neighbors4 (xm, ym)).filter (· ∈ corona8 H)).card = 2 at hd2; omega
        have hWH : (xm - 1, ym) ∈ H := by
          by_contra hnW
          rcases mem_corona4.mp ((memC (xm, ym)).mp htopC).1 with ⟨_, u, hu, hadj⟩
          rcases adj4_cases.mp (adj4_symm hadj) with rfl | rfl | rfl | rfl
          · exact (mem_corona4.mp ((memC _).mp hEC).1).1 hu
          · exact hnW hu
          · exact no3 (xm - 1, ym) (mem_corona8.mpr ⟨hnW, (xm, ym + 1), hu, by simp [Adj8]⟩)
              (by intro h; injection h; omega) (by intro h; injection h; omega)
              (adj4_cases.mpr (Or.inr (Or.inl rfl)))
          · exact (mem_corona4.mp ((memC _).mp hSC).1).1 hu
        have hNH : (xm, ym + 1) ∈ H := by
          by_contra hnN
          exact no3 (xm, ym + 1) (mem_corona8.mpr ⟨hnN, (xm - 1, ym), hWH, by simp [Adj8]⟩)
            (by intro h; injection h; omega) (by intro h; injection h; omega)
            (adj4_cases.mpr (Or.inr (Or.inr (Or.inl rfl))))
        have hcol_notH : ∀ z : ℤ, z ≤ ym → (xm, z) ∉ H := fun z hz hzH =>
          (mem_corona4.mp ((memC _).mp htopC).1).1
            (hoc.1 xm z (ym + 1) ym hzH hNH hz (by omega))
        let Wcol := (H.filter fun q => q.1 = xm - 1).image Prod.snd
        have hWne : Wcol.Nonempty :=
          ⟨ym, mem_image.mpr ⟨(xm - 1, ym), mem_filter.mpr ⟨hWH, rfl⟩, rfl⟩⟩
        let yb := Wcol.min' hWne
        have hyb_le : yb ≤ ym := min'_le Wcol ym
          (mem_image.mpr ⟨(xm - 1, ym), mem_filter.mpr ⟨hWH, rfl⟩, rfl⟩)
        have hyb_H : (xm - 1, yb) ∈ H := by
          obtain ⟨⟨a, b⟩, hab, rfl⟩ := mem_image.mp (min'_mem Wcol hWne)
          simp only [mem_filter] at hab; rw [← hab.2]; exact hab.1
        have hyb_min : (xm - 1, yb - 1) ∉ H := fun h => by
          have := min'_le Wcol (yb - 1)
            (mem_image.mpr ⟨(xm - 1, yb - 1), mem_filter.mpr ⟨h, rfl⟩, rfl⟩)
          omega
        have hseg_c4 : ∀ z : ℤ, yb ≤ z → z ≤ ym → (xm, z) ∈ corona4 H := fun z hz1 hz2 =>
          mem_corona4.mpr ⟨hcol_notH z hz2, (xm - 1, z), hoc.1 (xm - 1) yb ym z hyb_H hWH hz1 hz2,
              adj4_cases.mpr (Or.inl (by apply Prod.ext <;> simp))⟩
        have hyb_C : (xm, yb) ∈ C := by
          refine (memC (xm, yb)).mpr ⟨hseg_c4 yb le_rfl hyb_le, ((memC _).mp htopC).2.trans ?_⟩
          exact walk4_symm (walk4_vert hyb_le hseg_c4)
        have hdn_notC : (xm, yb - 1) ∉ C := by
          intro hdn
          rcases mem_corona4.mp ((memC _).mp hdn).1 with ⟨_, u, hu, hadj⟩
          rcases adj4_cases.mp (adj4_symm hadj) with rfl | rfl | rfl | rfl
          · obtain ⟨z₁, hz₁L, hz₁R⟩ := polyomino_adj_col_bridge hpoly hNH hu (x := xm) le_rfl le_rfl
            have hz₁gt : ym < z₁ := by
              by_contra hle; exact hcol_notH z₁ (by omega) hz₁L
            exact (mem_corona4.mp ((memC _).mp hEC).1).1
              (hoc.1 (xm + 1) (yb - 1) z₁ ym hu hz₁R (by omega) (by omega))
          · exact hyb_min hu
          · exact hcol_notH yb hyb_le (by convert hu using 2; ring1)
          · exact hcol_notH (yb - 2) (by omega) (by convert hu using 2; ring1)
        have hdn_c8 : (xm, yb - 1) ∈ corona8 H :=
          mem_corona8.mpr ⟨hcol_notH (yb - 1) (by omega), (xm - 1, yb), hyb_H, by simp [Adj8]⟩
        refine ⟨(xm, yb), hyb_C, ?_⟩
        rw [← hdeg2 (xm, yb) (corona4_subset_corona8 H ((memC _).mp hyb_C).1)]; refine card_lt_card
          (Finset.ssubset_iff_subset_ne.mpr ⟨fun q hq => ?_, fun hEq => ?_⟩)
        · simp only [mem_filter] at hq ⊢
          exact ⟨hq.1, corona4_subset_corona8 H ((memC _).mp hq.2).1⟩
        · have hin : (xm, yb - 1) ∈ (neighbors4 (xm, yb)).filter (· ∈ corona8 H) :=
            mem_filter.mpr
              ⟨mem_neighbors4.mpr (adj4_cases.mpr (Or.inr (Or.inr (Or.inr rfl)))), hdn_c8⟩
          rw [← hEq] at hin
          exact hdn_notC (mem_filter.mp hin).2
    have hint_eq : (directedInternal C).card = ∑ v ∈ C, deg4In C v := by
      unfold deg4In; have heq : directedInternal C =
          C.biUnion fun v => ((neighbors4 v).filter (· ∈ C)).image fun u => (v, u) := by
        ext ⟨u, v⟩
        simp only [mem_directedInternal, mem_biUnion, mem_image, mem_filter,
          mem_neighbors4, Prod.mk.injEq]
        exact ⟨fun ⟨hu, hv, huv⟩ => ⟨u, hu, v, ⟨huv, hv⟩, rfl, rfl⟩,
          fun ⟨_, hu, _, ⟨huv, hv⟩, rfl, rfl⟩ => ⟨hu, hv, huv⟩⟩
      rw [heq, card_biUnion]
      · refine sum_congr rfl fun v _ =>
          card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).2
      · intro v₁ _ v₂ _ hne
        refine disjoint_left.mpr fun e he₁ he₂ => ?_
        simp only [mem_image] at he₁ he₂; rcases he₁ with ⟨_, _, rfl⟩
        rcases he₂ with ⟨_, _, h⟩
        exact hne (Prod.mk.inj h).1.symm
    rcases hex_lt2 with ⟨v₀, hv₀, hlt⟩
    have hsum_lt : ∑ v ∈ C, deg4In C v < ∑ _v ∈ C, 2 :=
      sum_lt_sum (fun v hv => hdeg_le v hv) ⟨v₀, hv₀, hlt⟩
    rw [sum_const, smul_eq_mul, mul_comm, ← hint_eq] at hsum_lt
    rcases directedInternal_even C with ⟨m, hm⟩
    refine ⟨hCpoly, ?_⟩; change (directedInternal C).card + 2 = 2 * C.card; omega
  have hint_split :
      (directedInternal (corona8 H)).card = (directedInternal (corona4 H)).card + 4 * D.card := by
    let E1 := (directedInternal (corona8 H)).filter fun e => e.1 ∈ D
    let E2 := (directedInternal (corona8 H)).filter fun e => e.2 ∈ D
    have hpart : directedInternal (corona8 H) = directedInternal (corona4 H) ∪ (E1 ∪ E2) := by
      ext ⟨u, v⟩
      simp only [E1, E2, D, mem_union, mem_filter, mem_directedInternal, mem_sdiff]; constructor
      · rintro ⟨hu, hv, huv⟩
        by_cases hu4 : u ∈ corona4 H
        · by_cases hv4 : v ∈ corona4 H
          · exact Or.inl ⟨hu4, hv4, huv⟩
          · exact Or.inr (Or.inr ⟨⟨hu, hv, huv⟩, hv, hv4⟩)
        · exact Or.inr (Or.inl ⟨⟨hu, hv, huv⟩, hu, hu4⟩)
      · rintro (⟨hu4, hv4, huv⟩ | ⟨h, _⟩ | ⟨h, _⟩)
        · exact ⟨corona4_subset_corona8 H hu4, corona4_subset_corona8 H hv4, huv⟩
        · exact h
        · exact h
    have hd1 : Disjoint (directedInternal (corona4 H)) (E1 ∪ E2) := by
      refine disjoint_left.mpr ?_
      rintro ⟨u, v⟩ hc hE
      simp only [E1, E2, D, mem_directedInternal, mem_union, mem_filter, mem_sdiff] at hc hE
      rcases hE with ⟨_, _, hnu⟩ | ⟨_, _, hnv⟩
      · exact hnu hc.1
      · exact hnv hc.2.1
    have hd2 : Disjoint E1 E2 := by
      refine disjoint_left.mpr ?_
      rintro ⟨u, v⟩ h1 h2
      simp only [E1, E2, mem_filter, mem_directedInternal] at h1 h2
      exact hDind u h1.2 v h2.2 h1.1.2.2
    have hE1 : E1.card = 2 * D.card := by
      have heq : E1 = D.biUnion fun u =>
          ((neighbors4 u).filter (· ∈ corona8 H)).image fun v => (u, v) := by
        ext ⟨u, v⟩
        simp only [E1, mem_filter, mem_directedInternal, mem_biUnion,
          mem_image, mem_neighbors4, Prod.mk.injEq]
        exact ⟨fun ⟨⟨_, hv, huv⟩, huD⟩ => ⟨u, huD, v, ⟨huv, hv⟩, rfl, rfl⟩,
          fun ⟨_, huD, _, ⟨huv, hv⟩, rfl, rfl⟩ => ⟨⟨(mem_sdiff.mp huD).1, hv, huv⟩, huD⟩⟩
      rw [heq, card_biUnion]
      · have hc : ∀ u ∈ D, (((neighbors4 u).filter (· ∈ corona8 H)).image fun v => (u, v)).card =
            2 := fun u hu => by
          rw [card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).2]
          exact hdeg2 u (mem_sdiff.mp hu).1
        rw [sum_congr rfl hc, sum_const, smul_eq_mul, mul_comm]
      · intro u₁ _ u₂ _ hne
        refine disjoint_left.mpr fun e he₁ he₂ => ?_
        simp only [mem_image] at he₁ he₂; rcases he₁ with ⟨_, _, rfl⟩
        rcases he₂ with ⟨_, _, h⟩
        exact hne (Prod.mk.inj h).1.symm
    have hE2 : E2.card = E1.card := by
      have heq : E2 = E1.image Prod.swap := by
        ext ⟨u, v⟩
        simp only [E1, E2, mem_image, mem_filter, mem_directedInternal, Prod.swap, Prod.mk.injEq]
        exact ⟨fun ⟨⟨hu, hv, huv⟩, hvD⟩ => ⟨(v, u), ⟨⟨hv, hu, adj4_symm huv⟩, hvD⟩, rfl, rfl⟩,
          fun ⟨⟨a, b⟩, ⟨⟨ha, hb, hab⟩, haD⟩, h1, h2⟩ => h1 ▸ h2 ▸ ⟨⟨hb, ha, adj4_symm hab⟩, haD⟩⟩
      rw [heq, card_image_of_injective _ Prod.swap_injective]
    rw [hpart, card_union_of_disjoint hd1, card_union_of_disjoint hd2, hE2, hE1]; ring1
  have hint_c8 : (directedInternal (corona8 H)).card = 2 * (corona8 H).card := by
    have heq : directedInternal (corona8 H) =
        (corona8 H).biUnion fun u =>
          ((neighbors4 u).filter (· ∈ corona8 H)).image fun v => (u, v) := by
      ext ⟨u, v⟩
      simp only [mem_directedInternal, mem_biUnion, mem_image, mem_filter,
        mem_neighbors4, Prod.mk.injEq]
      exact ⟨fun ⟨hu, hv, huv⟩ => ⟨u, hu, v, ⟨huv, hv⟩, rfl, rfl⟩,
        fun ⟨_, hu, _, ⟨huv, hv⟩, rfl, rfl⟩ => ⟨hu, hv, huv⟩⟩
    rw [heq, card_biUnion]
    · have hc : ∀ u ∈ corona8 H,
          (((neighbors4 u).filter (· ∈ corona8 H)).image fun v => (u, v)).card = 2 := fun u hu => by
        rw [card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).2]; exact hdeg2 u hu
      rw [sum_congr rfl hc, sum_const, smul_eq_mul, mul_comm]
    · intro u₁ _ u₂ _ hne
      refine disjoint_left.mpr fun e he₁ he₂ => ?_
      simp only [mem_image] at he₁ he₂; rcases he₁ with ⟨_, _, rfl⟩
      rcases he₂ with ⟨_, _, h⟩
      exact hne (Prod.mk.inj h).1.symm
  have hforest := forest_numComponents4 htree
  have hc4 := orthConvex_corona4_card hpoly hoc
  change D.card = 4 + concaveCount H at hD
  omega

/-- **Main Theorem 2b (Exact Corona-Bridge Cancellation Law)**: for every `n ≥ 1` and every extremal
polyomino-hole pair `(P, H)` with `|H| = n` and `|P| = minEnclosingSize n`, the `4`-corona
`corona4 H ⊆ P` has only degree-`1` and degree-`2` contacts with `H`, satisfies
`(corona4 H).card + concaveCount H = 2 * ⌈2 * √n⌉₊`, breaks into exactly
`4 + concaveCount H` connected components, and requires exactly
`(P \ corona4 H).card = 3 + concaveCount H` bridge cells (so concave-corner losses in `corona4 H`
and extra bridge cells cancel identically, with `concaveCount H = 0` iff `H` is a rectangle). -/
theorem extremal_corona_bridge_law {P H : Finset (ℤ × ℤ)} {n : ℕ}
    (hn : 1 ≤ n) (hP : IsPolyomino P) (hH : IsHole P H) (hcard : H.card = n)
    (hext : P.card = minEnclosingSize n) :
    corona4 H ⊆ P ∧
      (∀ v ∈ corona4 H, deg4In H v = 1 ∨ deg4In H v = 2) ∧
      (corona4 H).card + concaveCount H = 2 * ⌈2 * Real.sqrt (n : ℝ)⌉₊ ∧
      (P \ corona4 H).card = 3 + concaveCount H ∧
      numComponents4 (corona4 H) = 4 + concaveCount H ∧
      (concaveCount H = 0 ↔ H.card = xSpan H * ySpan H) := by
  rcases (extremal_enclosing_iff hn hP hH hcard).mp hext with ⟨_, _, hocH, _, hsp, _, _⟩
  have hsub := corona4_subset_of_hole hH
  have hc4 := orthConvex_corona4_card hH.2.1 hocH
  rw [hsp] at hc4; have hPcard : P.card = 2 * ⌈2 * Real.sqrt (n : ℝ)⌉₊ + 3 :=
    hext.trans (minEnclosingSize_eq_and_odd n hn).1
  have hbr : (P \ corona4 H).card = 3 + concaveCount H := by
    rw [card_sdiff_of_subset hsub]; omega
  exact ⟨hsub, fun _ hv => orthConvex_corona4_deg hocH hv, hc4, hbr,
    orthConvex_numComponents4_corona4 hH.2.1 hocH,
    orthConvex_concaveCount_zero_iff hH.2.1 hocH⟩

/-- **Main Theorem 2c (Three-Bridge Classification, Refutation of Universal Three-Bridge Heuristic
at All Primes `p ≥ 5`, and Unbounded Extremal Bridge Counts)**:
1. An extremal polyomino for hole size `n ≥ 1` has `3` bridge cells (equivalently `4` corona
   components) if and only if `n` factors as `w * l` with `w + l = ⌈2 * √n⌉₊`.
2. For every prime `p ≥ 5` (including `p = 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47`), no
   extremal polyomino has `3` bridge cells; the least extremal bridge count is exactly `4` (with
   `5` corona components).
3. The extremal bridge count is unbounded: for every `K : ℕ`, there exist `n ≥ 1` and an extremal
   pair `(P, H)` with `|H| = n`, `|P| = minEnclosingSize n`, `(P \ corona4 H).card = 3 + K`, and
   `numComponents4 (corona4 H) = 4 + K`. -/
theorem three_bridge_classification_and_spectrum :
    (∀ n : ℕ, 1 ≤ n →
      ((∃ P H : Finset (ℤ × ℤ), IsPolyomino P ∧ IsHole P H ∧ H.card = n ∧
          P.card = minEnclosingSize n ∧ (P \ corona4 H).card = 3) ↔
        ∃ w l : ℕ, w * l = n ∧ w + l = ⌈2 * Real.sqrt (n : ℝ)⌉₊)) ∧
      (∀ p : ℕ, Nat.Prime p → 5 ≤ p →
        IsLeast
          {b : ℕ | ∃ P H : Finset (ℤ × ℤ), IsPolyomino P ∧ IsHole P H ∧ H.card = p ∧
            P.card = minEnclosingSize p ∧ (P \ corona4 H).card = b} 4) ∧
      (∀ K : ℕ, ∃ (n : ℕ) (P H : Finset (ℤ × ℤ)),
        1 ≤ n ∧ IsPolyomino P ∧ IsHole P H ∧ H.card = n ∧ P.card = minEnclosingSize n ∧
          (P \ corona4 H).card = 3 + K ∧ numComponents4 (corona4 H) = 4 + K) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    constructor
    · rintro ⟨P, H, hP, hH, hcard, hext, hbr⟩
      rcases extremal_corona_bridge_law hn hP hH hcard hext with ⟨_, _, _, hbr', _, h0⟩
      rcases (extremal_enclosing_iff hn hP hH hcard).mp hext with ⟨_, _, _, _, hsp, _, _⟩
      have hc0 : concaveCount H = 0 := by omega
      exact ⟨xSpan H, ySpan H, (h0.mp hc0).symm.trans hcard, hsp⟩
    · rintro ⟨w, l, hwl, hsum⟩
      have hw : 1 ≤ w := Nat.pos_of_ne_zero fun h => by rw [h, zero_mul] at hwl; omega
      have hl : 1 ≤ l := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hwl; omega
      rcases quasiFrame_spec hl hw le_rfl (fun _ => rfl) with ⟨hP, hH, hcH, hcP, _⟩
      have hcH' : (quasiHole w l w).card = n := by
        rw [hcH]; have : w * (l - 1) + w = w * l := by
          rcases Nat.exists_eq_succ_of_ne_zero (show l ≠ 0 by omega) with ⟨l', hl'⟩
          rw [hl']; simp [Nat.mul_succ]
        omega
      have hext : (quasiFrame w l w).card = minEnclosingSize n := by
        rw [hcP, hsum, (minEnclosingSize_eq_and_odd n hn).1]
      rcases extremal_corona_bridge_law hn hP hH hcH' hext with ⟨_, _, _, hbr, _, h0⟩
      have hrect : quasiHole w l w = Ico (0 : ℤ) w ×ˢ Ico (0 : ℤ) l := by
        ext ⟨x, y⟩
        rw [mem_quasiHole]; simp only [mem_product, mem_Ico]; omega
      have hc0 : concaveCount (quasiHole w l w) = 0 := by
        unfold concaveCount; rw [card_eq_zero, filter_eq_empty_iff]
        intro ⟨x, y⟩ hv hd2
        have hnH := (mem_corona4.mp hv).1
        obtain ⟨u₁, hu₁, u₂, hu₂, hne⟩ :=
          one_lt_card.mp (show 1 < deg4In (quasiHole w l w) (x, y) by omega)
        simp only [hrect, mem_filter, mem_neighbors4, adj4_cases, mem_product,
          mem_Ico] at hu₁ hu₂ hnH
        rcases hu₁ with ⟨rfl | rfl | rfl | rfl, h1⟩ <;>
          rcases hu₂ with ⟨rfl | rfl | rfl | rfl, h2⟩ <;>
              first | exact (hne rfl).elim | (dsimp only at h1 h2; omega)
      exact ⟨quasiFrame w l w, quasiHole w l w, hP, hH, hcH', hext, by omega⟩
  · intro p hp hp5
    have hp1 : 1 ≤ p := by omega
    have hno_rect : ¬ ∃ w l : ℕ, w * l = p ∧ w + l = ⌈2 * Real.sqrt (p : ℝ)⌉₊ := by
      rintro ⟨w, l, hwl, hsum⟩
      have hsp : sNat p = w + l := hsum.symm
      rcases (ceil_two_sqrt_eq_iff hp1).mp hsp with ⟨_, hlo, _⟩
      rcases hp.eq_one_or_self_of_dvd w ⟨l, hwl.symm⟩ with hw1 | hwp
      · rw [hw1, one_mul] at hwl; rw [hw1, hwl, Nat.add_sub_cancel_left] at hlo
        have h5 := Nat.mul_le_mul_right p (show 5 ≤ p by omega); rw [← sq] at h5; omega
      · have hl1 : l = 1 := by
          rw [hwp] at hwl; exact Nat.eq_of_mul_eq_mul_left (by omega) (hwl.trans (mul_one p).symm)
        rw [hwp, hl1, add_tsub_cancel_right] at hlo
        have h5 := Nat.mul_le_mul_right p (show 5 ≤ p by omega); rw [← sq] at h5; omega
    refine ⟨?_, ?_⟩
    · rcases quasiSquare_params hp1 with ⟨_, hwl, hl1, _, _, hlo, hhi⟩
      set s := sNat p; set w := (s + 1) / 2; set l := s / 2; set r := p - w * (l - 1)
      have hrw : r < w := by
        have hmul : w * (l - 1) + w = w * l := by
          rcases Nat.exists_eq_succ_of_ne_zero (show l ≠ 0 by omega) with ⟨l', hl'⟩
          rw [hl']; simp [Nat.mul_succ]
        by_contra hge
        have : w * l = p := by omega
        exact hno_rect ⟨w, l, this, hwl⟩
      have hl2 : 2 ≤ l := by
        by_contra hlt
        have hl_eq : l = 1 := by omega
        have : s ≤ 3 := by omega
        have := ceil_two_sqrt_le_iff.mp (show sNat p ≤ 3 by omega)
        omega
      rcases exists_quasiFrame p hp1 with ⟨hP, hH, hcH, hcP, _⟩
      have hext : (quasiFrame w l r).card = minEnclosingSize p := by
        rw [hcP, (minEnclosingSize_eq_and_odd p hp1).1]; rfl
      rcases extremal_corona_bridge_law hp1 hP hH hcH hext with ⟨_, _, _, hbr, _, _⟩
      have hconc1 : concaveCount (quasiHole w l r) = 1 := by
        have hfilt : (corona4 (quasiHole w l r)).filter
            (fun v => deg4In (quasiHole w l r) v = 2) = {((r : ℤ), ((l - 1 : ℕ) : ℤ))} := by
          ext ⟨x, y⟩
          simp only [mem_filter, mem_singleton, Prod.mk.injEq]; constructor
          · rintro ⟨hv, hd2⟩
            have hnH := (mem_corona4.mp hv).1
            obtain ⟨u₁, hu₁, u₂, hu₂, hne⟩ :=
              one_lt_card.mp (show 1 < deg4In (quasiHole w l r) (x, y) by omega)
            have hls : ((l - 1 : ℕ) : ℤ) = (l : ℤ) - 1 := by omega
            have h1r : (1 : ℤ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
            have hrwi : (r : ℤ) < w := by exact_mod_cast hrw
            have h2l : (2 : ℤ) ≤ l := by exact_mod_cast hl2
            simp only [mem_filter, mem_neighbors4, adj4_cases, mem_quasiHole, hls]
              at hu₁ hu₂ hnH ⊢
            clear_value r w l s
            rcases hu₁ with ⟨rfl | rfl | rfl | rfl, h1⟩ <;>
              rcases hu₂ with ⟨rfl | rfl | rfl | rfl, h2⟩ <;>
              first | exact (hne rfl).elim | (
                dsimp only at h1 h2
                by_cases hy : y = (l : ℤ) - 1
                · by_cases hx : x = r
                  · exact ⟨hx, hy⟩
                  · exfalso; refine hnH (Or.inr ?_)
                    rcases h1 with _ | _ <;> rcases h2 with _ | _ <;> omega
                · exfalso; refine hnH (Or.inl ?_)
                  rcases h1 with _ | _ <;> rcases h2 with _ | _ <;> omega)
          · rintro ⟨rfl, rfl⟩
            have hnH : ((r : ℤ), ((l - 1 : ℕ) : ℤ)) ∉ quasiHole w l r := by
              rw [mem_quasiHole]; simp only; omega
            have hL : ((r : ℤ) - 1, ((l - 1 : ℕ) : ℤ)) ∈ quasiHole w l r := by
              rw [mem_quasiHole]; exact Or.inr ⟨by dsimp only; omega, by dsimp only; omega, rfl⟩
            have hB : ((r : ℤ), ((l - 1 : ℕ) : ℤ) - 1) ∈ quasiHole w l r := by
              rw [mem_quasiHole]; left; simp only; omega
            have hv : ((r : ℤ), ((l - 1 : ℕ) : ℤ)) ∈ corona4 (quasiHole w l r) :=
              mem_corona4.mpr ⟨hnH, _, hL, adj4_cases.mpr (Or.inl (by apply Prod.ext <;> simp))⟩
            refine ⟨hv, ?_⟩
            have hge2 : 2 ≤ deg4In (quasiHole w l r) ((r : ℤ), ((l - 1 : ℕ) : ℤ)) :=
              one_lt_card.mpr
                ⟨_, mem_filter.mpr
                    ⟨mem_neighbors4.mpr (adj4_cases.mpr (Or.inr (Or.inl rfl))), hL⟩,
                 _, mem_filter.mpr
                    ⟨mem_neighbors4.mpr (adj4_cases.mpr (Or.inr (Or.inr (Or.inr rfl)))), hB⟩,
                 by intro h; injection h; omega⟩
            rcases orthConvex_corona4_deg (quasiHole_orthConvex hrw.le) hv with h1 | h2 <;> omega
        unfold concaveCount; rw [hfilt, card_singleton]
      exact ⟨quasiFrame w l r, quasiHole w l r, hP, hH, hcH, hext, by rw [hbr, hconc1]⟩
    · rintro b ⟨P, H, hP, hH, hcard, hext, rfl⟩
      rcases extremal_corona_bridge_law hp1 hP hH hcard hext with ⟨_, _, _, hbr, _, _⟩
      by_contra hlt
      have hb3 : (P \ corona4 H).card = 3 := by omega
      have hex : ∃ P H, IsPolyomino P ∧ IsHole P H ∧ H.card = p ∧
          P.card = minEnclosingSize p ∧ (P \ corona4 H).card = 3 :=
        ⟨P, H, hP, hH, hcard, hext, hb3⟩
      rcases extremal_corona_bridge_law hp1 hP hH hcard hext with ⟨_, _, _, _, _, h0⟩
      rcases (extremal_enclosing_iff hp1 hP hH hcard).mp hext with ⟨_, _, _, _, hsp, _, _⟩
      have _ := hex
      exact hno_rect ⟨xSpan H, ySpan H, (h0.mp (by omega)).symm.trans hcard, hsp⟩
  · intro K
    let t := K * (K + 1) / 2
    let m : ℕ := t + 1
    have h2t : 2 * t = K * (K + 1) := by
      rcases Nat.even_mul_succ_self K with ⟨r, hr⟩
      have : t = r := by dsimp [t]; omega
      omega
    have hKm : K ≤ m - 1 := by
      have : K ≤ t := by
        rcases eq_or_ne K 0 with rfl | _
        · omega
        · have := Nat.mul_le_mul_left K (show 2 ≤ K + 1 by omega); omega
      omega
    let box := Ico (0 : ℤ) (m : ℤ) ×ˢ Ico (0 : ℤ) (m : ℤ)
    let H := box.filter fun p => p.1 + p.2 ≤ 2 * (m : ℤ) - 2 - (K : ℤ)
    let F := ((Icc (-1 : ℤ) (m : ℤ) ×ˢ Icc (-1 : ℤ) (m : ℤ)).filter
      fun p => p.1 + p.2 ≤ 2 * (m : ℤ) - (K : ℤ)).erase ((-1 : ℤ), (-1 : ℤ))
    let P := F \ H
    have memH : ∀ x y : ℤ, (x, y) ∈ H ↔
        0 ≤ x ∧ x < (m : ℤ) ∧ 0 ≤ y ∧ y < (m : ℤ) ∧ x + y ≤ 2 * (m : ℤ) - 2 - (K : ℤ) := by
      intro x y
      simp only [H, box, mem_filter, mem_product, mem_Ico, and_assoc]
    have memF : ∀ x y : ℤ, (x, y) ∈ F ↔
        (x, y) ≠ (-1, -1) ∧ -1 ≤ x ∧ x ≤ (m : ℤ) ∧ -1 ≤ y ∧ y ≤ (m : ℤ) ∧
          x + y ≤ 2 * (m : ℤ) - (K : ℤ) := by
      intro x y
      simp only [F, mem_erase, mem_filter, mem_product, mem_Icc, and_assoc]
    have hsub : H ⊆ F := by
      intro ⟨x, y⟩ h
      rw [memH] at h; rw [memF]; simp only [ne_eq, Prod.mk.injEq]; omega
    have tri_card : ∀ (M c : ℕ), c ≤ M →
        ((Ico (0 : ℤ) (M : ℤ) ×ˢ Ico (0 : ℤ) (M : ℤ)).filter
          fun p => 2 * (M : ℤ) - 1 - (c : ℤ) ≤ p.1 + p.2).card = c * (c + 1) / 2 := by
      intro M c hcM
      induction c with
      | zero =>
        rw [card_eq_zero, filter_eq_empty_iff]
        intro ⟨x, y⟩ hxy
        simp only [mem_product, mem_Ico] at hxy; omega
      | succ c ih =>
        let S1 := (Ico (0 : ℤ) (M : ℤ) ×ˢ Ico (0 : ℤ) (M : ℤ)).filter
          fun p => 2 * (M : ℤ) - 1 - (c : ℤ) ≤ p.1 + p.2
        let D1 := (Finset.range (c + 1)).image
          fun j : ℕ => ((M : ℤ) - 1 - (j : ℤ), (M : ℤ) - 1 - (c : ℤ) + (j : ℤ))
        have hEq : (Ico (0 : ℤ) (M : ℤ) ×ˢ Ico (0 : ℤ) (M : ℤ)).filter
            (fun p => 2 * (M : ℤ) - 1 - ↑(c + 1) ≤ p.1 + p.2) = S1 ∪ D1 := by
          ext ⟨x, y⟩
          simp only [S1, D1, mem_union, mem_filter, mem_product,
            mem_Ico, mem_image, mem_range, Prod.mk.injEq]
          constructor
          · rintro ⟨hxy, hsum⟩
            by_cases hhi : 2 * (M : ℤ) - 1 - (c : ℤ) ≤ x + y
            · exact Or.inl ⟨hxy, hhi⟩
            · right
              refine ⟨((M : ℤ) - 1 - x).toNat, by push_cast at hsum; omega, ?_, ?_⟩ <;>
                (push_cast at hsum; omega)
          · rintro (⟨hxy, hhi⟩ | ⟨j, hj, rfl, rfl⟩)
            · exact ⟨hxy, by push_cast; omega⟩
            · exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by push_cast; omega⟩
        have hdisj : Disjoint S1 D1 := by
          refine disjoint_left.mpr ?_
          rintro ⟨x, y⟩ h1 h2
          simp only [S1, D1, mem_filter, mem_image, mem_range, Prod.mk.injEq] at h1 h2
          rcases h2 with ⟨j, _, rfl, rfl⟩
          omega
        have hDcard : D1.card = c + 1 := by
          rw [card_image_of_injective]
          · exact card_range (c + 1)
          · intro j₁ j₂ h; simp only [Prod.mk.injEq] at h; omega
        rw [hEq, card_union_of_disjoint hdisj, ih (by omega), hDcard]
        rcases Nat.even_mul_succ_self c with ⟨q, hq⟩
        have hq1 : c * (c + 1) = 2 * q := by omega
        have hq2 : (c + 1) * (c + 2) = 2 * (q + c + 1) := by
          rw [show (c + 1) * (c + 2) = c * (c + 1) + 2 * (c + 1) by ring1]; omega
        rw [hq1, hq2]; omega
    have hHcard : H.card = m * m - t := by
      have hcomp : (box.filter fun p => ¬ p.1 + p.2 ≤ 2 * (m : ℤ) - 2 - (K : ℤ)).card = t := by
        have heq : (box.filter fun p => ¬ p.1 + p.2 ≤ 2 * (m : ℤ) - 2 - (K : ℤ)) =
            (box.filter fun p => 2 * (m : ℤ) - 1 - (K : ℤ) ≤ p.1 + p.2) :=
          filter_congr fun _ _ => by omega
        rw [heq]; exact tri_card m K (by omega)
      have htot := card_filter_add_card_filter_not (s :=
        box) (fun p => p.1 + p.2 ≤ 2 * (m : ℤ) - 2 - (K : ℤ))
      have hbox : box.card = m * m := by simp [box, Int.card_Ico]
      change H.card + _ = _ at htot
      omega
    have hFcard : F.card = (m + 2) * (m + 2) - t - 1 := by
      let S := (Icc (-1 : ℤ) (m : ℤ) ×ˢ Icc (-1 : ℤ) (m : ℤ)).filter
        fun p => p.1 + p.2 ≤ 2 * (m : ℤ) - (K : ℤ)
      have hm1 : ((-1 : ℤ), (-1 : ℤ)) ∈ S := by
        simp only [S, mem_filter, mem_product, mem_Icc]; omega
      have hScard : S.card = (m + 2) * (m + 2) - t := by
        let big := Icc (-1 : ℤ) (m : ℤ) ×ˢ Icc (-1 : ℤ) (m : ℤ)
        have htot := card_filter_add_card_filter_not (s :=
          big) (fun p => p.1 + p.2 ≤ 2 * (m : ℤ) - (K : ℤ))
        have hbig : big.card = (m + 2) * (m + 2) := by
          simp only [big, card_product, Int.card_Icc]
          have : ((m : ℤ) + 1 - -1).toNat = m + 2 := by omega
          rw [this]
        have hneg : (big.filter fun p => ¬ p.1 + p.2 ≤ 2 * (m : ℤ) - (K : ℤ)).card = t := by
          let sh : ℤ × ℤ → ℤ × ℤ := fun p => (p.1 + 1, p.2 + 1)
          have himg : (big.filter fun p => ¬ p.1 + p.2 ≤ 2 * (m : ℤ) - (K : ℤ)).image sh =
              (Ico (0 : ℤ) ((m + 2 : ℕ) : ℤ) ×ˢ
                Ico (0 : ℤ) ((m + 2 : ℕ) : ℤ)).filter
                fun p => 2 * ((m + 2 : ℕ) : ℤ) - 1 - (K : ℤ) ≤ p.1 + p.2 := by
            ext ⟨x, y⟩
            simp only [big, sh, mem_image, mem_filter, mem_product,
              mem_Icc, mem_Ico, Prod.mk.injEq]
            constructor
            · rintro ⟨⟨a, b⟩, h, rfl, rfl⟩; push_cast; omega
            · intro h; refine ⟨(x - 1, y - 1), ?_, by ring1, by ring1⟩; push_cast at h; omega
          have hsh : Function.Injective sh := fun ⟨_, _⟩ ⟨_, _⟩ h =>
            have ⟨h1, h2⟩ := Prod.mk.inj h
            Prod.ext (by dsimp [sh] at h1; omega) (by dsimp [sh] at h2; omega)
          rw [← card_image_of_injective _ hsh, himg]
          exact tri_card (m + 2) K (by omega)
        change S.card + _ = _ at htot
        omega
      change (S.erase (-1, -1)).card = _
      rw [card_erase_of_mem hm1, hScard]
    set n := m * m - t; have ht_le : t ≤ m * m := (show t ≤ m by omega).trans (Nat.le_mul_self m)
    have hn_eq : n = m * (m - 1) + 1 := by
      rcases Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega) with ⟨m', hm'⟩
      have ht' : t = m' := by omega
      change m * m - t = m * (m - 1) + 1
      rw [hm', ht', show m'.succ - 1 = m' from rfl]
      have : m'.succ * m'.succ = m'.succ * m' + 1 + m' := by
        change (m' + 1) * (m' + 1) = (m' + 1) * m' + 1 + m'; ring1
      omega
    have hn1 : 1 ≤ n := by omega
    have hs_eq : sNat n = 2 * m := by
      rw [ceil_two_sqrt_eq_iff hn1]; refine ⟨by omega, ?_, ?_⟩
      · rcases Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega) with ⟨m', hm'⟩
        have hn' : n = (m' + 1) * m' + 1 := by rw [hn_eq, hm']; rfl
        have hs' : 2 * m - 1 = 2 * m' + 1 := by omega
        rw [hn', hs']; have : (2 * m' + 1) ^ 2 = 4 * m' * m' + 4 * m' + 1 := by ring1
        have : 4 * ((m' + 1) * m' + 1) = 4 * m' * m' + 4 * m' + 4 := by ring1
        omega
      · have : n ≤ m * m := by omega
        have : (2 * m) ^ 2 = 4 * (m * m) := by ring1
        omega
    have hPcard : P.card = 4 * m + 3 := by
      have hsc : P.card = F.card - H.card := card_sdiff_of_subset hsub
      rw [hsc, hFcard, hHcard]; have hF' : (m + 2) * (m + 2) = m * m + 4 * m + 4 := by ring1
      rw [hF']; omega
    have hHpoly : IsPolyomino H := by
      have h0 : ((0 : ℤ), (0 : ℤ)) ∈ H := (memH 0 0).mpr (by omega)
      refine ⟨⟨(0, 0), h0⟩, isFourConnected_of_root h0 ?_⟩; rintro ⟨x, y⟩ hxy
      have hxy' := (memH x y).mp hxy
      have h1 : 0 ≤ x := hxy'.1; have h2 : x < m := hxy'.2.1
      have h3 : 0 ≤ y := hxy'.2.2.1; have h4 : y < m := hxy'.2.2.2.1
      have h5 : x + y ≤ 2 * (m : ℤ) - 2 - (K : ℤ) := by have := hxy'.2.2.2.2; omega
      exact (walk4_vert (x := 0) (y₁ := 0) (y₂ := y) h3 fun z g1 g2 =>
        (memH 0 z).mpr (by omega)).trans
        (walk4_horiz (y := y) (x₁ := 0) (x₂ := x) h1 fun u g1 g2 =>
          (memH u y).mpr (by omega))
    have memP : ∀ a b : ℤ, (a, b) ∈ P ↔
        ¬ (a = -1 ∧ b = -1) ∧ -1 ≤ a ∧ a ≤ (m : ℤ) ∧ -1 ≤ b ∧ b ≤ (m : ℤ) ∧
          a + b ≤ 2 * (m : ℤ) - (K : ℤ) ∧
          ¬ (0 ≤ a ∧ a < (m : ℤ) ∧ 0 ≤ b ∧ b < (m : ℤ) ∧
            a + b ≤ 2 * (m : ℤ) - (K : ℤ) - 2) := fun a b => by
      have hf := memF a b; have hh := memH a b
      have hs : (a, b) ∈ P ↔ (a, b) ∈ F ∧ (a, b) ∉ H := mem_sdiff
      rw [hs, hf, hh, show (2 : ℤ) * m - 2 - K = 2 * m - K - 2 by ring1]
      simp only [ne_eq, Prod.mk.injEq, and_assoc]
    have hPpoly : IsPolyomino P := by
      obtain ⟨P', hP'⟩ : ∃ P' : Finset (ℤ × ℤ), P = P' := ⟨P, rfl⟩
      rw [hP'] at memP ⊢; have hr : ((-1 : ℤ), (m : ℤ)) ∈ P' := by
        rw [memP]; omega
      have hL : ∀ y : ℤ, 0 ≤ y → y ≤ (m : ℤ) → ((-1 : ℤ), y) ∈ P' := fun y h1 h2 => by
        rw [memP]; omega
      have hT : ∀ x : ℤ, -1 ≤ x → x ≤ (m : ℤ) - (K : ℤ) → (x, (m : ℤ)) ∈ P' := fun x h1 h2 => by
        rw [memP]; omega
      have hB : ∀ x : ℤ, 0 ≤ x → x ≤ (m : ℤ) → (x, (-1 : ℤ)) ∈ P' := fun x h1 h2 => by
        rw [memP]; omega
      have hR : ∀ y : ℤ, -1 ≤ y → y ≤ (m : ℤ) - (K : ℤ) → ((m : ℤ), y) ∈ P' := fun y h1 h2 => by
        rw [memP]; omega
      have hstair : ∀ j : ℕ, j ≤ K →
          Walk4 P'
            ((m : ℤ) - (K : ℤ), (m : ℤ)) ((m : ℤ) - (K : ℤ) + (j : ℤ), (m : ℤ) - (j : ℤ)) := by
        intro j hj
        induction j with
        | zero => simpa using Relation.ReflTransGen.refl
        | succ j ih =>
          have p1 : ((m : ℤ) - K + j, (m : ℤ) - j) ∈ P' := by
            rw [memP]; omega
          have p2 : ((m : ℤ) - K + j, (m : ℤ) - j - 1) ∈ P' := by
            rw [memP]; omega
          have p3 : ((m : ℤ) - K + ↑(j + 1), (m : ℤ) - ↑(j + 1)) ∈ P' := by
            rw [memP]; omega
          refine ((ih (by omega)).tail ⟨p1, p2,
            adj4_cases.mpr (Or.inr (Or.inr (Or.inr (by apply Prod.ext <;>
              (simp; try omega)))))⟩).tail
            ⟨p2, p3, adj4_cases.mpr (Or.inl (by apply Prod.ext <;> (simp; try omega)))⟩
      have wTop : Walk4 P'
          ((-1 : ℤ), (m : ℤ)) ((m : ℤ) - (K : ℤ), (m : ℤ)) :=
        walk4_horiz (by omega) hT
      have wEnd : Walk4 P'
          ((-1 : ℤ), (m : ℤ)) ((m : ℤ), (-1 : ℤ)) :=
        (wTop.trans (by simpa using hstair K le_rfl)).trans
          (walk4_symm (walk4_vert (by omega) hR))
      refine ⟨⟨(-1, m), hr⟩, isFourConnected_of_root hr ?_⟩; rintro ⟨x, y⟩ hp
      rw [memP] at hp
      by_cases hxL : x = -1
      · subst hxL; exact walk4_vert_any fun z h1 h2 => hL z (by omega) (by omega)
      · by_cases hyB : y = -1
        · subst hyB; exact wEnd.trans (walk4_horiz_any fun z h1 h2 => hB z (by omega) (by omega))
        · by_cases hyT : y = (m : ℤ)
          · subst hyT; exact walk4_horiz (by omega) fun z h1 h2 => hT z h1 (by omega)
          · by_cases hxR : x = (m : ℤ)
            · subst hxR; exact wEnd.trans (walk4_vert (by omega) fun z h1 h2 => hR z h1 (by omega))
            · by_cases hsum : x + y = 2 * (m : ℤ) - (K : ℤ)
              · let j : ℕ := ((m : ℤ) - y).toNat
                have hj : j ≤ K := by omega
                have hEq : ((m : ℤ) - K + j, (m : ℤ) - j) = (x, y) :=
                  by apply Prod.ext <;> simp [j] <;> omega
                exact wTop.trans (hEq ▸ hstair j hj)
              · have hup : (x, y + 1) ∈ P' := by
                  rw [memP]; omega
                let j : ℕ := ((m : ℤ) - (y + 1)).toNat
                have hj : j ≤ K := by omega
                have hEq : ((m : ℤ) - K + j, (m : ℤ) - j) = (x, y + 1) := by
                  apply Prod.ext <;> simp [j] <;> omega
                exact (wTop.trans (hEq ▸ hstair j hj)).tail
                  ⟨hup, (memP x y).mpr hp, adj4_cases.mpr (Or.inr (Or.inr (Or.inr
                    (Prod.ext (by simp) (by simp)))))⟩
    have hHole : IsHole P H := by
      refine ⟨sdiff_disjoint, hHpoly, ?_⟩
      rintro ⟨x, y⟩ hu ⟨x', y'⟩ huv
      by_cases hv : (x', y') ∈ H
      · exact Or.inl hv
      · right
        refine mem_sdiff.mpr ⟨?_, hv⟩
        rw [memH] at hu; rw [memF]; rw [adj4_cases] at huv
        simp only [ne_eq, Prod.mk.injEq] at huv ⊢; omega
    have hext : P.card = minEnclosingSize n := by
      rw [(minEnclosingSize_eq_and_odd n hn1).1]
      change P.card = 2 * sNat n + 3
      rw [hPcard, hs_eq]; ring1
    rcases extremal_corona_bridge_law hn1 hPpoly hHole hHcard hext with
      ⟨_, _, _, hbr, hnc, _⟩
    have hconc : concaveCount H = K := by
      obtain ⟨H', hH'⟩ : ∃ H' : Finset (ℤ × ℤ), H = H' := ⟨H, rfl⟩
      rw [hH'] at memH ⊢
      let Cset : Finset (ℤ × ℤ) := (Finset.range K).image
        fun j : ℕ => ((m : ℤ) - (K : ℤ) + (j : ℤ), (m : ℤ) - 1 - (j : ℤ))
      have hfilt : (corona4 H').filter (fun v => deg4In H' v = 2) = Cset := by
        ext ⟨x, y⟩
        simp only [Cset, mem_filter, mem_image, mem_range, Prod.mk.injEq]; constructor
        · rintro ⟨hv, hd2⟩
          have hnH := (mem_corona4.mp hv).1
          obtain ⟨u₁, hu₁, u₂, hu₂, hne⟩ :=
            one_lt_card.mp (show 1 < deg4In H' (x, y) by omega)
          simp only [mem_filter, mem_neighbors4, adj4_cases] at hu₁ hu₂; rw [memH] at hnH
          have hsum_eq : 0 ≤ x ∧ x < (m : ℤ) ∧ 0 ≤ y ∧ y < (m : ℤ) ∧
              x + y = 2 * (m : ℤ) - 1 - (K : ℤ) := by
            have : (1 : ℤ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
            clear_value m t
            rcases hu₁ with ⟨rfl | rfl | rfl | rfl, h1⟩ <;>
              rcases hu₂ with ⟨rfl | rfl | rfl | rfl, h2⟩ <;>
              first | exact (hne rfl).elim | (
                rw [memH] at h1 h2; refine ⟨by omega, by omega, by omega, by omega, ?_⟩
                by_contra hc; exact hnH ⟨by omega, by omega, by omega, by omega, by omega⟩)
          refine ⟨((m : ℤ) - 1 - y).toNat, by omega, by omega, by omega⟩
        · rintro ⟨j, hj, rfl, rfl⟩
          set x := (m : ℤ) - (K : ℤ) + (j : ℤ); set y := (m : ℤ) - 1 - (j : ℤ)
          have hnH : (x, y) ∉ H' := by rw [memH]; omega
          have hL : (x - 1, y) ∈ H' := by rw [memH]; omega
          have hB : (x, y - 1) ∈ H' := by rw [memH]; omega
          have hv : (x, y) ∈ corona4 H' :=
            mem_corona4.mpr ⟨hnH, (x - 1, y), hL,
              adj4_cases.mpr (Or.inl (by apply Prod.ext <;> simp))⟩
          have hge2 : 2 ≤ deg4In H' (x, y) := one_lt_card.mpr
            ⟨(x - 1, y), mem_filter.mpr
                ⟨mem_neighbors4.mpr (adj4_cases.mpr (Or.inr (Or.inl rfl))), hL⟩,
             (x, y - 1), mem_filter.mpr
                ⟨mem_neighbors4.mpr (adj4_cases.mpr (Or.inr (Or.inr (Or.inr rfl)))), hB⟩,
             by intro h; injection h; omega⟩
          have hocH : IsOrthogonallyConvex H :=
            ((extremal_enclosing_iff hn1 hPpoly hHole hHcard).mp hext).2.2.1
          have hocH' : IsOrthogonallyConvex H' := hH' ▸ hocH
          rcases orthConvex_corona4_deg hocH' hv with h1 | h2
          · omega
          · exact ⟨hv, h2⟩
      unfold concaveCount
      rw [hfilt, card_image_of_injective _ (fun j₁ j₂ h => by
        simp only [Prod.mk.injEq] at h; omega), card_range]
    exact ⟨n, P, H, hn1, hPpoly, hHole, hHcard, hext, by omega, by omega⟩

/-! ### Section 3: Exact zero-exception multi-hole law, `{2, 3}` gap, and L-pocket nesting -/

private lemma box_sdiff_singleton_connected {x₀ x₁ y₀ y₁ : ℤ}
    (hx : x₀ + 1 ≤ x₁) (hy : y₀ + 1 ≤ y₁) (z : ℤ × ℤ) :
    IsFourConnected ((Icc x₀ x₁ ×ˢ Icc y₀ y₁).erase z) := by
  let B := (Icc x₀ x₁ ×ˢ Icc y₀ y₁).erase z
  have memB : ∀ a b : ℤ, (a, b) ∈ B ↔ (a, b) ≠ z ∧ x₀ ≤ a ∧ a ≤ x₁ ∧ y₀ ≤ b ∧ b ≤ y₁ := by
    intro a b
    simp only [B, mem_erase, mem_product, mem_Icc, and_assoc]
  let r : ℤ := if z.2 = y₀ then y₁ else y₀
  have hr_ne : r ≠ z.2 := by dsimp [r]; split_ifs <;> omega
  have hr_in : y₀ ≤ r ∧ r ≤ y₁ := by dsimp [r]; split_ifs <;> omega
  have hrow : ∀ a : ℤ, x₀ ≤ a → a ≤ x₁ → (a, r) ∈ B := fun a h1 h2 =>
    (memB _ _).mpr ⟨fun h => hr_ne (congrArg Prod.snd h), h1, h2, hr_in.1, hr_in.2⟩
  have col_to_r : ∀ a b : ℤ, a ≠ z.1 → x₀ ≤ a → a ≤ x₁ → y₀ ≤ b → b ≤ y₁ →
      Walk4 B (x₀, r) (a, b) := fun a b hne h1 h2 h3 h4 =>
    (walk4_horiz h1 fun t ht1 ht2 => hrow t ht1 (by omega)).trans
      (walk4_vert_any fun t ht1 ht2 =>
        (memB _ _).mpr ⟨fun h => hne (congrArg Prod.fst h), h1, h2, by omega, by omega⟩)
  refine isFourConnected_of_root (hrow x₀ le_rfl (by omega)) fun ⟨a, b⟩ hab => ?_
  rcases (memB _ _).mp hab with ⟨hne, ha1, ha2, hb1, hb2⟩
  by_cases haz : a ≠ z.1
  · exact col_to_r a b haz ha1 ha2 hb1 hb2
  · push Not at haz
    let a' : ℤ := if x₀ < a then a - 1 else a + 1
    have ha'_ne : a' ≠ z.1 := by dsimp [a']; split_ifs <;> omega
    have ha'_in : x₀ ≤ a' ∧ a' ≤ x₁ := by dsimp [a']; split_ifs <;> omega
    have hadj : Adj4 (a', b) (a, b) := by
      dsimp [a']; split_ifs <;> rw [adj4_cases]
      · left; ext <;> simp
      · right; left; ext <;> simp
    exact (col_to_r a' b ha'_ne ha'_in.1 ha'_in.2 hb1 hb2).tail
      ⟨(memB _ _).mpr ⟨fun h => ha'_ne (congrArg Prod.fst h), ha'_in.1, ha'_in.2, hb1, hb2⟩,
       hab, hadj⟩

private lemma multihole_inner_box_bound {P : Finset (ℤ × ℤ)}
    {Hs : Finset (Finset (ℤ × ℤ))} (hP : IsPolyomino P)
    (hHs : ∀ H ∈ Hs, IsHole P H) (hcard2 : 2 ≤ Hs.card) :
    let F := P ∪ Hs.biUnion id
    let n := ∑ H ∈ Hs, H.card
    (xSpan F - 2 = 1 ∨ ySpan F - 2 = 1) ∧ n + 1 ≤ (xSpan F - 2) * (ySpan F - 2) ∨
      2 ≤ xSpan F - 2 ∧ 2 ≤ ySpan F - 2 ∧ n + 2 ≤ (xSpan F - 2) * (ySpan F - 2) := by
  classical
  intro F n
  obtain ⟨H₁, hH₁, H₂, hH₂, hne12⟩ := one_lt_card.mp (show 1 < Hs.card by omega)
  have hF := fill_isPolyomino hP hHs
  let U := Hs.biUnion id
  have hdisjHs : (Hs : Set (Finset (ℤ × ℤ))).PairwiseDisjoint id :=
    fun A hA B hB hne => hole_disjoint_of_ne (hHs A hA) (hHs B hB) hne
  have hUcard : U.card = n := card_biUnion hdisjHs
  let Bin := Icc (xMin F hF.1 + 1) (xMax F hF.1 - 1) ×ˢ
    Icc (yMin F hF.1 + 1) (yMax F hF.1 - 1)
  have hU_sub : U ⊆ Bin := by
    intro p hp
    rcases mem_biUnion.mp hp with ⟨H, hH, hpH⟩
    change p ∈ H at hpH
    have hHF : H ⊆ F := fun q hq =>
      mem_union_right P ((mem_biUnion.mpr ⟨H, hH, show q ∈ id _ from hq⟩))
    have hbox : xMin F hF.1 + 1 ≤ xMin H (hHs H hH).2.1.1 ∧
        xMax H (hHs H hH).2.1.1 + 1 ≤ xMax F hF.1 ∧
        yMin F hF.1 + 1 ≤ yMin H (hHs H hH).2.1.1 ∧
        yMax H (hHs H hH).2.1.1 + 1 ≤ yMax F hF.1 :=
      hole_inside_fill_box (hHs H hH).2.2 subset_union_left hHF (hHs H hH).2.1.1 hF.1
    rcases hbox with ⟨b1, b2, b3, b4⟩
    have := mem_xMin_le (hHs H hH).2.1.1 hpH
    have := mem_le_xMax (hHs H hH).2.1.1 hpH
    have := mem_yMin_le (hHs H hH).2.1.1 hpH
    have := mem_le_yMax (hHs H hH).2.1.1 hpH
    exact mem_product.mpr
      ⟨mem_Icc.mpr ⟨by omega, by omega⟩, mem_Icc.mpr ⟨by omega, by omega⟩⟩
  have hH₁_span : xSpan H₁ + 2 ≤ xSpan F ∧ ySpan H₁ + 2 ≤ ySpan F :=
    span_fill_ge (hHs H₁ hH₁).2.2 (hPF := subset_union_left)
      (fun q hq => mem_union_right P (mem_biUnion.mpr ⟨H₁, hH₁, hq⟩))
      (hHs H₁ hH₁).2.1.1
  have hxy1 : 1 ≤ xSpan H₁ ∧ 1 ≤ ySpan H₁ := by
    have hc := card_pos.mpr (hHs H₁ hH₁).2.1.1
    have hm := card_le_xSpan_mul_ySpan H₁
    exact ⟨Nat.pos_of_ne_zero fun h => by rw [h, zero_mul] at hm; omega,
      Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at hm; omega⟩
  have hwpos : 1 ≤ xSpan F - 2 := by omega
  have hlpos : 1 ≤ ySpan F - 2 := by omega
  have hBin_card : Bin.card = (xSpan F - 2) * (ySpan F - 2) := by
    simp only [Bin, card_product, Int.card_Icc]
    have hx : (xSpan F : ℤ) = xMax F hF.1 - xMin F hF.1 + 1 := xSpan_eq hF.1
    have hy : (ySpan F : ℤ) = yMax F hF.1 - yMin F hF.1 + 1 := ySpan_eq hF.1
    have h1 : (xMax F hF.1 - 1 + 1 - (xMin F hF.1 + 1)).toNat = xSpan F - 2 := by omega
    have h2 : (yMax F hF.1 - 1 + 1 - (yMin F hF.1 + 1)).toNat = ySpan F - 2 := by omega
    rw [h1, h2]
  have no_walk_U : ¬ IsFourConnected U := by
    intro hconn
    rcases (hHs H₁ hH₁).2.1.1 with ⟨p₁, hp₁⟩
    rcases (hHs H₂ hH₂).2.1.1 with ⟨p₂, hp₂⟩
    have hcl : ∀ q, Walk4 U p₁ q →
        q ∈ H₁ := by
      intro q hw; induction hw with
      | refl => exact hp₁
      | @tail b c _ hbc ih =>
        refine ((hHs H₁ hH₁).2.2 b ih c hbc.2.2).resolve_right fun hcP => ?_
        rcases mem_biUnion.mp hbc.2.1 with ⟨K, hK, hcK⟩
        exact disjoint_right.mp (hHs K hK).1 hcK hcP
    have hp₂H₁ : p₂ ∈ H₁ := hcl p₂ (hconn p₁ (mem_biUnion.mpr ⟨H₁, hH₁, hp₁⟩)
      p₂ (mem_biUnion.mpr ⟨H₂, hH₂, hp₂⟩))
    exact disjoint_left.mp (hdisjHs hH₁ hH₂ hne12) hp₂H₁ hp₂
  have hdiff_card : (Bin \ U).card = (xSpan F - 2) * (ySpan F - 2) - n := by
    rw [card_sdiff_of_subset hU_sub, hBin_card, hUcard]
  have hle_tot : n ≤ (xSpan F - 2) * (ySpan F - 2) := by
    rw [← hUcard, ← hBin_card]; exact card_le_card hU_sub
  have hbox_conn : IsFourConnected Bin := by
    obtain ⟨p₀, hp₀⟩ := (hHs H₁ hH₁).2.1.1
    have hp₀B := hU_sub (mem_biUnion.mpr ⟨H₁, hH₁, hp₀⟩)
    refine isFourConnected_of_root hp₀B fun ⟨x, y⟩ hxy => ?_
    rcases mem_product.mp hp₀B with ⟨hp0x, hp0y⟩
    rcases mem_product.mp hxy with ⟨hxx, hxy'⟩
    simp only [mem_Icc] at hp0x hp0y hxx hxy'
    exact (walk4_horiz_any (y := p₀.2) (x₁ := p₀.1) (x₂ := x) fun t h1 h2 =>
      mem_product.mpr
        ⟨mem_Icc.mpr ⟨by omega, by omega⟩, mem_Icc.mpr hp0y⟩).trans
      (walk4_vert_any (x := x) (y₁ := p₀.2) (y₂ := y) fun t h1 h2 => mem_product.mpr
        ⟨mem_Icc.mpr hxx, mem_Icc.mpr ⟨by omega, by omega⟩⟩)
  by_cases hthin : xSpan F - 2 = 1 ∨ ySpan F - 2 = 1
  · left
    refine ⟨hthin, ?_⟩
    by_contra hlt
    have hEq : U = Bin := eq_of_subset_of_card_le hU_sub (by rw [hBin_card, hUcard]; omega)
    exact no_walk_U (hEq ▸ hbox_conn)
  · right
    have hw2 : 2 ≤ xSpan F - 2 := by omega
    have hl2 : 2 ≤ ySpan F - 2 := by omega
    refine ⟨hw2, hl2, ?_⟩
    by_contra hlt
    have hle1 : (Bin \ U).card ≤ 1 := by omega
    rcases Nat.eq_zero_or_pos (Bin \ U).card with h0 | hpos
    · have hEq : U = Bin := eq_of_subset_of_card_le hU_sub (by omega)
      exact no_walk_U (hEq ▸ hbox_conn)
    · obtain ⟨z, hz⟩ := card_eq_one.mp (show (Bin \ U).card = 1 by omega)
      have hEq : U = Bin.erase z := by
        ext q
        simp only [mem_erase]; constructor
        · intro hq
          refine ⟨fun hqz => ?_, hU_sub hq⟩
          subst hqz; have : q ∈ Bin \ U := hz ▸ mem_singleton_self q
          exact (mem_sdiff.mp this).2 hq
        · rintro ⟨hqz, hqB⟩
          by_contra hqU
          have : q ∈ ({z} : Finset (ℤ × ℤ)) := hz ▸ mem_sdiff.mpr ⟨hqB, hqU⟩
          exact hqz (mem_singleton.mp this)
      have hxF : (xSpan F : ℤ) = xMax F hF.1 - xMin F hF.1 + 1 := xSpan_eq hF.1
      have hyF : (ySpan F : ℤ) = yMax F hF.1 - yMin F hF.1 + 1 := ySpan_eq hF.1
      exact no_walk_U (hEq ▸ box_sdiff_singleton_connected (by omega) (by omega) z)

private lemma sNat_sq {q : ℕ} (hq : 1 ≤ q) : sNat (q ^ 2) = 2 * q :=
  (ceil_two_sqrt_eq_iff (by rw [sq]; exact Nat.mul_le_mul hq hq)).mpr ⟨by omega, by
    obtain ⟨t, rfl⟩ : ∃ t, q = t + 1 := ⟨q - 1, by omega⟩
    rw [show 2 * (t + 1) - 1 = 2 * t + 1 by omega,
      show (2 * t + 1) ^ 2 = 4 * t ^ 2 + 4 * t + 1 by ring1,
      show 4 * (t + 1) ^ 2 = 4 * t ^ 2 + 8 * t + 4 by ring1]; omega,
    le_of_eq (by ring1)⟩

private lemma isQuarterSquare_iff_sNat {k : ℕ} (hk : 1 ≤ k) :
    IsQuarterSquare k ↔ 4 * k = (sNat k) ^ 2 ∨ 4 * k + 1 = (sNat k) ^ 2 := by
  constructor
  · rintro ⟨q, rfl | rfl⟩
    · have hq : 1 ≤ q := by by_contra h; rw [show q = 0 by omega] at hk; omega
      exact Or.inl (by rw [sNat_sq hq]; ring1)
    · have hq : 1 ≤ q := by by_contra h; rw [show q = 0 by omega] at hk; omega
      have hs : sNat (q * (q + 1)) = 2 * q + 1 := (ceil_two_sqrt_eq_iff hk).mpr ⟨by omega,
        by simp only [add_tsub_cancel_right]
           rw [show (2 * q) ^ 2 = 4 * q ^ 2 by ring1,
             show 4 * (q * (q + 1)) = 4 * q ^ 2 + 4 * q by ring1]; omega,
        by rw [show (2 * q + 1) ^ 2 = 4 * (q * (q + 1)) + 1 by ring1]; omega⟩
      exact Or.inr (by rw [hs]; ring1)
  · rintro (h | h)
    · rcases Nat.even_or_odd (sNat k) with ⟨q, hq⟩ | ⟨q, hq⟩
      · exact ⟨q, Or.inl (by rw [hq, show (q + q) ^ 2 = 4 * q ^ 2 by ring1] at h; omega)⟩
      · exfalso; rw [hq, show (2 * q + 1) ^ 2 = 4 * (q * q + q) + 1 by ring1] at h; omega
    · rcases Nat.even_or_odd (sNat k) with ⟨q, hq⟩ | ⟨q, hq⟩
      · exfalso; rw [hq, show (q + q) ^ 2 = 4 * (q * q) by ring1] at h; omega
      · exact ⟨q, Or.inr (by
          rw [hq, show (2 * q + 1) ^ 2 = 4 * (q * (q + 1)) + 1 by ring1] at h; omega)⟩

private lemma sNat_subadd_strict {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    sNat (a + b) + 1 ≤ sNat a + sNat b := by
  have hua : 2 ≤ sNat a := (quasiSquare_params ha).1
  have hub : 2 ≤ sNat b := (quasiSquare_params hb).1
  have h1 : 4 * a ≤ (sNat a) ^ 2 := ceil_two_sqrt_le_iff.mp le_rfl
  have h2 : 4 * b ≤ (sNat b) ^ 2 := ceil_two_sqrt_le_iff.mp le_rfl
  have hle : sNat (a + b) ≤ sNat a + sNat b - 1 := by
    rw [ceil_two_sqrt_le_iff]; set u := sNat a; set v := sNat b
    change 4 * a ≤ u ^ 2 at h1; change 4 * b ≤ v ^ 2 at h2
    zify [show 1 ≤ u + v by omega] at h1 h2 ⊢
    have hid : ((u : ℤ) + v - 1) ^ 2 = u ^ 2 + v ^ 2 + 2 * (u * v - u - v) + 1 := by ring1
    have hge : (u : ℤ) + v ≤ u * v := by
      have := Int.mul_nonneg (show (0 : ℤ) ≤ u - 2 by omega) (show (0 : ℤ) ≤ v - 2 by omega)
      have : ((u : ℤ) - 2) * (v - 2) = u * v - 2 * u - 2 * v + 4 := by ring1
      omega
    omega
  omega

private lemma sNat_pair_ge_two {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    sNat (a + b - 1) + 2 ≤ sNat a + sNat b ∧
      (IsQuarterSquare (a + b - 1) → sNat (a + b - 1) + 3 ≤ sNat a + sNat b) := by
  have hua : 3 ≤ sNat a := by
    by_contra h; have := ceil_two_sqrt_le_iff.mp (show sNat a ≤ 2 by omega); omega
  have hub : 3 ≤ sNat b := by
    by_contra h; have := ceil_two_sqrt_le_iff.mp (show sNat b ≤ 2 by omega); omega
  have h1 : 4 * a ≤ (sNat a) ^ 2 := ceil_two_sqrt_le_iff.mp le_rfl
  have h2 : 4 * b ≤ (sNat b) ^ 2 := ceil_two_sqrt_le_iff.mp le_rfl
  have hsq : 4 * (a + b - 1) + 2 ≤ (sNat a + sNat b - 2) ^ 2 := by
    set u := sNat a; set v := sNat b
    change 4 * a ≤ u ^ 2 at h1; change 4 * b ≤ v ^ 2 at h2
    zify [show 1 ≤ a + b by omega, show 2 ≤ u + v by omega] at h1 h2 ⊢
    have hid : ((u : ℤ) + v - 2) ^ 2 = u ^ 2 + v ^ 2 + 2 * (u * v - 2 * u - 2 * v + 2) := by ring1
    have hge : (0 : ℤ) ≤ (u - 3) * (v - 3) :=
      Int.mul_nonneg (show (0 : ℤ) ≤ u - 3 by omega) (show (0 : ℤ) ≤ v - 3 by omega)
    have hid2 : ((u : ℤ) - 3) * (v - 3) = u * v - 3 * u - 3 * v + 9 := by ring1
    omega
  have hge2 : sNat (a + b - 1) ≤ sNat a + sNat b - 2 :=
    ceil_two_sqrt_le_iff.mpr (by omega)
  refine ⟨by omega, fun hq => ?_⟩
  rcases (isQuarterSquare_iff_sNat (by omega)).mp hq with heq | heq
  · by_contra hlt
    have hEq : sNat (a + b - 1) = sNat a + sNat b - 2 := by omega
    rw [hEq] at heq; omega
  · by_contra hlt
    have hEq : sNat (a + b - 1) = sNat a + sNat b - 2 := by omega
    rw [hEq] at heq; omega

private lemma sNat_sum_partition {ι : Type*} [DecidableEq ι] (S : Finset ι) (f : ι → ℕ)
    (hpos : ∀ i ∈ S, 1 ≤ f i) (hcard : 2 ≤ S.card) :
    (∃ i ∈ S, ∃ j ∈ S, i ≠ j ∧ S = {i, j} ∧ f j = 1) ∨
      (sNat ((∑ k ∈ S, f k) - 1) + 2 ≤ ∑ k ∈ S, sNat (f k) ∧
        (3 ≤ S.card ∨ IsQuarterSquare ((∑ k ∈ S, f k) - 1) →
          sNat ((∑ k ∈ S, f k) - 1) + 3 ≤ ∑ k ∈ S, sNat (f k))) := by
  classical
  have sum_ge : ∀ (T : Finset ι), 1 ≤ T.card → (∀ k ∈ T, 1 ≤ f k) →
      sNat (∑ k ∈ T, f k) + (T.card - 1) ≤ ∑ k ∈ T, sNat (f k) := by
    intro T hTc hTp
    induction T using Finset.induction_on with
    | empty => simp at hTc
    | @insert x R hx ih =>
      rcases R.eq_empty_or_nonempty with rfl | hRne
      · simp
      · have hRc : 1 ≤ R.card := card_pos.mpr hRne
        have hih := ih hRc (fun k hk => hTp k (mem_insert_of_mem hk))
        have hRsum : 1 ≤ ∑ k ∈ R, f k := by
          rcases hRne with ⟨y, hy⟩
          exact (hTp y (mem_insert_of_mem hy)).trans
            (single_le_sum (fun k _ => Nat.zero_le (f k)) hy)
        have hsub := sNat_subadd_strict (hTp x (mem_insert_self x R)) hRsum
        rw [sum_insert hx, sum_insert hx, card_insert_of_notMem hx]; omega
  by_cases hc2 : S.card = 2
  · obtain ⟨i, j, hij, rfl⟩ := card_eq_two.mp hc2
    have hi := hpos i (mem_insert_self i {j})
    have hj := hpos j (mem_insert_of_mem (mem_singleton_self j))
    by_cases h1 : f j = 1
    · exact Or.inl ⟨i, by simp, j, by simp, hij, rfl, h1⟩
    · by_cases h2 : f i = 1
      · exact Or.inl ⟨j, by simp, i, by simp, hij.symm, pair_comm i j, h2⟩
      · right
        rw [sum_pair hij, sum_pair hij, card_pair hij]
        rcases sNat_pair_ge_two (show 2 ≤ f i by omega) (show 2 ≤ f j by omega) with ⟨ha, hb⟩
        exact ⟨ha, fun h => hb (h.resolve_left (by omega))⟩
  · right
    have hc3 : 3 ≤ S.card := by omega
    have hge3 : sNat ((∑ k ∈ S, f k) - 1) + 3 ≤ ∑ k ∈ S, sNat (f k) := by
      by_cases hex1 : ∃ j ∈ S, f j = 1
      · rcases hex1 with ⟨j, hj, hfj⟩
        let R := S.erase j
        have hRc : 2 ≤ R.card := by rw [card_erase_of_mem hj]; omega
        have hih := sum_ge R (by omega) (fun k hk => hpos k (mem_of_mem_erase hk))
        have hsum : ∑ k ∈ S, f k = (∑ k ∈ R, f k) + 1 := by
          rw [← add_sum_erase S f hj, hfj]; ring1
        have hsumS : ∑ k ∈ S, sNat (f k) = (∑ k ∈ R, sNat (f k)) + sNat 1 := by
          rw [← add_sum_erase S (fun k => sNat (f k)) hj, hfj]; ring1
        have hs1 : sNat 1 = 2 := (ceil_two_sqrt_eq_iff le_rfl).mpr ⟨by omega, by norm_num,
          by norm_num⟩
        rw [hsum, add_tsub_cancel_right, hsumS, hs1]; omega
      · obtain ⟨j, hj⟩ := card_pos.mp (show 0 < S.card by omega)
        have hfj : 2 ≤ f j := by
          have := hpos j hj; have : f j ≠ 1 := fun h => hex1 ⟨j, hj, h⟩; omega
        let R := S.erase j
        have hRc : 2 ≤ R.card := by rw [card_erase_of_mem hj]; omega
        have hih := sum_ge R (by omega) (fun k hk => hpos k (mem_of_mem_erase hk))
        have hRsum : 2 ≤ ∑ k ∈ R, f k := by
          have : ∑ k ∈ R, 1 ≤ ∑ k ∈ R, f k :=
            sum_le_sum fun k hk => hpos k (mem_of_mem_erase hk)
          simp only [sum_const, smul_eq_mul, mul_one] at this; omega
        rcases sNat_pair_ge_two hRsum hfj with ⟨h2, _⟩
        have hsum : ∑ k ∈ S, f k = (∑ k ∈ R, f k) + f j := by
          rw [← add_sum_erase S f hj, add_comm]
        have hsumS : ∑ k ∈ S, sNat (f k) = (∑ k ∈ R, sNat (f k)) + sNat (f j) := by
          rw [← add_sum_erase S (fun k => sNat (f k)) hj, add_comm]
        rw [hsum, hsumS]; omega
    exact ⟨by omega, fun _ => hge3⟩

private lemma quarterSquare_no_tight_packing {P H₁ H₂ : Finset (ℤ × ℤ)} {n : ℕ}
    (hn : 7 ≤ n) (hq : IsQuarterSquare (n - 1)) (hP : IsPolyomino P)
    (h₁ : IsHole P H₁) (h₂ : IsHole P H₂) (hne : H₁ ≠ H₂)
    (hc₁ : H₁.card = n - 1) (hc₂ : H₂.card = 1) :
    2 * sNat (n - 1) + 7 ≤ P.card := by
  classical
  let Hs : Finset (Finset (ℤ × ℤ)) := {H₁, H₂}
  have hHs : ∀ H ∈ Hs, IsHole P H := fun H hH => by
    simp only [Hs, mem_insert, mem_singleton] at hH; rcases hH with rfl | rfl <;> assumption
  let F := P ∪ Hs.biUnion id
  have hF := fill_isPolyomino hP hHs
  have hdec := boundary_decomposition_multi hHs
  rw [sum_pair hne] at hdec; have hpP := polyomino_perimeter_le hP
  have hpF := polyomino_perimeter_ge hF
  have hp1 := polyomino_perimeter_ge h₁.2.1
  have hp2 := polyomino_perimeter_ge h₂.2.1
  have hs1 : sNat (n - 1) ≤ xSpan H₁ + ySpan H₁ :=
    ceil_two_sqrt_le_add (hc₁ ▸ card_le_xSpan_mul_ySpan H₁)
  have hs2 : 2 ≤ xSpan H₂ + ySpan H₂ := by
    have := ceil_two_sqrt_le_add (hc₂ ▸ card_le_xSpan_mul_ySpan H₂)
    have h2 : sNat 1 = 2 := (ceil_two_sqrt_eq_iff le_rfl).mpr ⟨by omega, by norm_num, by norm_num⟩
    omega
  have hH1F : H₁ ⊆ F := fun p hp =>
    mem_union_right P (mem_biUnion.mpr ⟨H₁, by simp [Hs], hp⟩)
  have hH2F : H₂ ⊆ F := fun p hp =>
    mem_union_right P (mem_biUnion.mpr ⟨H₂, by simp [Hs], hp⟩)
  have hbox1 : xMin F hF.1 + 1 ≤ xMin H₁ h₁.2.1.1 ∧ xMax H₁ h₁.2.1.1 + 1 ≤ xMax F hF.1 ∧
      yMin F hF.1 + 1 ≤ yMin H₁ h₁.2.1.1 ∧ yMax H₁ h₁.2.1.1 + 1 ≤ yMax F hF.1 :=
    hole_inside_fill_box h₁.2.2 subset_union_left hH1F h₁.2.1.1 hF.1
  have hbox2 : xMin F hF.1 + 1 ≤ xMin H₂ h₂.2.1.1 ∧ xMax H₂ h₂.2.1.1 + 1 ≤ xMax F hF.1 ∧
      yMin F hF.1 + 1 ≤ yMin H₂ h₂.2.1.1 ∧ yMax H₂ h₂.2.1.1 + 1 ≤ yMax F hF.1 :=
    hole_inside_fill_box h₂.2.2 subset_union_left hH2F h₂.2.1.1 hF.1
  rcases hbox1 with ⟨bx1, bx2, by1, by2⟩; rcases hbox2 with ⟨cx1, cx2, cy1, cy2⟩
  have hWF_ge : xSpan H₁ + 2 ≤ xSpan F ∧ ySpan H₁ + 2 ≤ ySpan F :=
    span_fill_ge h₁.2.2 subset_union_left hH1F h₁.2.1.1
  by_contra hlt
  have h1x : xSpan H₁ + 2 ≤ xSpan F := hWF_ge.1
  have h1y : ySpan H₁ + 2 ≤ ySpan F := hWF_ge.2
  change 2 * (xSpan F + ySpan F) ≤ edgePerimeter F at hpF
  change edgePerimeter F + (edgePerimeter H₁ + edgePerimeter H₂) ≤ edgePerimeter P at hdec
  have hp1_ge : 2 * sNat (n - 1) ≤ edgePerimeter H₁ := by omega
  have hsum1 : xSpan H₁ + ySpan H₁ = sNat (n - 1) := by omega
  have hsumF : (xSpan F - 2) + (ySpan F - 2) ≤ sNat (n - 1) + 1 := by omega
  have hfull : H₁.card = xSpan H₁ * ySpan H₁ := by
    have hle := card_le_xSpan_mul_ySpan H₁
    rcases hq with ⟨q, hq1 | hq2⟩
    · have hqpos : 3 ≤ q := by
        by_contra h; rcases (show q = 0 ∨ q = 1 ∨ q = 2 by omega) with rfl | rfl | rfl <;> omega
      have h2q2 : (2 * q) ^ 2 = 4 * q ^ 2 := by ring1
      have hs : sNat (n - 1) = 2 * q := (ceil_two_sqrt_eq_iff (by omega)).mpr
        ⟨by omega, by
          have h1' : (2 * q - 1) ^ 2 + 4 * q = 4 * q ^ 2 + 1 := by
            zify [show 1 ≤ 2 * q by omega]; ring1
          rw [hq1]; omega,
          by rw [hq1, h2q2]⟩
      have ham : 4 * (xSpan H₁ * ySpan H₁) ≤ (xSpan H₁ + ySpan H₁) ^ 2 := by
        zify; have := sq_nonneg ((xSpan H₁ : ℤ) - ySpan H₁)
        have : ((xSpan H₁ : ℤ) + ySpan H₁) ^ 2 - 4 * (xSpan H₁ * ySpan H₁) =
          (xSpan H₁ - ySpan H₁) ^ 2 := by ring1
        omega
      rw [hsum1, hs, h2q2] at ham; rw [hc₁, hq1] at hle ⊢; omega
    · have hqpos : 2 ≤ q := by
        by_contra h; rcases (show q = 0 ∨ q = 1 by omega) with rfl | rfl <;> omega
      have hs : sNat (n - 1) = 2 * q + 1 := (ceil_two_sqrt_eq_iff (by omega)).mpr
        ⟨by omega, by
          rw [hq2, add_tsub_cancel_right, show (2 * q) ^ 2 = 4 * (q * q) by ring1,
            show q * (q + 1) = q * q + q by ring1]; omega,
          by rw [hq2, show (2 * q + 1) ^ 2 = 4 * (q * (q + 1)) + 1 by ring1]; omega⟩
      have ham : 4 * (xSpan H₁ * ySpan H₁) + 1 ≤ (xSpan H₁ + ySpan H₁) ^ 2 := by
        have hne' : xSpan H₁ ≠ ySpan H₁ := by omega
        set a := xSpan H₁; set b := ySpan H₁; rcases lt_or_gt_of_ne hne' with h | h
        · obtain ⟨d, hd⟩ : ∃ d, b = a + 1 + d := ⟨b - a - 1, by omega⟩
          rw [hd, show (a + (a + 1 + d)) ^ 2 =
            4 * (a * (a + 1 + d)) + 1 + (d ^ 2 + 2 * d) by ring1]; omega
        · obtain ⟨d, hd⟩ : ∃ d, a = b + 1 + d := ⟨a - b - 1, by omega⟩
          rw [hd, show (b + 1 + d + b) ^ 2 =
            4 * ((b + 1 + d) * b) + 1 + (d ^ 2 + 2 * d) by ring1]; omega
      rw [hsum1, hs, show (2 * q + 1) ^ 2 = 4 * (q * (q + 1)) + 1 by ring1] at ham
      rw [hc₁, hq2] at hle ⊢; omega
  have hrect := (card_eq_xSpan_mul_ySpan_iff h₁.2.1.1).mp hfull
  rcases h₂.2.1.1 with ⟨⟨a, b⟩, hab⟩
  have hab_not1 : (a, b) ∉ H₁ := disjoint_right.mp (hole_disjoint_of_ne h₁ h₂ hne) hab
  have ha_in := mem_xMin_le h₂.2.1.1 hab
  have ha_ax := mem_le_xMax h₂.2.1.1 hab
  have hb_in := mem_yMin_le h₂.2.1.1 hab
  have hb_ax := mem_le_yMax h₂.2.1.1 hab
  have hxF : (xSpan F : ℤ) = xMax F hF.1 - xMin F hF.1 + 1 := xSpan_eq hF.1
  have hyF : (ySpan F : ℤ) = yMax F hF.1 - yMin F hF.1 + 1 := ySpan_eq hF.1
  have hx1 := xSpan_eq h₁.2.1.1; have hy1 := ySpan_eq h₁.2.1.1
  have hxm1 : xMin H₁ h₁.2.1.1 ≤ xMax H₁ h₁.2.1.1 := min'_le _ _ (max'_mem _ _)
  have hym1 : yMin H₁ h₁.2.1.1 ≤ yMax H₁ h₁.2.1.1 := min'_le _ _ (max'_mem _ _)
  have memH1 : ∀ x y : ℤ, xMin H₁ h₁.2.1.1 ≤ x → x ≤ xMax H₁ h₁.2.1.1 →
      yMin H₁ h₁.2.1.1 ≤ y → y ≤ yMax H₁ h₁.2.1.1 → (x, y) ∈ H₁ := fun x y g1 g2 g3 g4 => by
    rw [hrect]; exact mem_product.mpr ⟨mem_Icc.mpr ⟨g1, g2⟩, mem_Icc.mpr ⟨g3, g4⟩⟩
  have hadj_ex : ∃ u ∈ H₁, Adj4 u (a, b) := by
    by_cases hwx : xSpan F - 2 = xSpan H₁
    · have hwy : ySpan F - 2 ≤ ySpan H₁ + 1 := by omega
      have ha1 : xMin H₁ h₁.2.1.1 ≤ a ∧ a ≤ xMax H₁ h₁.2.1.1 := ⟨by omega, by omega⟩
      by_cases hbl : b < yMin H₁ h₁.2.1.1
      · refine ⟨(a, yMin H₁ h₁.2.1.1), memH1 _ _ ha1.1 ha1.2 le_rfl (by omega), ?_⟩
        rw [adj4_cases]; right; right; right; exact Prod.ext rfl (by dsimp; omega)
      · have hbr : b = yMax H₁ h₁.2.1.1 + 1 := by
          by_contra hne'
          exact hab_not1 (memH1 a b ha1.1 ha1.2 (by omega) (by omega))
        refine ⟨(a, yMax H₁ h₁.2.1.1), memH1 _ _ ha1.1 ha1.2 (by omega) le_rfl, ?_⟩
        rw [adj4_cases]; right; right; left; exact Prod.ext rfl (by dsimp; omega)
    · have hwy : ySpan F - 2 = ySpan H₁ := by omega
      have hb1 : yMin H₁ h₁.2.1.1 ≤ b ∧ b ≤ yMax H₁ h₁.2.1.1 := ⟨by omega, by omega⟩
      by_cases hal : a < xMin H₁ h₁.2.1.1
      · refine ⟨(xMin H₁ h₁.2.1.1, b), memH1 _ _ le_rfl (by omega) hb1.1 hb1.2, ?_⟩
        rw [adj4_cases]; right; left; exact Prod.ext (by dsimp; omega) rfl
      · have har : a = xMax H₁ h₁.2.1.1 + 1 := by
          by_contra hne'
          exact hab_not1 (memH1 a b (by omega) (by omega) hb1.1 hb1.2)
        refine ⟨(xMax H₁ h₁.2.1.1, b), memH1 _ _ (by omega) le_rfl hb1.1 hb1.2, ?_⟩
        rw [adj4_cases]; left; exact Prod.ext (by dsimp; omega) rfl
  rcases hadj_ex with ⟨u, hu1, huab⟩
  exact disjoint_right.mp h₂.1 hab (hole_adj_mem_polyomino h₁ hu1 hab_not1 huab)

private lemma multiHoleFormula_eq {n : ℕ} :
    multiHoleFormula n =
      @ite ℕ (IsQuarterSquare (n - 1)) (Classical.propDecidable _)
        (2 * sNat (n - 1) + 7) (sNat (n + 2) + sNat (n - 1) + 5) := rfl

private lemma sNat_add_three_step {n : ℕ} (hn : 7 ≤ n) :
    sNat (n + 2) = sNat (n - 1) ∨ sNat (n + 2) = sNat (n - 1) + 1 := by
  have hge : sNat (n - 1) ≤ sNat (n + 2) := by
    rw [ceil_two_sqrt_le_iff]
    have := ceil_two_sqrt_le_iff.mp (le_rfl : sNat (n + 2) ≤ sNat (n + 2))
    omega
  have hs5 : 5 ≤ sNat (n - 1) := by
    by_contra h; have := ceil_two_sqrt_le_iff.mp (show sNat (n - 1) ≤ 4 by omega); omega
  have hle : sNat (n + 2) ≤ sNat (n - 1) + 1 := by
    rw [ceil_two_sqrt_le_iff]
    have hh := ceil_two_sqrt_le_iff.mp (le_rfl : sNat (n - 1) ≤ sNat (n - 1))
    have hsq' : (sNat (n - 1) + 1) ^ 2 = sNat (n - 1) ^ 2 + 2 * sNat (n - 1) + 1 := by ring1
    have h4 : 4 * (n + 2) = 4 * (n - 1) + 12 := by omega
    change 4 * (n + 2) ≤ (sNat (n - 1) + 1) ^ 2
    change 4 * (n - 1) ≤ sNat (n - 1) ^ 2 at hh
    rcases eq_or_lt_of_le hs5 with h5 | hs6
    · rw [← h5] at hh ⊢; norm_num at hh ⊢; omega
    · rw [h4, hsq']; omega
  omega

private lemma make_two_holes (n : ℕ) (F H₁ H₂ : Finset (ℤ × ℤ))
    (h1F : H₁ ⊆ F) (h2F : H₂ ⊆ F) (hd12 : Disjoint H₁ H₂)
    (hsep : ∀ u ∈ H₁, ∀ v, Adj4 u v → v ∉ H₂)
    (h1P : IsPolyomino H₁) (h2P : IsPolyomino H₂) (hPP : IsPolyomino (F \ (H₁ ∪ H₂)))
    (hb1 : ∀ u ∈ H₁, ∀ v, Adj4 u v → v ∈ F) (hb2 : ∀ u ∈ H₂, ∀ v, Adj4 u v → v ∈ F)
    (hsum : H₁.card + H₂.card = n) (hcard : F.card - n = multiHoleFormula n) :
    multiHoleFormula n ∈ multiHoleSizes n := by
  classical
  let P := F \ (H₁ ∪ H₂)
  have hne : H₁ ≠ H₂ := by
    rintro rfl; rcases h1P.1 with ⟨p, hp⟩; exact disjoint_left.mp hd12 hp hp
  have hh1 : IsHole P H₁ := ⟨sdiff_disjoint.mono_right subset_union_left,
    h1P, fun u hu v huv => if hv : v ∈ H₁ then Or.inl hv else Or.inr (mem_sdiff.mpr
      ⟨hb1 u hu v huv, fun h => (mem_union.mp h).elim hv (hsep u hu v huv)⟩)⟩
  have hh2 : IsHole P H₂ := ⟨sdiff_disjoint.mono_right subset_union_right,
    h2P, fun u hu v huv => if hv : v ∈ H₂ then Or.inl hv else Or.inr (mem_sdiff.mpr
      ⟨hb2 u hu v huv, fun h => (mem_union.mp h).elim
        (fun hv1 => hsep v hv1 u (adj4_symm huv) hu) hv⟩)⟩
  refine ⟨P, {H₁, H₂}, hPP, fun H hH => ?_, by rw [card_pair hne], by rw [sum_pair hne, hsum], ?_⟩
  · rcases mem_insert.mp hH with rfl | hH
    · exact hh1
    · exact mem_singleton.mp hH ▸ hh2
  · rw [card_sdiff_of_subset (union_subset h1F h2F), card_union_of_disjoint hd12, hsum, hcard]

private lemma unit_polyomino (p : ℤ × ℤ) : IsPolyomino {p} :=
  ⟨⟨p, mem_singleton_self p⟩, fun _ ha _ hb => by
    rw [mem_singleton.mp ha, mem_singleton.mp hb]⟩

private lemma rect_polyomino (x₀ : ℤ) (w l : ℕ) (hw : 1 ≤ w) (hl : 1 ≤ l) :
    IsPolyomino (Ico x₀ (x₀ + w) ×ˢ Ico (0 : ℤ) l) := by
  have hmem : ∀ a b : ℤ, x₀ ≤ a → a < x₀ + w → 0 ≤ b → b < l →
      (a, b) ∈ Ico x₀ (x₀ + w) ×ˢ Ico (0 : ℤ) l := fun _ _ g1 g2 g3 g4 =>
    mem_product.mpr ⟨mem_Ico.mpr ⟨g1, g2⟩, mem_Ico.mpr ⟨g3, g4⟩⟩
  have h0 : (x₀, (0 : ℤ)) ∈ Ico x₀ (x₀ + w) ×ˢ Ico (0 : ℤ) l :=
    hmem _ _ le_rfl (by omega) le_rfl (by omega)
  refine ⟨⟨(x₀, 0), h0⟩, isFourConnected_of_root h0 fun ⟨a, b⟩ h => ?_⟩
  simp only [mem_product, mem_Ico] at h
  exact (walk4_horiz h.1.1 fun x _ _ => hmem x 0 (by omega) (by omega) le_rfl
    (by omega)).trans (walk4_vert h.2.1 fun y _ _ => hmem a y h.1.1 h.1.2
      (by omega) (by omega))

private lemma multiHoleFormula_mem_qs (n : ℕ) (hn : 2 ≤ n) (hq : IsQuarterSquare (n - 1)) :
    multiHoleFormula n ∈ multiHoleSizes n := by
  classical
  have hif : multiHoleFormula n = 2 * sNat (n - 1) + 7 := by
    rw [multiHoleFormula_eq, if_pos hq]
  rcases quasiSquare_params (show 1 ≤ n - 1 by omega) with ⟨_, hwl, hl1, hlw, _, _, hhi⟩
  set s := sNat (n - 1); set w := (s + 1) / 2; set l := s / 2; have harea : w * l = n - 1 := by
    rcases (isQuarterSquare_iff_sNat (show 1 ≤ n - 1 by omega)).mp hq with h1 | h2
    · have he : s % 2 = 0 := by
        by_contra ho; have : s % 2 = 1 := by omega
        obtain ⟨t, ht⟩ : ∃ t, s = 2 * t + 1 := ⟨s / 2, by omega⟩
        have : (2 * t + 1) ^ 2 = 4 * (t * t + t) + 1 := by ring1
        rw [show sNat (n - 1) = 2 * t + 1 from ht] at h1; omega
      have hwq : w = l := by omega
      have hsq : 4 * (l * l) = (2 * l) * (2 * l) := by ring1
      rw [show sNat (n - 1) = 2 * l by omega, sq, ← hsq] at h1
      rw [hwq]; clear_value w l s; omega
    · have ho : s % 2 = 1 := by
        by_contra he; have : s % 2 = 0 := by omega
        obtain ⟨t, ht⟩ : ∃ t, s = 2 * t := ⟨s / 2, by omega⟩
        have : (2 * t) ^ 2 = 4 * (t * t) := by ring1
        rw [show sNat (n - 1) = 2 * t from ht] at h2; omega
      have hwq : w = l + 1 := by omega
      have hs2 : (2 * l + 1) ^ 2 = 4 * ((l + 1) * l) + 1 := by ring1
      rw [show sNat (n - 1) = 2 * l + 1 by omega, hs2] at h2
      rw [hwq]; clear_value w l s; omega
  let H₁ := Ico (0 : ℤ) w ×ˢ Ico (0 : ℤ) l
  let H₂ : Finset (ℤ × ℤ) := {((w : ℤ) - 1, (l : ℤ) + 1)}
  let cap : Finset (ℤ × ℤ) :=
    {((w : ℤ) - 2, (l : ℤ) + 1), ((w : ℤ) - 1, (l : ℤ) + 1), ((w : ℤ), (l : ℤ) + 1),
     ((w : ℤ) - 2, (l : ℤ) + 2), ((w : ℤ) - 1, (l : ℤ) + 2)}
  let base := Icc (-1 : ℤ) w ×ˢ Icc (-1 : ℤ) l
  let F := (base ∪ cap).erase ((-1 : ℤ), (-1 : ℤ))
  have h1F : H₁ ⊆ F := fun p h => by
    rcases p with ⟨x, y⟩
    simp only [H₁, F, base, mem_erase, ne_eq, Prod.mk.injEq, mem_union,
      mem_product, mem_Ico, mem_Icc] at h ⊢; omega
  have h2F : H₂ ⊆ F := fun p h => by
    rcases p with ⟨x, y⟩
    simp only [H₂, F, cap, mem_erase, ne_eq, Prod.mk.injEq, mem_union,
      mem_singleton, mem_insert] at h ⊢; omega
  have hd12 : Disjoint H₁ H₂ := by
    rw [disjoint_right]; intro ⟨x, y⟩ h2 h1
    simp only [H₁, H₂, mem_singleton, mem_product, mem_Ico, Prod.mk.injEq] at h1 h2; omega
  have hFcard : F.card = (w + 2) * (l + 2) + 4 := by
    have hm : ((-1 : ℤ), (-1 : ℤ)) ∈ base ∪ cap := mem_union_left _ (by
      simp only [base, mem_product, mem_Icc]; omega)
    have hdb : Disjoint base cap := by
      rw [disjoint_right]; intro ⟨x, y⟩ hc hb
      simp only [base, cap, mem_product, mem_Icc, mem_insert,
        mem_singleton, Prod.mk.injEq] at hc hb; omega
    have hcap : cap.card = 5 := by
      have ni : ∀ {a : ℤ × ℤ} {T : Finset (ℤ × ℤ)}, a ∉ T → (insert a T).card = T.card + 1 :=
        fun h => card_insert_of_notMem h
      dsimp only [cap]
      rw [ni (by simp only [mem_insert, mem_singleton, Prod.mk.injEq]; omega),
        ni (by simp only [mem_insert, mem_singleton, Prod.mk.injEq]; omega),
        ni (by simp only [mem_insert, mem_singleton, Prod.mk.injEq]; omega),
        ni (by simp only [mem_singleton, Prod.mk.injEq]; omega),
        card_singleton]
    have hbase : base.card = (w + 2) * (l + 2) := by
      simp only [base, card_product, Int.card_Icc]
      have h1 : ((w : ℤ) + 1 - -1).toNat = w + 2 := by omega
      have h2 : ((l : ℤ) + 1 - -1).toNat = l + 2 := by omega
      rw [h1, h2]
    rw [card_erase_of_mem hm, card_union_of_disjoint hdb, hbase, hcap]; omega
  have hl1_i : (1 : ℤ) ≤ l := by exact_mod_cast hl1
  have hlw_i : (l : ℤ) ≤ w := by exact_mod_cast hlw
  have hPP : IsPolyomino (F \ (H₁ ∪ H₂)) := by
    let P := F \ (H₁ ∪ H₂)
    clear_value w l s
    have memP_top : ∀ x : ℤ, -1 ≤ x → x ≤ w → (x, (l : ℤ)) ∈ P := fun x g1 g2 => by
      simp only [P, F, base, H₁, H₂, mem_sdiff, mem_erase, mem_union,
        mem_product, mem_Icc, mem_Ico, mem_singleton,
        ne_eq, Prod.mk.injEq]; omega
    have hr : ((-1 : ℤ), (l : ℤ)) ∈ P := memP_top (-1) le_rfl (by omega)
    have notH : ∀ x y : ℤ, (x, y) ∉ H₁ ∪ H₂ ↔
        ¬(0 ≤ x ∧ x < w ∧ 0 ≤ y ∧ y < l) ∧ ¬(x = (w : ℤ) - 1 ∧ y = (l : ℤ) + 1) := fun _ _ => by
      simp only [H₁, H₂, mem_union, mem_product, mem_Ico, mem_singleton, Prod.mk.injEq,
        not_or, and_assoc]
    have inCap : ∀ x y : ℤ, (x, y) ∈ cap → ¬(x = -1 ∧ y = -1) →
        ¬(x = (w : ℤ) - 1 ∧ y = (l : ℤ) + 1) → (x, y) ∈ P := fun x y hc hn1 hn2 =>
      mem_sdiff.mpr ⟨mem_erase.mpr ⟨by simpa [Prod.mk.injEq] using hn1,
        mem_union_right _ hc⟩, (notH x y).mpr ⟨fun h => by
          simp only [cap, mem_insert, mem_singleton, Prod.mk.injEq] at hc
          omega, hn2⟩⟩
    have wR : ∀ y : ℤ, -1 ≤ y → y ≤ l + 1 → ((w : ℤ), y) ∈ P := fun y g1 g2 => by
      by_cases hyl : y ≤ l
      · exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨by simp,
          mem_union_left _ (by simp [base]; omega)⟩, (notH _ _).mpr ⟨by omega, by omega⟩⟩
      · have : y = (l : ℤ) + 1 := by omega
        subst this; exact inCap _ _ (by simp [cap]) (by omega) (by omega)
    have wL : ∀ y : ℤ, 0 ≤ y → y ≤ l → ((-1 : ℤ), y) ∈ P := fun y g1 g2 => by
      simp only [P, F, base, H₁, H₂, mem_sdiff, mem_erase, mem_union,
        mem_product, mem_Icc, mem_Ico, mem_singleton,
        ne_eq, Prod.mk.injEq]; omega
    have wB : ∀ x : ℤ, 0 ≤ x → x ≤ w → (x, (-1 : ℤ)) ∈ P := fun x g1 g2 => by
      simp only [P, F, base, H₁, H₂, mem_sdiff, mem_erase, mem_union,
        mem_product, mem_Icc, mem_Ico, mem_singleton,
        ne_eq, Prod.mk.injEq]; omega
    have hcap1 : ((w : ℤ) - 2, (l : ℤ) + 1) ∈ P :=
      inCap _ _ (by simp [cap]) (by omega) (by omega)
    have hcap2 : ((w : ℤ) - 2, (l : ℤ) + 2) ∈ P :=
      inCap _ _ (by simp [cap]) (by omega) (by omega)
    have hcap3 : ((w : ℤ) - 1, (l : ℤ) + 2) ∈ P :=
      inCap _ _ (by simp [cap]) (by omega) (by omega)
    have p_c1 : Walk4 P
        ((-1 : ℤ), (l : ℤ)) ((w : ℤ) - 2, (l : ℤ) + 1) :=
      (walk4_horiz (by omega) fun x g1 g2 => memP_top x g1 (by omega)).tail
        ⟨memP_top (w - 2) (by omega) (by omega), hcap1,
          adj4_cases.mpr (Or.inr (Or.inr (Or.inl rfl)))⟩
    refine ⟨⟨(-1, l), hr⟩, isFourConnected_of_root hr fun ⟨x, y⟩ hp => ?_⟩
    by_cases hy_top : y = (l : ℤ)
    · subst hy_top
      have hx : -1 ≤ x ∧ x ≤ w := by
        simp only [F, base, cap, mem_sdiff, mem_erase, mem_union,
          mem_product, mem_Icc, mem_insert, mem_singleton,
          Prod.mk.injEq] at hp; omega
      exact walk4_horiz hx.1 fun t g1 g2 => memP_top t g1 (by omega)
    · by_cases hx_r : x = (w : ℤ)
      · subst hx_r
        have hy : -1 ≤ y ∧ y ≤ l + 1 := by
          simp only [F, base, cap, mem_sdiff, mem_erase, mem_union,
            mem_product, mem_Icc, mem_insert, mem_singleton,
            Prod.mk.injEq] at hp; omega
        exact (walk4_horiz (by omega) memP_top).trans
          (walk4_vert_any fun t g1 g2 => wR t (by omega) (by omega))
      · by_cases hy_b : y = -1
        · subst hy_b
          have hx : 0 ≤ x ∧ x ≤ w := by
            rcases mem_erase.mp (mem_sdiff.mp hp).1 with ⟨hne', hbc⟩
            have hxne : x ≠ -1 := fun e => hne' (Prod.ext e rfl)
            simp only [base, cap, mem_union, mem_product, mem_Icc,
              mem_insert, mem_singleton, Prod.mk.injEq] at hbc; omega
          exact ((walk4_horiz (by omega) memP_top).trans
            (walk4_vert_any fun t g1 g2 => wR t (by omega) (by omega))).trans
            (walk4_horiz_any fun t g1 g2 => wB t (by omega) (by omega))
        · by_cases hx_l : x = -1 ∧ y ≤ (l : ℤ)
          · rcases hx_l with ⟨rfl, hyl⟩
            have hy0 : 0 ≤ y := by
              simp only [F, base, cap, mem_sdiff, mem_erase, mem_union,
                mem_product, mem_Icc, mem_insert, mem_singleton,
                ne_eq, Prod.mk.injEq] at hp; omega
            exact walk4_vert_any fun t g1 g2 => wL t (by omega) (by omega)
          · have hcap_cases : (x = w - 2 ∧ y = l + 1) ∨ (x = w - 2 ∧ y = l + 2) ∨
                (x = w - 1 ∧ y = l + 2) := by
              rcases mem_sdiff.mp hp with ⟨hF, hnH⟩
              rcases mem_union.mp (mem_erase.mp hF).2 with hb | hc
              · simp only [base, mem_product, mem_Icc] at hb
                exact (hnH (mem_union_left _
                  (by simp only [H₁, mem_product, mem_Ico]; omega))).elim
              · have hn2 : ¬(x = w - 1 ∧ y = l + 1) := fun e =>
                  hnH (mem_union_right _ (by simp [H₂, e.1, e.2]))
                simp only [cap, mem_insert, mem_singleton, Prod.mk.injEq] at hc
                rcases hc with hc | hc | hc | hc | hc <;> omega
            rcases hcap_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact p_c1
            · exact p_c1.tail ⟨hcap1, hcap2,
                adj4_cases.mpr (Or.inr (Or.inr (Or.inl (Prod.ext (by simp; try omega)
                  (by simp; try omega)))))⟩
            · exact (p_c1.tail ⟨hcap1, hcap2,
                adj4_cases.mpr (Or.inr (Or.inr (Or.inl (Prod.ext (by simp; try omega)
                  (by simp; try omega)))))⟩).tail
                ⟨hcap2, hcap3, adj4_cases.mpr (Or.inl (Prod.ext (by simp; try omega)
                  (by simp; try omega)))⟩
  refine make_two_holes n F H₁ H₂ h1F h2F hd12 ?_
    (by simpa [H₁] using rect_polyomino 0 w l (by omega) hl1)
    (unit_polyomino _) hPP ?_ ?_ ?_ ?_
  · intro ⟨a, b⟩ h1 ⟨c, d⟩ hadj h2
    simp only [H₁, H₂, mem_product, mem_Ico, mem_singleton,
      Prod.mk.injEq, Adj4] at h1 h2 hadj; omega
  · intro ⟨a, b⟩ h1 ⟨c, d⟩ hadj
    simp only [H₁, F, base, mem_erase, mem_union, mem_product,
      mem_Ico, mem_Icc, ne_eq, Prod.mk.injEq, Adj4] at h1 hadj ⊢; omega
  · intro ⟨a, b⟩ h2 ⟨c, d⟩ hadj
    simp only [H₂, F, base, cap, mem_erase, mem_union, mem_product,
      mem_Icc, mem_insert, mem_singleton, ne_eq, Prod.mk.injEq] at h2 ⊢
    rw [adj4_cases] at hadj
    rcases hadj with h | h | h | h <;> (simp only [Prod.mk.injEq] at h; omega)
  · simp only [H₁, H₂, card_product, Int.card_Ico, card_singleton,
      sub_zero, Int.toNat_natCast]; omega
  · rw [hFcard, hif, show (w + 2) * (l + 2) = w * l + 2 * (w + l) + 4 by ring1, hwl]; omega

private lemma multiHoleFormula_mem_small (n : ℕ) (hq : ¬ IsQuarterSquare (n - 1))
    (hif : multiHoleFormula n = sNat (n + 2) + sNat (n - 1) + 5) (hsmall : n = 4 ∨ n = 6) :
    multiHoleFormula n ∈ multiHoleSizes n := by
  classical
  let w₁ : ℕ := if n = 4 then 1 else 2
  let F := ((Icc (-1 : ℤ) ((w₁ : ℤ) + 2) ×ˢ Icc (-1 : ℤ) 2).erase
    ((-1 : ℤ), (-1 : ℤ))).erase (((w₁ : ℤ) + 2, (-1 : ℤ)))
  let H₁ := Ico (0 : ℤ) w₁ ×ˢ Ico (0 : ℤ) 2
  let H₂ := Ico ((w₁ : ℤ) + 1) ((w₁ : ℤ) + 2) ×ˢ Ico (0 : ℤ) 2
  have hw₁ : 1 ≤ w₁ := by dsimp [w₁]; split_ifs <;> omega
  have h1F : H₁ ⊆ F := fun p h => by
    rcases p with ⟨x, y⟩
    simp only [H₁, F, mem_erase, mem_product, mem_Ico, mem_Icc, ne_eq, Prod.mk.injEq] at h ⊢; omega
  have h2F : H₂ ⊆ F := fun p h => by
    rcases p with ⟨x, y⟩
    simp only [H₂, F, mem_erase, mem_product, mem_Ico, mem_Icc, ne_eq, Prod.mk.injEq] at h ⊢; omega
  have hd12 : Disjoint H₁ H₂ := by
    rw [disjoint_left]; intro ⟨x, y⟩ h1 h2
    simp only [H₁, H₂, mem_product, mem_Ico] at h1 h2; omega
  have hPP : IsPolyomino (F \ (H₁ ∪ H₂)) := by
    let P := F \ (H₁ ∪ H₂)
    have htop : ∀ x : ℤ, -1 ≤ x → x ≤ w₁ + 2 → (x, (2 : ℤ)) ∈ P := fun x g1 g2 => by
      simp only [P, F, H₁, H₂, mem_sdiff, mem_erase, mem_union,
        mem_product, mem_Icc, mem_Ico, ne_eq, Prod.mk.injEq]; omega
    have hcol : ∀ c : ℤ, (c = -1 ∨ c = w₁ ∨ c = w₁ + 2) → ∀ y : ℤ, 0 ≤ y → y ≤ 2 →
        (c, y) ∈ P := fun c hc y g1 g2 => by
      simp only [P, F, H₁, H₂, mem_sdiff, mem_erase, mem_union,
        mem_product, mem_Icc, mem_Ico, ne_eq, Prod.mk.injEq]; omega
    have hbot : ∀ x : ℤ, 0 ≤ x → x ≤ w₁ + 1 → (x, (-1 : ℤ)) ∈ P := fun x g1 g2 => by
      simp only [P, F, H₁, H₂, mem_sdiff, mem_erase, mem_union,
        mem_product, mem_Icc, mem_Ico, ne_eq, Prod.mk.injEq]; omega
    have hr : ((-1 : ℤ), (2 : ℤ)) ∈ P := htop (-1) le_rfl (by omega)
    refine ⟨⟨(-1, 2), hr⟩, isFourConnected_of_root hr ?_⟩
    rintro ⟨x, y⟩ hp
    by_cases hy2 : y = 2
    · subst hy2
      have : -1 ≤ x ∧ x ≤ w₁ + 2 := by
        simp only [F, mem_sdiff, mem_erase, mem_product, mem_Icc] at hp; omega
      exact walk4_horiz this.1 fun t g1 g2 => htop t g1 (by omega)
    · by_cases hym : y = -1
      · subst hym
        have hx : 0 ≤ x ∧ x ≤ w₁ + 1 := by
          rcases mem_erase.mp (mem_sdiff.mp hp).1 with ⟨h2, hp'⟩
          rcases mem_erase.mp hp' with ⟨h1, hb⟩
          simp only [mem_product, mem_Icc] at hb
          exact ⟨by by_contra; exact h1 (Prod.ext (by omega) rfl),
            by by_contra; exact h2 (Prod.ext (by omega) rfl)⟩
        have hm : ((w₁ : ℤ), (-1 : ℤ)) ∈ P := hbot w₁ (by omega) (by omega)
        exact (((walk4_horiz (by omega) fun t g1 g2 => htop t g1 (by omega)).trans
          (walk4_vert_any fun t g1 g2 => hcol w₁ (Or.inr (Or.inl rfl)) t
            (by omega) (by omega))).tail
          ⟨hcol w₁ (Or.inr (Or.inl rfl)) 0 le_rfl (by omega), hm,
            adj4_cases.mpr (Or.inr (Or.inr (Or.inr rfl)))⟩).trans
          (walk4_horiz_any fun t g1 g2 => hbot t (by omega) (by omega))
      · have hc : (x = -1 ∨ x = w₁ ∨ x = w₁ + 2) ∧ 0 ≤ y ∧ y ≤ 2 := by
          simp only [F, H₁, H₂, mem_sdiff, mem_erase, mem_union,
            mem_product, mem_Icc, mem_Ico, ne_eq, Prod.mk.injEq] at hp
          omega
        exact (walk4_horiz (by omega) fun t g1 g2 => htop t g1 (by omega)).trans
          (walk4_vert_any fun t g1 g2 => hcol x hc.1 t (by omega) (by omega))
  have hFcard : F.card = 4 * (w₁ + 4) - 2 := by
    let B := Icc (-1 : ℤ) ((w₁ : ℤ) + 2) ×ˢ Icc (-1 : ℤ) 2
    have h1 : ((-1 : ℤ), (-1 : ℤ)) ∈ B := by
      simp only [B, mem_product, mem_Icc]; omega
    have h2 : ((w₁ : ℤ) + 2, (-1 : ℤ)) ∈ B.erase (-1, -1) := by
      simp only [B, mem_erase, mem_product, mem_Icc, ne_eq, Prod.mk.injEq]; omega
    change ((B.erase (-1, -1)).erase (w₁ + 2, -1)).card = _
    rw [card_erase_of_mem h2, card_erase_of_mem h1]; simp only [B, card_product, Int.card_Icc]
    have : ((w₁ : ℤ) + 2 + 1 - -1).toNat = w₁ + 4 := by omega
    rw [this]; simp; omega
  have hform_val : multiHoleFormula n = if n = 4 then 14 else 16 := by
    rw [hif]; rcases hsmall with rfl | rfl
    · have a : sNat 6 = 5 := (ceil_two_sqrt_eq_iff (by omega)).mpr ⟨by omega, by norm_num,
        by norm_num⟩
      have b : sNat 3 = 4 := (ceil_two_sqrt_eq_iff (by omega)).mpr ⟨by omega, by norm_num,
        by norm_num⟩
      simp [a, b]
    · have a : sNat 8 = 6 := (ceil_two_sqrt_eq_iff (by omega)).mpr ⟨by omega, by norm_num,
        by norm_num⟩
      have b : sNat 5 = 5 := (ceil_two_sqrt_eq_iff (by omega)).mpr ⟨by omega, by norm_num,
        by norm_num⟩
      simp [a, b]
  refine make_two_holes n F H₁ H₂ h1F h2F hd12 ?_
    (by simpa [H₁] using rect_polyomino 0 w₁ 2 hw₁ (by omega))
    (by simpa [H₂, add_assoc] using rect_polyomino ((w₁ : ℤ) + 1) 1 2 (by omega) (by omega))
    hPP ?_ ?_ ?_ ?_
  · intro ⟨a, b⟩ h1 ⟨c, d⟩ hadj h2
    simp only [H₁, H₂, mem_product, mem_Ico, Adj4] at h1 h2 hadj; omega
  · intro ⟨a, b⟩ h1 ⟨c, d⟩ hadj
    simp only [H₁, F, mem_erase, mem_product, mem_Ico, mem_Icc,
      ne_eq, Prod.mk.injEq, Adj4] at h1 hadj ⊢; omega
  · intro ⟨a, b⟩ h2 ⟨c, d⟩ hadj
    simp only [H₂, F, mem_erase, mem_product, mem_Ico, mem_Icc,
      ne_eq, Prod.mk.injEq, Adj4] at h2 hadj ⊢; omega
  · simp only [H₁, H₂, card_product, Int.card_Ico]
    rcases hsmall with rfl | rfl <;> simp [w₁]
  · rw [hFcard, hform_val]
    rcases hsmall with rfl | rfl <;> simp [w₁]

private lemma multiHoleFormula_mem_lpocket (n : ℕ) (hn7 : 7 ≤ n)
    (hif : multiHoleFormula n = sNat (n + 2) + sNat (n - 1) + 5)
    (hsame : sNat (n + 2) = sNat (n - 1)) :
    multiHoleFormula n ∈ multiHoleSizes n := by
  classical
  rcases quasiSquare_params (show 1 ≤ n + 2 by omega) with
    ⟨_, hwl, _, hlw, _, hn_lo, hn_hi⟩
  set s := sNat (n + 2); set w := (s + 1) / 2; set l := s / 2; have hs6 : 6 ≤ s := by
    by_contra h; have := ceil_two_sqrt_le_iff.mp (show sNat (n + 2) ≤ 5 by omega); omega
  have hl3 : 3 ≤ l := by omega
  have hlr2 : 4 ≤ l ∨ 2 ≤ (n + 2) - w * (l - 1) := by
    by_contra hc
    have hlo : (s - 1) ^ 2 < 4 * (n - 1) :=
      ((ceil_two_sqrt_eq_iff (by omega)).mp hsame.symm).2.1
    change ¬(4 ≤ s / 2 ∨ 2 ≤ n + 2 - (s + 1) / 2 * (s / 2 - 1)) at hc
    rcases (show s = 6 ∨ s = 7 by omega) with hs | hs <;>
      (rw [hs] at hlo hc; norm_num at hlo hc; omega)
  have hw3 : 3 ≤ w := by omega
  set r := (n + 2) - w * (l - 1); have hr1 : 1 ≤ r := by omega
  have hrw : r ≤ w := by
    have : w * (l - 1) + w = w * l := by
      rcases Nat.exists_eq_succ_of_ne_zero (show l ≠ 0 by omega) with ⟨l', hl'⟩
      rw [hl', show l'.succ - 1 = l' from rfl]; change w * l' + w = w * (l' + 1); ring1
    omega
  let pocket : Finset (ℤ × ℤ) := {(0, 0), (1, 0), (0, 1)}
  let H₂ : Finset (ℤ × ℤ) := {(0, 0)}
  let H₁ : Finset (ℤ × ℤ) := quasiHole w l r \ pocket
  let F : Finset (ℤ × ℤ) :=
    ((Icc (-1 : ℤ) w ×ˢ Ico (-1 : ℤ) l) ∪
      (Icc (-1 : ℤ) r ×ˢ {(l : ℤ)})).erase ((-1 : ℤ), (-1 : ℤ))
  have hpock_sub : pocket ⊆ quasiHole w l r := by
    intro ⟨x, y⟩ hp
    simp only [pocket, mem_insert, mem_singleton, Prod.mk.injEq] at hp
    rw [mem_quasiHole]; simp only; omega
  have hpock_card : pocket.card = 3 := by
    dsimp only [pocket]; rw [card_insert_of_notMem, card_pair] <;> simp
  have h1F : H₁ ⊆ F := fun p h => by
    rcases p with ⟨x, y⟩
    rcases mem_sdiff.mp h with ⟨hqh, _⟩
    rw [mem_quasiHole] at hqh
    simp only [F, mem_erase, mem_union, mem_product, mem_Icc,
      mem_Ico, mem_singleton, ne_eq, Prod.mk.injEq] at hqh ⊢; omega
  have h2F : H₂ ⊆ F := fun p h => by
    rcases p with ⟨x, y⟩
    simp only [H₂, F, mem_singleton, mem_erase, mem_union,
      mem_product, mem_Icc, mem_Ico, ne_eq, Prod.mk.injEq] at h ⊢; omega
  have hd12 : Disjoint H₁ H₂ := by
    rw [disjoint_right]; intro p hp h1
    rw [mem_singleton] at hp; subst hp; exact (mem_sdiff.mp h1).2 (by simp [pocket])
  have h1P : IsPolyomino H₁ := by
    clear_value r w l s; have mem1 : ∀ x y : ℤ, (x, y) ∈ H₁ ↔
        ((0 ≤ x ∧ x < w ∧ 0 ≤ y ∧ y < ((l - 1 : ℕ) : ℤ)) ∨
          (0 ≤ x ∧ x < r ∧ y = ((l - 1 : ℕ) : ℤ))) ∧
        ¬ ((x = 0 ∧ y = 0) ∨ (x = 1 ∧ y = 0) ∨ (x = 0 ∧ y = 1)) := by
      intro x y
      simp only [H₁, pocket, mem_sdiff, mem_quasiHole, mem_insert, mem_singleton, Prod.mk.injEq]
    obtain ⟨H₁', hH₁'⟩ : ∃ H₁', H₁ = H₁' := ⟨H₁, rfl⟩
    rw [hH₁'] at mem1 ⊢; have hl3i : (3 : ℤ) ≤ l := by exact_mod_cast hl3
    have hw3i : (3 : ℤ) ≤ w := by exact_mod_cast hw3
    have hr1i : (1 : ℤ) ≤ r := by exact_mod_cast hr1
    have hrwi : (r : ℤ) ≤ w := by exact_mod_cast hrw
    have hroot : ((1 : ℤ), (1 : ℤ)) ∈ H₁' := by rw [mem1]; omega
    refine ⟨⟨(1, 1), hroot⟩, isFourConnected_of_root hroot fun ⟨x, y⟩ hxy => ?_⟩
    rw [mem1] at hxy
    by_cases hy0 : y = 0
    · subst hy0
      exact (Relation.ReflTransGen.single
        ⟨hroot, (mem1 2 1).mpr (by omega),
          adj4_cases.mpr (Or.inl (Prod.ext (by simp) (by simp)))⟩).trans
        ((Relation.ReflTransGen.single ⟨(mem1 2 1).mpr (by omega), (mem1 2 0).mpr (by omega),
          adj4_cases.mpr (Or.inr (Or.inr (Or.inr (Prod.ext (by simp) (by simp)))))⟩).trans
          (walk4_horiz (by omega) fun t g1 g2 => (mem1 t 0).mpr (by omega)))
    · by_cases hy1 : y = 1
      · subst hy1
        exact walk4_horiz (by omega) fun t g1 g2 => (mem1 t 1).mpr (by omega)
      · exact ((Relation.ReflTransGen.single
          ⟨hroot, (mem1 1 2).mpr (by omega),
            adj4_cases.mpr (Or.inr (Or.inr (Or.inl (Prod.ext (by simp) (by simp)))))⟩).trans
          (Relation.ReflTransGen.single
            ⟨(mem1 1 2).mpr (by omega),
             (mem1 0 2).mpr (by omega),
              adj4_cases.mpr (Or.inr (Or.inl (Prod.ext (by simp) (by simp))))⟩)).trans
          ((walk4_vert (x := 0) (y₁ := 2) (y₂ := y) (by omega)
              fun t g1 g2 => (mem1 0 t).mpr (by omega)).trans
            (walk4_horiz (y := y) (x₁ := 0) (x₂ := x) (by omega)
              fun t g1 g2 => (mem1 t y).mpr (by omega)))
  have hPP : IsPolyomino (F \ (H₁ ∪ H₂)) := by
    clear_value r w l s
    let P := F \ (H₁ ∪ H₂)
    have memP : ∀ x y : ℤ, (x, y) ∈ P ↔
        ((x, y) ∈ F) ∧ ((x, y) ∉ quasiHole w l r ∨ (x = 1 ∧ y = 0) ∨ (x = 0 ∧ y = 1)) := by
      intro x y
      simp only [P, H₁, H₂, pocket, mem_sdiff, mem_union, mem_insert, mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨hF', hnot⟩
        refine ⟨hF', ?_⟩
        by_cases hq' : (x, y) ∈ quasiHole w l r
        · right; by_contra h2
          apply hnot
          by_cases h00 : x = 0 ∧ y = 0
          · exact Or.inr h00
          · exact Or.inl ⟨hq', fun hp' => by
              rcases hp' with h | h | h
              · exact h00 h
              · exact h2 (Or.inl h)
              · exact h2 (Or.inr h)⟩
        · exact Or.inl hq'
      · rintro ⟨hF', hq' | h10 | h01⟩
        · exact ⟨hF', fun h => h.elim (fun a => hq' a.1) fun ⟨e1, e2⟩ =>
            hq' (hpock_sub (by subst e1 e2; simp [pocket]))⟩
        · exact ⟨hF', fun h => h.elim (fun a => a.2 (Or.inr (Or.inl h10))) (by omega)⟩
        · exact ⟨hF', fun h => h.elim (fun a => a.2 (Or.inr (Or.inr h01))) (by omega)⟩
    have inF : ∀ x y : ℤ, (x, y) ≠ (-1, -1) →
        ((-1 ≤ x ∧ x ≤ w ∧ -1 ≤ y ∧ y < l) ∨ (-1 ≤ x ∧ x ≤ r ∧ y = l)) → (x, y) ∈ F := by
      intro x y hne' hor
      simp only [F, mem_erase, mem_union, mem_product, mem_Icc, mem_Ico, mem_singleton]
      exact ⟨hne', hor.imp (fun g => ⟨⟨g.1, g.2.1⟩, g.2.2⟩) (fun g => ⟨⟨g.1, g.2.1⟩, g.2.2⟩)⟩
    have hL : ∀ y : ℤ, 0 ≤ y → y ≤ l → ((-1 : ℤ), y) ∈ P := fun y g1 g2 =>
      (memP _ _).mpr ⟨inF _ _ (by intro h; injection h; omega) (by omega),
        Or.inl (by rw [mem_quasiHole]; simp only; omega)⟩
    have hT : ∀ x : ℤ, -1 ≤ x → x ≤ r → (x, (l : ℤ)) ∈ P := fun x g1 g2 =>
      (memP _ _).mpr ⟨inF _ _ (by intro h; injection h; omega) (by omega),
        Or.inl (by rw [mem_quasiHole]; simp only; omega)⟩
    have hS : ∀ x : ℤ, (r : ℤ) ≤ x → x ≤ w → (x, ((l - 1 : ℕ) : ℤ)) ∈ P := fun x g1 g2 =>
      (memP _ _).mpr ⟨inF _ _ (by intro h; injection h; omega) (by omega),
        Or.inl (by rw [mem_quasiHole]; simp only; omega)⟩
    have hR : ∀ y : ℤ, -1 ≤ y → y ≤ ((l - 1 : ℕ) : ℤ) → ((w : ℤ), y) ∈ P := fun y g1 g2 =>
      (memP _ _).mpr ⟨inF _ _ (by intro h; injection h; omega) (by omega),
        Or.inl (by rw [mem_quasiHole]; simp only; omega)⟩
    have hB : ∀ x : ℤ, 0 ≤ x → x ≤ w → (x, (-1 : ℤ)) ∈ P := fun x g1 g2 =>
      (memP _ _).mpr ⟨inF _ _ (by intro h; injection h; omega) (by omega),
        Or.inl (by rw [mem_quasiHole]; simp only; omega)⟩
    have hr' : ((-1 : ℤ), (l : ℤ)) ∈ P := hL l (by omega) le_rfl
    have w_step : Walk4 P
        ((-1 : ℤ), (l : ℤ)) ((r : ℤ), ((l - 1 : ℕ) : ℤ)) :=
      (walk4_horiz (by omega) hT).tail ⟨hT r (by omega) le_rfl, hS r le_rfl (by exact_mod_cast hrw),
        adj4_cases.mpr (Or.inr (Or.inr (Or.inr (Prod.ext (by simp; try omega) (by simp; try
          omega)))))⟩
    have w_bot : Walk4 P
        ((-1 : ℤ), (l : ℤ)) ((w : ℤ), (-1 : ℤ)) :=
      (w_step.trans (walk4_horiz (by exact_mod_cast hrw) hS)).trans
        (walk4_vert_any fun t g1 g2 => hR t (by omega) (by omega))
    refine ⟨⟨(-1, l), hr'⟩, isFourConnected_of_root hr' fun ⟨x, y⟩ hp => ?_⟩
    rcases (memP x y).mp hp with ⟨hpf, hnot | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · simp only [F, mem_erase, mem_union, mem_product, mem_Icc,
        mem_Ico, mem_singleton, ne_eq, Prod.mk.injEq] at hpf
      rw [mem_quasiHole] at hnot; simp only at hnot
      by_cases hx1 : x = -1
      · subst hx1; exact walk4_vert_any fun t g1 g2 => hL t (by omega) (by omega)
      · by_cases hyl : y = (l : ℤ)
        · subst hyl; exact walk4_horiz (by omega) fun t g1 g2 => hT t g1 (by omega)
        · by_cases hym : y = -1
          · subst hym
            exact w_bot.trans (walk4_horiz_any fun t g1 g2 => hB t (by omega) (by omega))
          · by_cases hys : y = ((l - 1 : ℕ) : ℤ)
            · subst hys
              exact w_step.trans (walk4_horiz (by omega) fun t g1 g2 => hS t g1 (by omega))
            · have hxw : x = (w : ℤ) := by omega
              subst hxw
              exact w_bot.trans (walk4_vert (by omega) fun t g1 g2 => hR t g1 (by omega))
    · exact (w_bot.trans (walk4_horiz_any fun t g1 g2 => hB t (by omega) (by omega))).tail
        ⟨hB 1 (by omega) (by omega), hp, adj4_cases.mpr (Or.inr (Or.inr (Or.inl (by simp))))⟩
    · exact (walk4_vert_any fun t g1 g2 => hL t (by omega) (by omega)).tail
        ⟨hL 1 (by omega) (by omega), hp, adj4_cases.mpr (Or.inl (by simp))⟩
  have hFcard : F.card = (w + 2) * (l + 1) + (r + 2) - 1 := by
    clear_value r w l s; have hm : ((-1 : ℤ), (-1 : ℤ)) ∈
        (Icc (-1 : ℤ) w ×ˢ Ico (-1 : ℤ) l) ∪
          (Icc (-1 : ℤ) r ×ˢ {(l : ℤ)}) :=
      mem_union_left _ (by
        simp only [mem_product, mem_Icc, mem_Ico]; omega)
    change (((Icc (-1 : ℤ) w ×ˢ Ico (-1 : ℤ) l) ∪
      (Icc (-1 : ℤ) r ×ˢ {(l : ℤ)})).erase (-1, -1)).card = _
    rw [card_erase_of_mem hm, card_union_of_disjoint]
    · simp only [card_product, Int.card_Icc, Int.card_Ico, card_singleton, mul_one]
      have h1 : ((w : ℤ) + 1 - -1).toNat = w + 2 := by omega
      have h2 : ((l : ℤ) - -1).toNat = l + 1 := by omega
      have h3 : ((r : ℤ) + 1 - -1).toNat = r + 2 := by omega
      rw [h1, h2, h3]
    · rw [disjoint_left]; intro p a b
      simp only [mem_product, mem_Ico, mem_singleton] at a b; omega
  refine make_two_holes n F H₁ H₂ h1F h2F hd12 ?_ h1P (unit_polyomino _) hPP ?_ ?_ ?_ ?_
  · intro ⟨a, b⟩ h1 ⟨c, d⟩ hadj h2
    rcases mem_sdiff.mp h1 with ⟨hqh, hnp⟩; rw [mem_quasiHole] at hqh
    simp only [H₂, mem_singleton, Adj4] at h2 hadj; rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
    exact hnp (by simp only [pocket, mem_insert, mem_singleton, Prod.mk.injEq]; omega)
  · intro ⟨a, b⟩ h1 ⟨c, d⟩ hadj
    rcases mem_sdiff.mp h1 with ⟨hqh, hnp⟩
    have h4 : (c = a + 1 ∧ d = b) ∨ (c = a - 1 ∧ d = b) ∨
        (c = a ∧ d = b + 1) ∨ (c = a ∧ d = b - 1) := by unfold Adj4 at hadj; omega
    simp only [F, mem_erase, mem_union, mem_product, mem_Icc, mem_Ico, mem_singleton,
      ne_eq, Prod.mk.injEq, not_and]
    have hl' : ((l - 1 : ℕ) : ℤ) = (l : ℤ) - 1 := by omega
    have hqh' := mem_quasiHole.mp hqh; rw [hl'] at hqh'
    rcases hqh' with hq1 | hq2 <;>
      rcases h4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      exact ⟨fun hc => by omega, by omega⟩
  · intro ⟨a, b⟩ h2 ⟨c, d⟩ hadj
    simp only [H₂, F, mem_erase, mem_union, mem_product,
      mem_Icc, mem_Ico, mem_singleton, ne_eq, Prod.mk.injEq,
      Adj4] at h2 hadj ⊢; omega
  · change (quasiHole w l r \ pocket).card + H₂.card = n
    rw [card_sdiff_of_subset hpock_sub, card_quasiHole, hpock_card]
    simp only [H₂, card_singleton]; omega
  · rw [hFcard, hif, ← hsame]
    have hmul : w * (l - 1) + w = w * l := by
      rw [mul_comm, ← Nat.add_one_mul, Nat.sub_add_cancel (by omega), mul_comm]
    have hr_eq : w * (l - 1) + r = n + 2 := by omega
    clear_value r w l s
    have hexp : (w + 2) * (l + 1) = w * l + w + 2 * l + 2 := by ring1
    have hpos : 1 ≤ (w + 2) * (l + 1) + (r + 2) := by omega
    have hge : n ≤ (w + 2) * (l + 1) + (r + 2) - 1 := by omega
    zify [hge, hpos]
    have : (w : ℤ) * ((l - 1 : ℕ) : ℤ) + w = w * l := by exact_mod_cast hmul
    have : (w : ℤ) * ((l - 1 : ℕ) : ℤ) + r = n + 2 := by exact_mod_cast hr_eq
    have : (w : ℤ) + l = s := by exact_mod_cast hwl
    linarith

private lemma multiHoleFormula_mem_step (n : ℕ) (hn7 : 7 ≤ n) (hq : ¬ IsQuarterSquare (n - 1))
    (hif : multiHoleFormula n = sNat (n + 2) + sNat (n - 1) + 5)
    (hstep : sNat (n + 2) = sNat (n - 1) + 1) :
    multiHoleFormula n ∈ multiHoleSizes n := by
  classical
  rcases quasiSquare_params (show 1 ≤ n - 1 by omega) with
    ⟨_, hwl, _, hlw, _, hn_lo, hn_hi⟩
  set s := sNat (n - 1); set w := (s + 1) / 2; set l := s / 2; have hs5 : 5 ≤ s := by
    by_contra h; have := ceil_two_sqrt_le_iff.mp (show sNat (n - 1) ≤ 4 by omega); omega
  have hl2 : 2 ≤ l := by omega
  set r := (n - 1) - w * (l - 1); have hr1 : 1 ≤ r := by omega
  have hmul : w * (l - 1) + w = w * l := by
    rw [mul_comm, ← Nat.add_one_mul, Nat.sub_add_cancel (by omega), mul_comm]
  have hrlt : r < w := by
    by_contra hge
    have hEq : n - 1 = w * l := by omega
    apply hq
    by_cases he : w = l
    · exact ⟨l, Or.inl (by rw [hEq, he]; ring1)⟩
    · have : w = l + 1 := by omega
      exact ⟨l, Or.inr (by rw [hEq, this]; ring1)⟩
  let H₁ := quasiHole w l r
  let H₂ : Finset (ℤ × ℤ) := {((r : ℤ), (l : ℤ))}
  let F : Finset (ℤ × ℤ) :=
    (Icc (-1 : ℤ) w ×ˢ Ico (-1 : ℤ) l) ∪
      (Icc (-1 : ℤ) ((r : ℤ) + 1) ×ˢ {(l : ℤ)}) ∪
      {((r : ℤ) - 1, (l : ℤ) + 1), ((r : ℤ), (l : ℤ) + 1)}
  have h1F : H₁ ⊆ F := fun p h => by
    rcases p with ⟨x, y⟩
    rw [mem_quasiHole] at h
    simp only [F, mem_union, mem_product, mem_Icc, mem_Ico,
      mem_insert, mem_singleton, Prod.mk.injEq] at h ⊢; omega
  have h2F : H₂ ⊆ F := fun p h => by
    rcases p with ⟨x, y⟩
    simp only [H₂, F, mem_union, mem_product, mem_Icc, mem_singleton, Prod.mk.injEq] at h ⊢; omega
  have hd12 : Disjoint H₁ H₂ := by
    rw [disjoint_right]; intro ⟨x, y⟩ h2 h1
    rw [mem_quasiHole] at h1; simp only [H₂, mem_singleton, Prod.mk.injEq] at h1 h2; omega
  have hFcard : F.card = (w + 2) * (l + 1) + (r + 3) + 2 := by
    let A := Icc (-1 : ℤ) w ×ˢ Ico (-1 : ℤ) l
    let B := Icc (-1 : ℤ) ((r : ℤ) + 1) ×ˢ {(l : ℤ)}
    let C : Finset (ℤ × ℤ) := {((r : ℤ) - 1, (l : ℤ) + 1), ((r : ℤ), (l : ℤ) + 1)}
    have dAB : Disjoint A B := by
      rw [disjoint_left]; intro p a b
      simp only [A, B, mem_product, mem_Ico, mem_singleton] at a b; omega
    have dABC : Disjoint (A ∪ B) C := by
      rw [disjoint_right]; rintro ⟨a, b⟩ c ab
      simp only [A, B, C, mem_union, mem_product, mem_Ico,
        mem_insert, mem_singleton, Prod.mk.injEq] at c ab; omega
    change ((A ∪ B) ∪ C).card = _
    rw [card_union_of_disjoint dABC, card_union_of_disjoint dAB,
      card_pair (by intro h; injection h; omega)]
    simp only [A, B, card_product, Int.card_Icc, Int.card_Ico, card_singleton, mul_one]
    have h1 : ((w : ℤ) + 1 - -1).toNat = w + 2 := by omega
    have h2 : ((l : ℤ) - -1).toNat = l + 1 := by omega
    have h3 : ((r : ℤ) + 1 + 1 - -1).toNat = r + 3 := by omega
    rw [h1, h2, h3]
  have hPP : IsPolyomino (F \ (H₁ ∪ H₂)) := by
    let P := F \ (H₁ ∪ H₂)
    have hls : ((l - 1 : ℕ) : ℤ) = (l : ℤ) - 1 := by omega
    have h2l : (2 : ℤ) ≤ l := by exact_mod_cast hl2
    have h1r : (1 : ℤ) ≤ r := by exact_mod_cast hr1
    have hrwi : (r : ℤ) < w := by exact_mod_cast hrlt
    have memP : ∀ x y : ℤ, (x, y) ∈ P ↔
        (((-1 ≤ x ∧ x ≤ w ∧ -1 ≤ y ∧ y < l) ∨ (-1 ≤ x ∧ x ≤ (r : ℤ) + 1 ∧ y = l) ∨
          (x = (r : ℤ) - 1 ∧ y = (l : ℤ) + 1) ∨ (x = r ∧ y = (l : ℤ) + 1)) ∧
         ¬(0 ≤ x ∧ x < w ∧ 0 ≤ y ∧ y < (l : ℤ) - 1) ∧
         ¬(0 ≤ x ∧ x < r ∧ y = (l : ℤ) - 1) ∧ ¬(x = r ∧ y = l)) := fun x y => by
      simp only [P, F, H₁, H₂, mem_sdiff, mem_union, mem_quasiHole, mem_product, mem_Icc, mem_Ico,
        mem_insert, mem_singleton, Prod.mk.injEq, hls, not_or, or_assoc, and_assoc]
    clear_value r w l s
    have mkP : ∀ x y : ℤ,
        ((-1 ≤ x ∧ x ≤ w ∧ -1 ≤ y ∧ y < l) ∨ (-1 ≤ x ∧ x ≤ (r : ℤ) + 1 ∧ y = l) ∨
          (x = (r : ℤ) - 1 ∧ y = (l : ℤ) + 1) ∨ (x = r ∧ y = (l : ℤ) + 1)) →
        (¬(0 ≤ x ∧ x < w ∧ 0 ≤ y ∧ y < (l : ℤ) - 1) ∧
         ¬(0 ≤ x ∧ x < r ∧ y = (l : ℤ) - 1) ∧ ¬(x = r ∧ y = l)) → (x, y) ∈ P :=
      fun x y a b => (memP x y).mpr ⟨a, b⟩
    have hT : ∀ x : ℤ, -1 ≤ x → x ≤ (r : ℤ) - 1 → (x, (l : ℤ)) ∈ P :=
      fun _ _ _ => mkP _ _ (by omega) ⟨fun _ => by omega, fun _ => by omega, fun _ => by omega⟩
    have hL : ∀ y : ℤ, -1 ≤ y → y ≤ l → ((-1 : ℤ), y) ∈ P :=
      fun _ _ _ => mkP _ _ (by omega) ⟨fun _ => by omega, fun _ => by omega, fun _ => by omega⟩
    have hB : ∀ x : ℤ, -1 ≤ x → x ≤ w → (x, (-1 : ℤ)) ∈ P :=
      fun _ _ _ => mkP _ _ (by omega) ⟨fun _ => by omega, fun _ => by omega, fun _ => by omega⟩
    have hR : ∀ y : ℤ, -1 ≤ y → y ≤ ((l - 1 : ℕ) : ℤ) → ((w : ℤ), y) ∈ P :=
      fun _ _ _ => mkP _ _ (by omega) ⟨fun _ => by omega, fun _ => by omega, fun _ => by omega⟩
    have hS : ∀ x : ℤ, (r : ℤ) ≤ x → x ≤ w → (x, ((l - 1 : ℕ) : ℤ)) ∈ P :=
      fun _ _ _ => mkP _ _ (by omega) ⟨fun _ => by omega, fun _ => by omega, fun _ => by omega⟩
    have hc1 : ((r : ℤ) - 1, (l : ℤ) + 1) ∈ P :=
      mkP _ _ (by omega) ⟨fun _ => by omega, fun _ => by omega, fun _ => by omega⟩
    have hc2 : ((r : ℤ), (l : ℤ) + 1) ∈ P :=
      mkP _ _ (by omega) ⟨fun _ => by omega, fun _ => by omega, fun _ => by omega⟩
    have hc3 : ((r : ℤ) + 1, (l : ℤ)) ∈ P :=
      mkP _ _ (by omega) ⟨fun _ => by omega, fun _ => by omega, fun _ => by omega⟩
    have hr' : ((-1 : ℤ), (l : ℤ)) ∈ P := hL l (by omega) le_rfl
    have w_br : Walk4 P ((-1 : ℤ), (l : ℤ)) ((w : ℤ), ((l - 1 : ℕ) : ℤ)) :=
      ((walk4_vert_any fun t _ _ => hL t (by omega) (by omega)).trans
        (walk4_horiz (by omega) hB)).trans (walk4_vert (by omega) hR)
    refine ⟨⟨(-1, l), hr'⟩, isFourConnected_of_root hr' fun ⟨x, y⟩ hp => ?_⟩
    have hp' := (memP x y).mp hp
    by_cases hx1 : x = -1
    · subst hx1; exact walk4_vert_any fun t _ _ => hL t (by omega) (by omega)
    · by_cases hym : y = -1
      · subst hym
        exact (walk4_vert_any fun t _ _ => hL t (by omega) (by omega)).trans
          (walk4_horiz (by omega) fun t g1 _ => hB t g1 (by omega))
      · by_cases hys : y = ((l - 1 : ℕ) : ℤ)
        · subst hys; exact w_br.trans (walk4_horiz_any fun t _ _ => hS t (by omega) (by omega))
        · by_cases hxw : x = (w : ℤ) ∧ y < (l : ℤ)
          · rcases hxw with ⟨rfl, _⟩
            exact w_br.trans (walk4_vert_any fun t _ _ => hR t (by omega) (by omega))
          · by_cases hyt : y = (l : ℤ) ∧ x ≤ (r : ℤ) - 1
            · rcases hyt with ⟨rfl, _⟩
              exact walk4_horiz (by omega) fun t g1 _ => hT t g1 (by omega)
            · have hrem : (x = (r : ℤ) + 1 ∧ y = l) ∨ (x = (r : ℤ) - 1 ∧ y = (l : ℤ) + 1) ∨
                  (x = r ∧ y = (l : ℤ) + 1) := by
                rcases hp' with ⟨g | g | g | g, n1, n2, n3⟩
                · exfalso; by_cases hy' : y = (l : ℤ) - 1
                  · exact n2 ⟨by omega, by omega, hy'⟩
                  · exact n1 ⟨by omega, by omega, by omega, by omega⟩
                · exact Or.inl ⟨by by_contra; exact n3 ⟨by omega, g.2.2⟩, g.2.2⟩
                · exact Or.inr (Or.inl g)
                · exact Or.inr (Or.inr g)
              rcases hrem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact (w_br.trans (walk4_horiz_any fun t _ _ => hS t (by omega) (by omega))).tail
                  ⟨hS (r + 1) (by omega) (by omega), hc3,
                    adj4_cases.mpr (Or.inr (Or.inr (Or.inl (Prod.ext rfl (by dsimp; omega)))))⟩
              · exact (walk4_horiz (by omega) hT).tail
                  ⟨hT (r - 1) (by omega) le_rfl, hc1,
                    adj4_cases.mpr (Or.inr (Or.inr (Or.inl rfl)))⟩
              · exact ((walk4_horiz (by omega) hT).tail ⟨hT (r - 1) (by omega) le_rfl, hc1,
                  adj4_cases.mpr (Or.inr (Or.inr (Or.inl rfl)))⟩).tail
                  ⟨hc1, hc2, adj4_cases.mpr (Or.inl (Prod.ext (by simp) rfl))⟩
  refine make_two_holes n F H₁ H₂ h1F h2F hd12 ?_ (quasiHole_isPolyomino (by omega) hr1 hrlt.le)
    (unit_polyomino _) hPP ?_ ?_ ?_ ?_
  · intro ⟨a, b⟩ h1 ⟨c, d⟩ hadj h2
    rw [mem_quasiHole] at h1
    simp only [H₂, mem_singleton, Prod.mk.injEq, Adj4] at h1 h2 hadj; omega
  · intro ⟨a, b⟩ h1 ⟨c, d⟩ hadj
    rw [mem_quasiHole] at h1
    simp only [F, mem_union, mem_product, mem_Icc, mem_Ico,
      mem_insert, mem_singleton, Prod.mk.injEq, Adj4] at h1 hadj ⊢; omega
  · intro ⟨a, b⟩ h2 ⟨c, d⟩ hadj
    simp only [H₂, F, mem_union, mem_product, mem_Icc, mem_Ico,
      mem_insert, mem_singleton, Prod.mk.injEq] at h2 ⊢
    rw [adj4_cases] at hadj
    rcases hadj with h | h | h | h <;> (simp only [Prod.mk.injEq] at h; omega)
  · simp only [H₁, H₂, card_quasiHole, card_singleton]; omega
  · rw [hFcard, hif, hstep]
    have hr_eq : w * (l - 1) + r = n - 1 := by omega
    clear_value r w l s
    have hexp : (w + 2) * (l + 1) = w * l + w + 2 * l + 2 := by ring1
    have hge : n ≤ (w + 2) * (l + 1) + (r + 3) + 2 := by omega
    zify [hge]
    have : (w : ℤ) * ((l - 1 : ℕ) : ℤ) + w = w * l := by exact_mod_cast hmul
    have : (w : ℤ) * ((l - 1 : ℕ) : ℤ) + r = (n : ℤ) - 1 := by
      have : (w : ℤ) * ((l - 1 : ℕ) : ℤ) + r = ((n - 1 : ℕ) : ℤ) := by exact_mod_cast hr_eq
      omega
    have : (w : ℤ) + l = s := by exact_mod_cast hwl
    linarith

private lemma multiHoleFormula_mem (n : ℕ) (hn : 2 ≤ n) :
    multiHoleFormula n ∈ multiHoleSizes n := by
  by_cases hq : IsQuarterSquare (n - 1)
  · exact multiHoleFormula_mem_qs n hn hq
  · have hif : multiHoleFormula n = sNat (n + 2) + sNat (n - 1) + 5 := by
      rw [multiHoleFormula_eq, if_neg hq]
    have hne : n ≠ 2 ∧ n ≠ 3 ∧ n ≠ 5 := ⟨fun e => hq (e ▸ ⟨1, Or.inl rfl⟩),
      fun e => hq (e ▸ ⟨1, Or.inr rfl⟩), fun e => hq (e ▸ ⟨2, Or.inl rfl⟩)⟩
    by_cases hsmall : n = 4 ∨ n = 6
    · exact multiHoleFormula_mem_small n hq hif hsmall
    · have hn7 : 7 ≤ n := by omega
      exact (sNat_add_three_step hn7).elim (multiHoleFormula_mem_lpocket n hn7 hif)
        (multiHoleFormula_mem_step n hn7 hq hif)

/-- **Main Theorem 3a (Exact Zero-Exception Multi-Hole Total-Area Theorem)**: for every `n ≥ 2`, the
least cardinality of a polyomino admitting at least two distinct holes of combined size `n` is
`multiHoleFormula n` (`2 * ⌈2 * √(n - 1)⌉₊ + 7` when `n - 1` is a quarter-square, and
`⌈2 * √(n + 2)⌉₊ + ⌈2 * √(n - 1)⌉₊ + 5` otherwise). -/
theorem min_multi_hole_size (n : ℕ) (hn : 2 ≤ n) :
    IsLeast (multiHoleSizes n) (multiHoleFormula n) := by
  refine ⟨multiHoleFormula_mem n hn, ?_⟩
  rintro _ ⟨P, Hs, hP, hHs, hcard2, hsum, rfl⟩
  let F := P ∪ Hs.biUnion id
  have hF := fill_isPolyomino hP hHs
  have hdec := boundary_decomposition_multi hHs
  have hpP := polyomino_perimeter_le hP
  have hpF := polyomino_perimeter_ge hF
  have hHper : 2 * ∑ H ∈ Hs, sNat H.card ≤ ∑ H ∈ Hs, edgePerimeter H := by
    rw [mul_sum]; refine sum_le_sum fun H hH => ?_
    have := polyomino_perimeter_ge (hHs H hH).2.1
    have := ceil_two_sqrt_le_add (card_le_xSpan_mul_ySpan H)
    omega
  have hpos : ∀ H ∈ Hs, 1 ≤ H.card := fun H hH => card_pos.mpr (hHs H hH).2.1.1
  have hsum_ge2 : sNat (n - 1) + 2 ≤ ∑ H ∈ Hs, sNat H.card := by
    rw [← hsum]; rcases sNat_sum_partition Hs Finset.card hpos hcard2 with
      ⟨H₁, _, H₂, _, hne, rfl, hc2⟩ | ⟨h2, _⟩
    · have hs1v : sNat 1 = 2 :=
        (ceil_two_sqrt_eq_iff le_rfl).mpr ⟨by omega, by norm_num, by norm_num⟩
      rw [sum_pair hne, sum_pair hne, hc2, add_tsub_cancel_right, hs1v]
    · exact h2
  change 2 * (xSpan F + ySpan F) ≤ edgePerimeter F at hpF
  change edgePerimeter F + ∑ H ∈ Hs, edgePerimeter H ≤ edgePerimeter P at hdec
  have hwF_ge : 3 ≤ xSpan F ∧ 3 ≤ ySpan F := by
    obtain ⟨H, hH⟩ := card_pos.mp (show 0 < Hs.card by omega)
    have h1 : xSpan H + 2 ≤ xSpan F ∧ ySpan H + 2 ≤ ySpan F :=
      span_fill_ge (hHs H hH).2.2 (hPF := subset_union_left)
        (fun q hq => mem_union_right P (mem_biUnion.mpr ⟨H, hH, hq⟩))
        (hHs H hH).2.1.1
    have hc := card_pos.mpr (hHs H hH).2.1.1
    have hm := card_le_xSpan_mul_ySpan H
    have : 1 ≤ xSpan H := Nat.pos_of_ne_zero fun e => by rw [e, zero_mul] at hm; omega
    have : 1 ≤ ySpan H := Nat.pos_of_ne_zero fun e => by rw [e, mul_zero] at hm; omega
    exact ⟨by omega, by omega⟩
  have hF_ge : sNat (n + 2) + 4 ≤ xSpan F + ySpan F := by
    rcases multihole_inner_box_bound hP hHs hcard2 with ⟨hthin, h1⟩ | ⟨_, _, h2⟩
    · rw [hsum] at h1
      have hlin : n + 2 ≤ (xSpan F - 2) + (ySpan F - 2) := by
        change n + 1 ≤ (xSpan F - 2) * (ySpan F - 2) at h1
        rcases hthin with h | h
        · rw [h, one_mul] at h1; omega
        · rw [h, mul_one] at h1; omega
      have hs_le : sNat (n + 2) ≤ n + 2 := ceil_two_sqrt_le_iff.mpr (by
        have := Nat.mul_le_mul_right (n + 2) (show 4 ≤ n + 2 by omega); rwa [← sq] at this)
      omega
    · rw [hsum] at h2
      have : sNat (n + 2) ≤ (xSpan F - 2) + (ySpan F - 2) := ceil_two_sqrt_le_add h2
      omega
  have hsum_ge : sNat (n - 1) + 2 ≤ ∑ H ∈ Hs, sNat H.card := by omega
  have hbase : sNat (n + 2) + sNat (n - 1) + 5 ≤ P.card := by omega
  rw [multiHoleFormula_eq]
  by_cases hq : IsQuarterSquare (n - 1)
  · rw [if_pos hq]
    by_cases hn7 : 7 ≤ n
    · rcases sNat_sum_partition Hs Finset.card hpos hcard2 with
        ⟨H₁, h₁, H₂, h₂, hne, hEqHs, hc₂⟩ | ⟨_, h3⟩
      · subst hEqHs
        rw [sum_pair hne, hc₂] at hsum
        exact quarterSquare_no_tight_packing hn7 hq hP (hHs H₁ h₁) (hHs H₂ h₂) hne
          (by omega) hc₂
      · rw [hsum] at h3
        have hsum3 := h3 (Or.inr hq)
        have hstep : sNat (n - 1) + 1 ≤ sNat (n + 2) := by
          by_contra hlt
          have hEq : sNat (n + 2) = sNat (n - 1) := by
            rcases sNat_add_three_step hn7 with h | h <;> omega
          have hhi := ceil_two_sqrt_le_iff.mp (hEq.le : sNat (n + 2) ≤ sNat (n - 1))
          rcases (isQuarterSquare_iff_sNat (by omega)).mp hq with a | b <;> omega
        omega
    · rcases (show n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 by omega) with rfl | rfl | rfl | rfl | rfl
      · have a : sNat 4 = 4 :=
          (ceil_two_sqrt_eq_iff (by omega)).mpr ⟨by omega, by norm_num, by norm_num⟩
        have b : sNat 1 = 2 :=
          (ceil_two_sqrt_eq_iff (by omega)).mpr ⟨by omega, by norm_num, by norm_num⟩
        simp only [Nat.reduceAdd, Nat.reduceSub] at hbase ⊢; omega
      · have a : sNat 5 = 5 :=
          (ceil_two_sqrt_eq_iff (by omega)).mpr ⟨by omega, by norm_num, by norm_num⟩
        have b : sNat 2 = 3 :=
          (ceil_two_sqrt_eq_iff (by omega)).mpr ⟨by omega, by norm_num, by norm_num⟩
        simp only [Nat.reduceAdd, Nat.reduceSub] at hbase ⊢; omega
      · exfalso; rcases hq with ⟨q, h | h⟩ <;>
        (rcases lt_or_ge q 4 with _ | h4
         · rcases (show q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 by omega) with rfl | rfl | rfl | rfl <;>
             norm_num at h
         · have := Nat.mul_le_mul h4 h4
           have := Nat.mul_le_mul_left q (show q ≤ q + 1 by omega)
           have := sq q; omega)
      · have a : sNat 7 = 6 :=
          (ceil_two_sqrt_eq_iff (by omega)).mpr ⟨by omega, by norm_num, by norm_num⟩
        have b : sNat 4 = 4 :=
          (ceil_two_sqrt_eq_iff (by omega)).mpr ⟨by omega, by norm_num, by norm_num⟩
        simp only [Nat.reduceAdd, Nat.reduceSub] at hbase ⊢; omega
      · exfalso; rcases hq with ⟨q, h | h⟩ <;>
        (rcases lt_or_ge q 4 with _ | h4
         · rcases (show q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 by omega) with rfl | rfl | rfl | rfl <;>
             norm_num at h
         · have := Nat.mul_le_mul h4 h4
           have := Nat.mul_le_mul_left q (show q ≤ q + 1 by omega)
           have := sq q; omega)
  · rw [if_neg hq]; exact hbase

/-- **Universal `{2, 3}` Multi-Hole Fragmentation Penalty**: splitting a hole of total area `n ≥ 2`
into two or more holes always costs either `2` or `3` additional polyomino cells over the
  single-hole
optimum `minEnclosingSize n` (so a single hole is strictly optimal for total enclosed area), and
both penalties `+2` and `+3` occur for infinitely many `n`. -/
theorem multiHole_fragmentation_gap :
    (∀ n : ℕ, 2 ≤ n →
      multiHoleFormula n = minEnclosingSize n + 2 ∨
        multiHoleFormula n = minEnclosingSize n + 3) ∧
      (∀ m : ℕ, 1 ≤ m → multiHoleFormula (m ^ 2 + 1) = minEnclosingSize (m ^ 2 + 1) + 2) ∧
      (∀ m : ℕ, 2 ≤ m → multiHoleFormula (m ^ 2) = minEnclosingSize (m ^ 2) + 3) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    rw [(minEnclosingSize_eq_and_odd n (by omega)).1, multiHoleFormula_eq]
    change (@ite ℕ (IsQuarterSquare (n - 1)) (Classical.propDecidable _)
        (2 * sNat (n - 1) + 7) (sNat (n + 2) + sNat (n - 1) + 5)) = 2 * sNat n + 5 ∨
      (@ite ℕ (IsQuarterSquare (n - 1)) (Classical.propDecidable _)
        (2 * sNat (n - 1) + 7) (sNat (n + 2) + sNat (n - 1) + 5)) = 2 * sNat n + 6
    have h1 : sNat (n - 1) ≤ sNat n := ceil_two_sqrt_le_iff.mpr
      (by have := ceil_two_sqrt_le_iff.mp (le_rfl : sNat n ≤ sNat n); omega)
    have h2 : sNat n ≤ sNat (n + 2) := ceil_two_sqrt_le_iff.mpr
      (by have := ceil_two_sqrt_le_iff.mp (le_rfl : sNat (n + 2) ≤ sNat (n + 2)); omega)
    by_cases hq : IsQuarterSquare (n - 1)
    · rw [if_pos hq]
      have hjump : sNat n = sNat (n - 1) + 1 := by
        rcases (isQuarterSquare_iff_sNat (by omega)).mp hq with ha | hb
        · refine (ceil_two_sqrt_eq_iff (by omega)).mpr ⟨by omega, by simp; omega, ?_⟩
          have : (sNat (n - 1) + 1) ^ 2 = sNat (n - 1) ^ 2 + 2 * sNat (n - 1) + 1 := by ring1
          have := (quasiSquare_params (show 1 ≤ n - 1 by omega)).1; omega
        · refine (ceil_two_sqrt_eq_iff (by omega)).mpr ⟨by omega, by simp; omega, ?_⟩
          have : (sNat (n - 1) + 1) ^ 2 = sNat (n - 1) ^ 2 + 2 * sNat (n - 1) + 1 := by ring1
          have := (quasiSquare_params (show 1 ≤ n - 1 by omega)).1; omega
      left; omega
    · rw [if_neg hq]
      have hsame : sNat n = sNat (n - 1) := by
        have hhi := ceil_two_sqrt_le_iff.mp (le_rfl : sNat (n - 1) ≤ sNat (n - 1))
        have hiff := isQuarterSquare_iff_sNat (show 1 ≤ n - 1 by omega)
        have hne1 : 4 * (n - 1) ≠ (sNat (n - 1)) ^ 2 := fun h => hq (hiff.mpr (Or.inl h))
        have hne2 : 4 * (n - 1) + 1 ≠ (sNat (n - 1)) ^ 2 := fun h => hq (hiff.mpr (Or.inr h))
        have hsq4 : sNat (n - 1) ^ 2 % 4 = 0 ∨ sNat (n - 1) ^ 2 % 4 = 1 := by
          rcases Nat.even_or_odd (sNat (n - 1)) with ⟨t, ht⟩ | ⟨t, ht⟩
          · left; rw [ht, show (t + t) ^ 2 = 4 * t ^ 2 by ring1]; omega
          · right; rw [ht, show (2 * t + 1) ^ 2 = 4 * (t ^ 2 + t) + 1 by ring1]; omega
        have hle : sNat n ≤ sNat (n - 1) := ceil_two_sqrt_le_iff.mpr (by omega)
        omega
      have hstep : sNat (n + 2) ≤ sNat (n - 1) + 1 := by
        have hs4 : 4 ≤ sNat (n - 1) := by
          by_contra h
          have hle3 := ceil_two_sqrt_le_iff.mp (show sNat (n - 1) ≤ 3 by omega)
          have : n = 2 ∨ n = 3 := by omega
          rcases this with rfl | rfl
          · exact hq ⟨1, Or.inl (by norm_num)⟩
          · exact hq ⟨1, Or.inr (by norm_num)⟩
        rw [ceil_two_sqrt_le_iff]; have := ceil_two_sqrt_le_iff.mp (le_rfl : sNat n ≤ sNat n)
        rw [hsame] at this
        rw [show (sNat (n - 1) + 1) ^ 2 = sNat (n - 1) ^ 2 + 2 * sNat (n - 1) + 1 by ring1]; omega
      omega
  · intro m hm
    have hq : IsQuarterSquare (m ^ 2 + 1 - 1) := ⟨m, Or.inl (by simp)⟩
    rw [multiHoleFormula_eq, if_pos hq, (minEnclosingSize_eq_and_odd (m ^ 2 + 1) (by omega)).1]
    simp only [add_tsub_cancel_right]
    have h1 : sNat (m ^ 2) = 2 * m := sNat_sq (by omega)
    have h2 : sNat (m ^ 2 + 1) = 2 * m + 1 := (ceil_two_sqrt_eq_iff (by omega)).mpr ⟨by omega,
      by simp only [add_tsub_cancel_right, show (2 * m) ^ 2 = 4 * m ^ 2 by ring1]; omega,
      by rw [show (2 * m + 1) ^ 2 = 4 * m ^ 2 + 4 * m + 1 by ring1]; omega⟩
    change 2 * sNat (m ^ 2) + 7 = 2 * sNat (m ^ 2 + 1) + 3 + 2; omega
  · intro m hm
    have hm4 : 4 ≤ m ^ 2 := by simpa using Nat.pow_le_pow_left hm 2
    have hnq : ¬ IsQuarterSquare (m ^ 2 - 1) := by
      rintro ⟨q, h1 | h2⟩
      · rcases lt_or_ge q m with hlt | hge
        · have hle := Nat.pow_le_pow_left hlt 2
          rw [show (q + 1) ^ 2 = q ^ 2 + 2 * q + 1 by ring1] at hle
          rcases eq_or_ne q 0 with rfl | _; · simp at h1; omega
          · omega
        · have := Nat.pow_le_pow_left hge 2; omega
      · rcases lt_or_ge q m with hlt | hge
        · have hle := Nat.pow_le_pow_left hlt 2
          rw [show (q + 1) ^ 2 = q * (q + 1) + q + 1 by ring1] at hle
          rcases eq_or_ne q 0 with rfl | _; · simp at h2; omega
          · omega
        · have := Nat.mul_le_mul hge (show m ≤ q + 1 by omega); rw [← sq] at this; omega
    rw [multiHoleFormula_eq, if_neg hnq, (minEnclosingSize_eq_and_odd (m ^ 2) (by omega)).1]
    change sNat (m ^ 2 + 2) + sNat (m ^ 2 - 1) + 5 = 2 * sNat (m ^ 2) + 3 + 3
    have h0 : sNat (m ^ 2) = 2 * m := sNat_sq (by omega)
    have h1 : sNat (m ^ 2 - 1) = 2 * m := (ceil_two_sqrt_eq_iff (by omega)).mpr ⟨by omega, by
      obtain ⟨t, rfl⟩ : ∃ t, m = t + 2 := ⟨m - 2, by omega⟩
      rw [show 2 * (t + 2) - 1 = 2 * t + 3 by omega,
        show (2 * t + 3) ^ 2 = 4 * (t + 2) ^ 2 - 4 * t - 7 by
          rw [show (t + 2) ^ 2 = t ^ 2 + 4 * t + 4 by ring1,
            show (2 * t + 3) ^ 2 = 4 * t ^ 2 + 12 * t + 9 by ring1]; omega]; omega,
      by rw [show (2 * m) ^ 2 = 4 * m ^ 2 by ring1]; omega⟩
    have h2 : sNat (m ^ 2 + 2) = 2 * m + 1 := (ceil_two_sqrt_eq_iff (by omega)).mpr ⟨by omega,
      by simp only [add_tsub_cancel_right, show (2 * m) ^ 2 = 4 * m ^ 2 by ring1]; omega,
      by rw [show (2 * m + 1) ^ 2 = 4 * m ^ 2 + 4 * m + 1 by ring1]; omega⟩
    omega

/-- **Main Theorem 3b (Strict Two-Hole Subadditivity and Exact L-Pocket Superiority over All
Side-by-Side Rectangular Enclosures)**:
1. For all `n₁, n₂ ≥ 1`, there exists a polyomino with two distinct holes of sizes `n₁` and `n₂`
   and cardinality at most `minEnclosingSize n₁ + minEnclosingSize n₂ - 3` (sharing a unit wall
   saves at least `3` cells over two separate optimal enclosures).
2. For every `m ≥ 4`, the exact minimum size of a polyomino admitting two holes of sizes `m² - 3`
   and `1` is `4 * m + 5` (achieved by nesting the unit hole inside a corner L-pocket of the
   `(m² - 3)`-cell hole), whereas the exact minimum over all horizontal or vertical side-by-side
   rectangular configurations is `4 * m + 7` (a strict `2`-cell gap, starting at `(13, 1)` where
   `21 < 23`). -/
theorem two_hole_subadditivity_and_lpocket :
    (∀ n₁ n₂ : ℕ, 1 ≤ n₁ → 1 ≤ n₂ →
      ∃ k ∈ twoHoleSizes n₁ n₂, k + 3 ≤ minEnclosingSize n₁ + minEnclosingSize n₂) ∧
      (∀ m : ℕ, 4 ≤ m →
        IsLeast (twoHoleSizes (m ^ 2 - 3) 1) (4 * m + 5) ∧
          IsLeast (sideBySideRectSizes (m ^ 2 - 3) 1) (4 * m + 7)) := by
  refine ⟨?_, ?_⟩
  · intro n₁ n₂ hn₁ hn₂
    rcases exists_quasiFrame n₁ hn₁ with ⟨hP₁, hH₁, hcH₁, hcP₁, _⟩
    rcases exists_quasiFrame n₂ hn₂ with ⟨hP₂, hH₂, hcH₂, hcP₂, _⟩
    have hl₁ : 1 ≤ sNat n₁ / 2 := (quasiSquare_params hn₁).2.2.1
    have hl₂ : 1 ≤ sNat n₂ / 2 := (quasiSquare_params hn₂).2.2.1
    set P₁ := quasiFrame ((sNat n₁ + 1) / 2) (sNat n₁ / 2)
      (n₁ - ((sNat n₁ + 1) / 2) * (sNat n₁ / 2 - 1))
    set H₁ := quasiHole ((sNat n₁ + 1) / 2) (sNat n₁ / 2)
      (n₁ - ((sNat n₁ + 1) / 2) * (sNat n₁ / 2 - 1))
    set P₂₀ := quasiFrame ((sNat n₂ + 1) / 2) (sNat n₂ / 2)
      (n₂ - ((sNat n₂ + 1) / 2) * (sNat n₂ / 2 - 1))
    set H₂₀ := quasiHole ((sNat n₂ + 1) / 2) (sNat n₂ / 2)
      (n₂ - ((sNat n₂ + 1) / 2) * (sNat n₂ / 2 - 1))
    let refl : ℤ × ℤ → ℤ × ℤ := fun p => (-2 - p.1, p.2)
    have hrinv : ∀ p, refl (refl p) = p := fun ⟨a, b⟩ => by ext <;> simp [refl]
    have hrinj : Function.Injective refl := Function.LeftInverse.injective hrinv
    have hradj : ∀ p q, Adj4 (refl p) (refl q) ↔ Adj4 p q := fun ⟨a, b⟩ ⟨c, d⟩ => by
      simp [refl, Adj4]; omega
    let P₂ := P₂₀.image refl
    let H₂ := H₂₀.image refl
    have hP₂poly : IsPolyomino P₂ := by
      refine ⟨hP₂.1.image refl, fun p hp q hq => ?_⟩
      rcases mem_image.mp hp with ⟨p', hp', rfl⟩
      rcases mem_image.mp hq with ⟨q', hq', rfl⟩
      exact Relation.ReflTransGen.head_induction_on (hP₂.2 p' hp' q' hq') .refl
        fun hs _ ih => .head ⟨mem_image_of_mem refl hs.1,
          mem_image_of_mem refl hs.2.1, (hradj _ _).mpr hs.2.2⟩ ih
    have hH₂poly : IsPolyomino H₂ := by
      refine ⟨hH₂.2.1.1.image refl, fun p hp q hq => ?_⟩
      rcases mem_image.mp hp with ⟨p', hp', rfl⟩
      rcases mem_image.mp hq with ⟨q', hq', rfl⟩
      exact Relation.ReflTransGen.head_induction_on (hH₂.2.1.2 p' hp' q' hq') .refl
        fun hs _ ih => .head ⟨mem_image_of_mem refl hs.1,
          mem_image_of_mem refl hs.2.1, (hradj _ _).mpr hs.2.2⟩ ih
    have left_wall : ∀ (w l r : ℕ), 1 ≤ l → 1 ≤ r → r ≤ w →
        ∀ y : ℤ, -1 ≤ y → y ≤ 1 → ((-1 : ℤ), y) ∈ quasiFrame w l r := by
      intro w l r hl _ _ y g1 g2
      refine mem_sdiff.mpr ⟨?_, ?_⟩
      · rw [mem_quasiFill]; simp only [ne_eq, Prod.mk.injEq]; omega
      · rw [mem_quasiHole]; simp only; omega
    have hw1 : 1 ≤ (sNat n₁ + 1) / 2 := by omega
    have hr1 : 1 ≤ n₁ - ((sNat n₁ + 1) / 2) * (sNat n₁ / 2 - 1) := by
      have := (quasiSquare_params hn₁).2.2.2.2.2.1; omega
    have hrw1 : n₁ - ((sNat n₁ + 1) / 2) * (sNat n₁ / 2 - 1) ≤ (sNat n₁ + 1) / 2 := by
      have := (quasiSquare_params hn₁).2.2.2.2.2.2
      have : ((sNat n₁ + 1) / 2) * (sNat n₁ / 2 - 1) + (sNat n₁ + 1) / 2 =
          ((sNat n₁ + 1) / 2) * (sNat n₁ / 2) := by
        rcases Nat.exists_eq_succ_of_ne_zero (show sNat n₁ / 2 ≠ 0 by omega) with ⟨k, hk⟩
        rw [hk, show k.succ - 1 = k from rfl, Nat.succ_eq_add_one]; ring1
      omega
    have hr2 : 1 ≤ n₂ - ((sNat n₂ + 1) / 2) * (sNat n₂ / 2 - 1) := by
      have := (quasiSquare_params hn₂).2.2.2.2.2.1; omega
    have hrw2 : n₂ - ((sNat n₂ + 1) / 2) * (sNat n₂ / 2 - 1) ≤ (sNat n₂ + 1) / 2 := by
      have := (quasiSquare_params hn₂).2.2.2.2.2.2
      have : ((sNat n₂ + 1) / 2) * (sNat n₂ / 2 - 1) + (sNat n₂ + 1) / 2 =
          ((sNat n₂ + 1) / 2) * (sNat n₂ / 2) := by
        rcases Nat.exists_eq_succ_of_ne_zero (show sNat n₂ / 2 ≠ 0 by omega) with ⟨k, hk⟩
        rw [hk, show k.succ - 1 = k from rfl, Nat.succ_eq_add_one]; ring1
      omega
    let S3 : Finset (ℤ × ℤ) := {(-1, -1), (-1, 0), (-1, 1)}
    have hS3_sub : S3 ⊆ P₁ ∩ P₂ := by
      intro p hp
      simp only [S3, mem_insert, mem_singleton] at hp; refine mem_inter.mpr ⟨?_, ?_⟩
      · rcases hp with rfl | rfl | rfl <;>
          exact left_wall _ _ _ hl₁ hr1 hrw1 _ (by omega) (by omega)
      · refine mem_image.mpr ⟨p, ?_, ?_⟩
        · rcases hp with rfl | rfl | rfl <;>
            exact left_wall _ _ _ hl₂ hr2 hrw2 _ (by omega) (by omega)
        · rcases hp with rfl | rfl | rfl <;> simp [refl]
    have hS3_card : S3.card = 3 := by
      dsimp only [S3]; rw [card_insert_of_notMem, card_pair] <;> simp
    have hP : IsPolyomino (P₁ ∪ P₂) := by
      have hm10_1 : ((-1 : ℤ), (0 : ℤ)) ∈ P₁ :=
        (mem_inter.mp (hS3_sub (by simp [S3]))).1
      have hm11_2 : ((-1 : ℤ), (1 : ℤ)) ∈ P₂ :=
        (mem_inter.mp (hS3_sub (by simp [S3]))).2
      exact ⟨⟨(-1, 0), mem_union_left _ hm10_1⟩, isFourConnected_union hP₁.2 hP₂poly.2
          ⟨(-1, 0), hm10_1, (-1, 1), hm11_2, adj4_cases.mpr (Or.inr (Or.inr (Or.inl (by simp))))⟩⟩
    have hdP₂H₁ : Disjoint P₂ H₁ := by
      rw [disjoint_left]; intro _ hp hh
      rcases mem_image.mp hp with ⟨⟨a, b⟩, ha, rfl⟩
      have hf := (mem_sdiff.mp ha).1
      rw [mem_quasiFill] at hf; rw [mem_quasiHole] at hh; simp only [refl] at hh; omega
    have hdP₁H₂ : Disjoint P₁ H₂ := by
      rw [disjoint_right]; intro _ hh hp
      rcases mem_image.mp hh with ⟨⟨a, b⟩, ha, rfl⟩
      have hf := (mem_sdiff.mp hp).1
      rw [mem_quasiFill] at hf; rw [mem_quasiHole] at ha; simp only [refl] at hf; omega
    have hHole1 : IsHole (P₁ ∪ P₂) H₁ :=
      ⟨disjoint_union_left.mpr ⟨hH₁.1, hdP₂H₁⟩, hH₁.2.1, fun u hu v huv =>
        (hH₁.2.2 u hu v huv).imp_right fun h => mem_union_left P₂ h⟩
    have hHole2 : IsHole (P₁ ∪ P₂) H₂ := by
      refine ⟨disjoint_union_left.mpr ⟨hdP₁H₂, ?_⟩, hH₂poly, fun u hu v huv => ?_⟩
      · rw [disjoint_left]; intro _ hp hh
        rcases mem_image.mp hp with ⟨a, ha, rfl⟩
        rcases mem_image.mp hh with ⟨b, hb, hEq⟩
        exact disjoint_left.mp hH₂.1 ha (hrinj hEq ▸ hb)
      · rcases mem_image.mp hu with ⟨u', hu', rfl⟩
        rcases hH₂.2.2 u' hu' (refl v) (by rw [← hradj, hrinv]; exact huv) with hH | hP'
        · left; rw [← hrinv v]; exact mem_image_of_mem refl hH
        · right; apply mem_union_right
          rw [← hrinv v]; exact mem_image_of_mem refl hP'
    have hne12 : H₁ ≠ H₂ := by
      intro hEq
      rcases hH₁.2.1.1 with ⟨⟨x, y⟩, hxy⟩
      have hxy2 : (x, y) ∈ H₂ := hEq ▸ hxy
      rcases mem_image.mp hxy2 with ⟨⟨a, b⟩, ha, he⟩
      rw [mem_quasiHole] at hxy ha; simp only [refl, Prod.mk.injEq] at hxy ha he; omega
    refine ⟨(P₁ ∪ P₂).card, ⟨P₁ ∪ P₂, H₁, H₂, hP, hHole1, hHole2, hne12, hcH₁,
      by rw [card_image_of_injective _ hrinj, hcH₂], rfl⟩, ?_⟩
    have hcardU := card_union_add_card_inter P₁ P₂
    have hinter : 3 ≤ (P₁ ∩ P₂).card := hS3_card ▸ card_le_card hS3_sub
    have hP₂c : P₂.card = P₂₀.card := card_image_of_injective _ hrinj
    rw [(minEnclosingSize_eq_and_odd n₁ hn₁).1, (minEnclosingSize_eq_and_odd n₂ hn₂).1]
    change (P₁ ∪ P₂).card + 3 ≤ (2 * sNat n₁ + 3) + (2 * sNat n₂ + 3)
    omega
  · intro m hm
    set n₁ := m ^ 2 - 3
    have hm2_ge : 16 ≤ m ^ 2 := by simpa using Nat.pow_le_pow_left hm 2
    have hn1_pos : 1 ≤ n₁ := by change 1 ≤ m ^ 2 - 3; omega
    have hs1 : sNat n₁ = 2 * m := (ceil_two_sqrt_eq_iff hn1_pos).mpr ⟨by omega, by
      change (2 * m - 1) ^ 2 < 4 * (m ^ 2 - 3)
      obtain ⟨t, rfl⟩ : ∃ t, m = t + 4 := ⟨m - 4, by omega⟩
      have : (2 * (t + 4) - 1) ^ 2 = 4 * t ^ 2 + 28 * t + 49 := by
        rw [show 2 * (t + 4) - 1 = 2 * t + 7 by omega]; ring1
      have : (t + 4) ^ 2 = t ^ 2 + 8 * t + 16 := by ring1
      omega,
      by change 4 * (m ^ 2 - 3) ≤ (2 * m) ^ 2; rw [show (2 * m) ^ 2 = 4 * m ^ 2 by ring1]; omega⟩
    have hs2 : sNat (m ^ 2) = 2 * m := sNat_sq (by omega)
    have hnq : ¬ IsQuarterSquare n₁ := by
      rintro ⟨q, h1 | h2⟩
      · have hEq : m ^ 2 = q ^ 2 + 3 := by change m ^ 2 - 3 = _ at h1; omega
        rcases lt_or_ge q m with hlt | hge
        · have hle := Nat.pow_le_pow_left hlt 2
          rw [show (q + 1) ^ 2 = q ^ 2 + 2 * q + 1 by ring1] at hle
          rcases (show q = 0 ∨ q = 1 by omega) with rfl | rfl <;> omega
        · have := Nat.pow_le_pow_left hge 2; omega
      · have hEq : m ^ 2 = q * (q + 1) + 3 := by change m ^ 2 - 3 = _ at h2; omega
        rcases lt_or_ge q m with hlt | hge
        · have hle := Nat.pow_le_pow_left hlt 2
          rw [show (q + 1) ^ 2 = q * (q + 1) + q + 1 by ring1] at hle
          rcases (show q = 0 ∨ q = 1 ∨ q = 2 by omega) with rfl | rfl | rfl <;> omega
        · have := Nat.mul_le_mul hge (show m ≤ q + 1 by omega); rw [← sq] at this; omega
    have hform : multiHoleFormula (n₁ + 1) = 4 * m + 5 := by
      rw [multiHoleFormula_eq, add_tsub_cancel_right, if_neg hnq]
      have : n₁ + 1 + 2 = m ^ 2 := by change m ^ 2 - 3 + 1 + 2 = m ^ 2; omega
      rw [this, hs1, hs2]; ring1
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · let box := Ico (0 : ℤ) m ×ˢ Ico (0 : ℤ) m
      let pock : Finset (ℤ × ℤ) := {(0, 0), (1, 0), (0, 1)}
      let H₁ := box \ pock
      let H₂ : Finset (ℤ × ℤ) := {(0, 0)}
      let F := (Icc (-1 : ℤ) m ×ˢ Icc (-1 : ℤ) m).erase (-1, -1)
      let P := F \ (H₁ ∪ H₂)
      have hp_sub : pock ⊆ box := fun p hp => by
        simp only [pock, box, mem_insert, mem_singleton, mem_product, mem_Ico] at hp ⊢
        rcases hp with rfl | rfl | rfl <;> simp <;> omega
      have h1F : H₁ ⊆ F := fun p h => by
        rcases p with ⟨x, y⟩
        simp only [H₁, box, F, mem_sdiff, mem_erase, mem_product,
          mem_Ico, mem_Icc, ne_eq, Prod.mk.injEq] at h ⊢; omega
      have h2F : H₂ ⊆ F := fun p h => by
        rcases p with ⟨x, y⟩
        simp only [H₂, F, mem_singleton, mem_erase, mem_product,
          mem_Icc, ne_eq, Prod.mk.injEq] at h ⊢; omega
      have hd12 : Disjoint H₁ H₂ := by
        rw [disjoint_right]; intro p hp h1
        rw [mem_singleton] at hp; subst hp; exact (mem_sdiff.mp h1).2 (by simp [pock])
      have h1P : IsPolyomino H₁ := by
        have mem1 : ∀ x y : ℤ, (x, y) ∈ H₁ ↔ 0 ≤ x ∧ x < m ∧ 0 ≤ y ∧ y < m ∧
            ¬ ((x = 0 ∧ y = 0) ∨ (x = 1 ∧ y = 0) ∨ (x = 0 ∧ y = 1)) := fun x y => by
          simp only [H₁, box, pock, mem_sdiff, mem_product, mem_Ico,
            mem_insert, mem_singleton, Prod.mk.injEq, and_assoc]
        have hr : ((2 : ℤ), (2 : ℤ)) ∈ H₁ := (mem1 2 2).mpr (by omega)
        refine ⟨⟨(2, 2), hr⟩, isFourConnected_of_root hr ?_⟩
        rintro ⟨x, y⟩ hxy; rw [mem1] at hxy
        by_cases hx2 : 2 ≤ x
        · exact (walk4_horiz hx2 fun t g1 g2 => (mem1 t 2).mpr (by omega)).trans
            (walk4_vert_any fun t g1 g2 => (mem1 x t).mpr (by omega))
        · exact (walk4_vert_any fun t g1 g2 => (mem1 2 t).mpr (by omega)).trans
            (walk4_horiz_any fun t g1 g2 => (mem1 t y).mpr (by omega))
      have h2P : IsPolyomino H₂ := ⟨⟨(0, 0), by simp [H₂]⟩, fun a ha b hb => by
        rw [mem_singleton.mp ha, mem_singleton.mp hb]⟩
      have hPP : IsPolyomino P := by
        have hT : ∀ x : ℤ, -1 ≤ x → x ≤ m → (x, (m : ℤ)) ∈ P := fun x g1 g2 => by
          simp only [P, F, H₁, H₂, box, mem_sdiff, mem_erase, mem_union,
            mem_product, mem_Icc, mem_Ico, mem_singleton,
            ne_eq, Prod.mk.injEq]; omega
        have hL : ∀ y : ℤ, 0 ≤ y → y ≤ m → ((-1 : ℤ), y) ∈ P := fun y g1 g2 => by
          simp only [P, F, H₁, H₂, box, mem_sdiff, mem_erase, mem_union,
            mem_product, mem_Icc, mem_Ico, mem_singleton,
            ne_eq, Prod.mk.injEq]; omega
        have hR : ∀ y : ℤ, -1 ≤ y → y ≤ m → ((m : ℤ), y) ∈ P := fun y g1 g2 => by
          simp only [P, F, H₁, H₂, box, mem_sdiff, mem_erase, mem_union,
            mem_product, mem_Icc, mem_Ico, mem_singleton,
            ne_eq, Prod.mk.injEq]; omega
        have hB : ∀ x : ℤ, 0 ≤ x → x ≤ m → (x, (-1 : ℤ)) ∈ P := fun x g1 g2 => by
          simp only [P, F, H₁, H₂, box, mem_sdiff, mem_erase, mem_union,
            mem_product, mem_Icc, mem_Ico, mem_singleton,
            ne_eq, Prod.mk.injEq]; omega
        have hr : ((-1 : ℤ), (m : ℤ)) ∈ P := hT (-1) le_rfl (by omega)
        have wB : Walk4 P
            ((-1 : ℤ), (m : ℤ)) ((m : ℤ), (-1 : ℤ)) :=
          (walk4_horiz (by omega) hT).trans
            (walk4_vert_any fun t g1 g2 => hR t (by omega) (by omega))
        refine ⟨⟨(-1, m), hr⟩, isFourConnected_of_root hr fun ⟨x, y⟩ hp => ?_⟩
        have hcases : (x = -1 ∧ 0 ≤ y ∧ y ≤ m) ∨ (y = m ∧ -1 ≤ x ∧ x ≤ m) ∨
            (x = m ∧ -1 ≤ y ∧ y ≤ m) ∨ (y = -1 ∧ 0 ≤ x ∧ x ≤ m) ∨
            (x = 1 ∧ y = 0) ∨ (x = 0 ∧ y = 1) := by
          simp only [P, F, H₁, H₂, box, pock, mem_sdiff, mem_erase, mem_union,
            mem_product, mem_Icc, mem_Ico, mem_insert,
            mem_singleton, ne_eq, Prod.mk.injEq] at hp; omega
        rcases hcases with ⟨rfl, g1, g2⟩ | ⟨rfl, g1, g2⟩ | ⟨rfl, g1, g2⟩ | ⟨rfl, g1, g2⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact walk4_vert_any fun t a b => hL t (by omega) (by omega)
        · exact walk4_horiz g1 fun t a b => hT t a (by omega)
        · exact wB.trans (walk4_vert g1 fun t a b => hR t a (by omega))
        · exact wB.trans (walk4_horiz_any fun t a b => hB t (by omega) (by omega))
        · exact (wB.trans (walk4_horiz_any fun t a b => hB t (by omega) (by omega))).tail
            ⟨hB 1 (by omega) (by omega), hp, adj4_cases.mpr (Or.inr (Or.inr (Or.inl (by simp))))⟩
        · exact (walk4_vert_any fun t a b => hL t (by omega) (by omega)).tail
            ⟨hL 1 (by omega) (by omega), hp, adj4_cases.mpr (Or.inl (by simp))⟩
      have hH1c : H₁.card = n₁ := by
        change (box \ pock).card = m ^ 2 - 3
        rw [card_sdiff_of_subset hp_sub]
        have hb : box.card = m ^ 2 := by simp [box, Int.card_Ico, sq]
        have hp : pock.card = 3 := by
          dsimp only [pock]; rw [card_insert_of_notMem, card_pair] <;> simp
        rw [hb, hp]
      have hPc : P.card = 4 * m + 5 := by
        change (F \ (H₁ ∪ H₂)).card = 4 * m + 5
        rw [card_sdiff_of_subset (union_subset h1F h2F), card_union_of_disjoint hd12, hH1c]
        have hFc : F.card = (m + 2) ^ 2 - 1 := by
          have hm1 : ((-1 : ℤ), (-1 : ℤ)) ∈ Icc (-1 : ℤ) m ×ˢ Icc (-1 : ℤ) m := by
            simp only [mem_product, mem_Icc]; omega
          change ((Icc (-1 : ℤ) m ×ˢ Icc (-1 : ℤ) m).erase (-1, -1)).card = _
          rw [card_erase_of_mem hm1, card_product, Int.card_Icc]
          have : ((m : ℤ) + 1 - -1).toNat = m + 2 := by omega
          rw [this, sq]
        rw [hFc]; simp only [H₂, card_singleton]; dsimp only [n₁]
        have : (m + 2) ^ 2 = m ^ 2 + 4 * m + 4 := by ring1
        omega
      have hne12 : H₁ ≠ H₂ := by
        intro h; have : ((0 : ℤ), (0 : ℤ)) ∈ H₁ := h ▸ by simp [H₂]
        exact (mem_sdiff.mp this).2 (by simp [pock])
      refine ⟨P, H₁, H₂, hPP, ?_, ?_, hne12, hH1c, by simp [H₂], hPc⟩
      · refine ⟨sdiff_disjoint.mono_right subset_union_left, h1P, ?_⟩
        rintro ⟨a, b⟩ hu ⟨c, d⟩ huv
        by_cases hv : (c, d) ∈ H₁
        · exact Or.inl hv
        · right; refine mem_sdiff.mpr ⟨?_, fun h => (mem_union.mp h).elim hv fun h2 => ?_⟩
          · simp only [H₁, box, pock, F, mem_sdiff, mem_erase, mem_product,
              mem_Ico, mem_Icc, mem_insert, mem_singleton,
              ne_eq, Prod.mk.injEq, Adj4] at hu huv ⊢; omega
          · simp only [H₁, box, pock, H₂, mem_sdiff, mem_product, mem_Ico,
              mem_insert, mem_singleton, Prod.mk.injEq, Adj4] at hu h2 huv; omega
      · refine ⟨sdiff_disjoint.mono_right subset_union_right, h2P, ?_⟩
        rintro ⟨a, b⟩ hu ⟨c, d⟩ huv
        by_cases hv : (c, d) ∈ H₂
        · exact Or.inl hv
        · right; refine mem_sdiff.mpr ⟨?_, fun h => (mem_union.mp h).elim (fun h1 => ?_) hv⟩
          · simp only [H₂, F, mem_singleton, mem_erase, mem_product,
              mem_Icc, ne_eq, Prod.mk.injEq, Adj4] at hu huv ⊢; omega
          · simp only [H₁, box, pock, H₂, mem_sdiff, mem_product, mem_Ico,
              mem_insert, mem_singleton, Prod.mk.injEq, Adj4] at h1 hu huv; omega
    · rintro _ ⟨P, H₁, H₂, hP, h₁, h₂, hne, hc₁, hc₂, rfl⟩
      classical
      rw [← hform]; exact (min_multi_hole_size (n₁ + 1) (by omega)).2
        ⟨P, {H₁, H₂}, hP, fun H hH => by
            simp only [mem_insert, mem_singleton] at hH; rcases hH with rfl | rfl <;> assumption,
          by rw [card_pair hne], by rw [sum_pair hne, hc₁, hc₂], rfl⟩
    · refine ⟨m, m, 1, 1, by change m ^ 2 - 3 ≤ m * m; rw [← sq]; omega, by norm_num, ?_⟩
      have : max m 1 = m := Nat.max_eq_left (by omega)
      simp only [this, min_self]; ring1
    · rintro _ ⟨w₁, l₁, w₂, l₂, h1, h2, rfl⟩
      have hwl : 2 * m ≤ w₁ + l₁ := by rw [← hs1]; exact ceil_two_sqrt_le_add h1
      have hw2 : 1 ≤ w₂ := by by_contra h; simp [show w₂ = 0 by omega] at h2
      have hl2 : 1 ≤ l₂ := by by_contra h; simp [show l₂ = 0 by omega] at h2
      omega

/-! ### Section 4: Exact connectivity-variant matrix (`a_loop`, `a_{4,8}`, and `a_{8,4}`) -/

/-- **Main Theorem 4a (Exact Cyclic / Non-Tree Enclosing Minimum)**: for every `n ≥ 1`, the least
cardinality of a cyclic (non-tree, e.g. `2`-connected loop) polyomino admitting a hole of size `n`
is `2 * ⌈2 * √n⌉₊ + 4`. -/
theorem min_cyclic_enclosing_size (n : ℕ) (hn : 1 ≤ n) :
    IsLeast (cyclicEnclosingSizes n) (2 * ⌈2 * Real.sqrt (n : ℝ)⌉₊ + 4) := by
  refine ⟨?_, ?_⟩
  · rcases exists_quasiFrame n hn with ⟨hP₀, hH₀, hcH₀, hcP₀, _⟩
    rcases quasiSquare_params hn with ⟨_, hwl, hl1, _, _, hlo, hhi⟩
    set s := sNat n; set w := (s + 1) / 2; set l := s / 2; set r := n - w * (l - 1)
    let c : ℤ × ℤ := ((w : ℤ), (-1 : ℤ))
    set P₀ := quasiFrame w l r; set H := quasiHole w l r
    let P := insert c P₀
    have hc_notP : c ∉ P₀ := fun h => by
      have hf := (mem_sdiff.mp h).1; rw [mem_quasiFill] at hf; exact hf.1 rfl
    have hc_notH : c ∉ H := fun h => by rw [mem_quasiHole] at h; simp only [c] at h; omega
    have h1 : ((w : ℤ) - 1, (-1 : ℤ)) ∈ P₀ := mem_sdiff.mpr
      ⟨by rw [mem_quasiFill]; simp only [ne_eq, Prod.mk.injEq]; omega,
       by rw [mem_quasiHole]; dsimp only; omega⟩
    have h2 : ((w : ℤ), (0 : ℤ)) ∈ P₀ := mem_sdiff.mpr
      ⟨by rw [mem_quasiFill]; simp only [ne_eq, Prod.mk.injEq]; omega, by
        have hrw : r ≤ w := by
          rcases Nat.exists_eq_succ_of_ne_zero (show l ≠ 0 by omega) with ⟨l', hl'⟩
          have : w * (l - 1) + w = w * l := by
            rw [hl', show l'.succ - 1 = l' from rfl, Nat.succ_eq_add_one]; ring1
          omega
        rw [mem_quasiHole]; clear_value r w l; simp only; omega⟩
    have hPpoly : IsPolyomino P := ⟨⟨c, mem_insert_self c P₀⟩, by
      have : P = P₀ ∪ {c} := by ext q; simp [P]
      rw [this]; exact isFourConnected_union_of_all_touch hP₀.2 fun q hq => by
        rw [mem_singleton] at hq; subst hq
        exact ⟨(w - 1, -1), h1, adj4_cases.mpr (Or.inl (by ext <;> simp [c]))⟩⟩
    have hdegc : 2 ≤ deg4In P₀ c := one_lt_card.mpr
      ⟨(w - 1, -1), mem_filter.mpr
          ⟨mem_neighbors4.mpr (adj4_cases.mpr (Or.inr (Or.inl rfl))), h1⟩,
       (w, 0), mem_filter.mpr
          ⟨mem_neighbors4.mpr (adj4_cases.mpr (Or.inr (Or.inr (Or.inl (by simp [c]))))), h2⟩,
       by intro h; injection h; omega⟩
    have hintP := directedInternal_erase P (mem_insert_self c P₀)
    rw [erase_insert hc_notP] at hintP; have hint0 := polyomino_internal_ge hP₀
    have hPcard : P.card = 2 * s + 4 := by rw [card_insert_of_notMem hc_notP, hcP₀]
    have hcyc : IsCyclicPolyomino P := ⟨hPpoly, by omega⟩
    have hHole : IsHole P H := ⟨disjoint_insert_left.mpr ⟨hc_notH, hH₀.1⟩, hH₀.2.1,
      fun u hu v huv => (hH₀.2.2 u hu v huv).imp_right fun hv => mem_insert_of_mem hv⟩
    exact ⟨P, H, hcyc, hHole, hcH₀, hPcard⟩
  · rintro _ ⟨P, H, hP, hH, rfl, rfl⟩
    have hF : IsPolyomino (P ∪ H) := by
      have := fill_isPolyomino hP.1 (Hs := {H}) (fun K hK => by
        rw [mem_singleton] at hK; rwa [hK])
      simpa using this
    have hdec := boundary_decomposition_single hH
    have hpP := cyclicPolyomino_perimeter_le hP
    have hpH := polyomino_perimeter_ge hH.2.1
    have hpF := polyomino_perimeter_ge hF
    rcases span_fill_ge hH.2.2 subset_union_left subset_union_right hH.2.1.1
      with ⟨hx, hy⟩
    have hs := ceil_two_sqrt_le_add (card_le_xSpan_mul_ySpan H)
    change 2 * sNat H.card + 4 ≤ P.card
    omega

/-- **Main Theorem 4b (Exact Strong Jordan / `8`-Connected-Hole Enclosing Minimum)**: for every
`n ≥ 1`, the least cardinality of a polyomino admitting a strong (`8`-connected) hole of size `n`
is `2 * ⌈2 * √n⌉₊ + 4`. -/
theorem min_strong_enclosing_size (n : ℕ) (hn : 1 ≤ n) :
    IsLeast (strongEnclosingSizes n) (2 * ⌈2 * Real.sqrt (n : ℝ)⌉₊ + 4) := by
  refine ⟨?_, ?_⟩
  · rcases exists_quasiFrame n hn with ⟨hP₀, hH₀, hcH₀, hcP₀, _⟩
    rcases quasiSquare_params hn with ⟨_, hwl, hl1, _, _, hlo, hhi⟩
    set s := sNat n; set w := (s + 1) / 2; set l := s / 2; set r := n - w * (l - 1)
    let c : ℤ × ℤ := ((w : ℤ), (-1 : ℤ))
    set P₀ := quasiFrame w l r; set H := quasiHole w l r
    let P := insert c P₀
    have hc_notP : c ∉ P₀ := fun h =>
      (mem_quasiFill.mp (mem_sdiff.mp h).1).1 rfl
    have hc_notH : c ∉ H := fun h => by rw [mem_quasiHole] at h; simp only [c] at h; omega
    have h1 : ((w : ℤ) - 1, (-1 : ℤ)) ∈ P₀ := mem_sdiff.mpr
      ⟨by rw [mem_quasiFill]; simp only [ne_eq, Prod.mk.injEq]; omega,
       by rw [mem_quasiHole]; dsimp only; omega⟩
    have hPpoly : IsPolyomino P := ⟨⟨c, mem_insert_self c P₀⟩, by
      have : P = P₀ ∪ {c} := by ext q; simp [P]
      rw [this]; exact isFourConnected_union_of_all_touch hP₀.2 fun q hq => by
        rw [mem_singleton] at hq; subst hq
        exact ⟨(w - 1, -1), h1, adj4_cases.mpr (Or.inl (by ext <;> simp [c]))⟩⟩
    have hHplet : IsPolyplet H := ⟨hH₀.2.1.1, fun p hp q hq =>
      rtg_mono (fun _ _ h => ⟨h.1, h.2.1, adj4_imp_adj8 h.2.2⟩)
        (hH₀.2.1.2 p hp q hq)⟩
    have hStrong : IsStrongHole P H := by
      refine ⟨disjoint_insert_left.mpr ⟨hc_notH, hH₀.1⟩, hHplet, fun ⟨a, b⟩ hu ⟨x, y⟩ huv => ?_⟩
      by_cases hv : (x, y) ∈ H
      · exact Or.inl hv
      · right
        by_cases hvc : (x, y) = c
        · rw [hvc]; exact mem_insert_self c P₀
        · refine mem_insert_of_mem (mem_sdiff.mpr ⟨?_, hv⟩)
          rw [mem_quasiHole] at hu; rw [mem_quasiFill]
          have hls : ((l - 1 : ℕ) : ℤ) = (l : ℤ) - 1 := by omega
          have hrw : r ≤ w := by
            rcases Nat.exists_eq_succ_of_ne_zero (show l ≠ 0 by omega) with ⟨l', hl'⟩
            have : w * (l - 1) + w = w * l := by
              rw [hl', show l'.succ - 1 = l' from rfl, Nat.succ_eq_add_one]; ring1
            omega
          have : (r : ℤ) ≤ w := by exact_mod_cast hrw
          clear_value r w l; dsimp only [c] at hu huv hvc ⊢
          simp only [Adj8, hls, ne_eq, Prod.mk.injEq] at hu huv hvc ⊢
          rcases hu with hu | hu <;> omega
    exact ⟨P, H, hPpoly, hStrong, hcH₀, by rw [card_insert_of_notMem hc_notP, hcP₀]; rfl⟩
  · rintro _ ⟨P, H, hP, hH, rfl, rfl⟩
    have h4sub : ∀ u ∈ H, ∀ v, Adj4 u v → v ∈ H ∨ v ∈ P :=
      fun u hu v huv => hH.2.2 u hu v (adj4_imp_adj8 huv)
    have h8sub : corona8 H ⊆ P := fun v hv => by
      rcases mem_corona8.mp hv with ⟨hvH, u, huH, huv⟩
      exact (hH.2.2 u huH v huv).resolve_left hvH
    let F := P ∪ H
    have hFne : F.Nonempty := hP.1.mono subset_union_left
    have hdec : edgePerimeter F + edgePerimeter H ≤ edgePerimeter P := by
      let rev := (directedBoundary H).image Prod.swap
      have hsub : directedBoundary F ∪ rev ⊆ directedBoundary P := union_subset
        (fun ⟨u, v⟩ he => by
          rcases mem_directedBoundary.mp he with ⟨huF, hvF, huv⟩
          rcases mem_union.mp huF with huP | huH
          · exact mem_directedBoundary.mpr ⟨huP, fun h => hvF (mem_union_left H h), huv⟩
          · rcases h4sub u huH v huv with h1 | h2
            · exact absurd (mem_union_right P h1) hvF
            · exact absurd (mem_union_left H h2) hvF)
        (fun e he => by
          rcases mem_image.mp he with ⟨⟨u, v⟩, hb, rfl⟩
          rcases mem_directedBoundary.mp hb with ⟨huH, hvH, huv⟩
          exact mem_directedBoundary.mpr ⟨(h4sub u huH v huv).resolve_left hvH,
            disjoint_right.mp hH.1 huH, adj4_symm huv⟩)
      have hd : Disjoint (directedBoundary F) rev := by
        rw [disjoint_left]; intro e heF heR
        rcases mem_image.mp heR with ⟨⟨u, v⟩, hb, rfl⟩
        exact (mem_directedBoundary.mp heF).2.1
          (mem_union_right P (mem_directedBoundary.mp hb).1)
      have hle := card_le_card hsub
      rw [card_union_of_disjoint hd, card_image_of_injective _ Prod.swap_injective] at hle
      exact hle
    have hFplet : IsPolyplet F := by
      have hp1 : IsEightConnected P := fun a ha b hb =>
        rtg_mono (fun _ _ h => ⟨h.1, h.2.1, adj4_imp_adj8 h.2.2⟩) (hP.2 a ha b hb)
      obtain ⟨y, hy⟩ := exists_xMax hH.2.1.1
      have htouch : (xMax H hH.2.1.1 + 1, y) ∈ P :=
        (h4sub _ hy _ (adj4_cases.mpr (Or.inl rfl))).resolve_left fun h => by
          have := mem_le_xMax hH.2.1.1 h; omega
      have hstep : Walk8 F
          (xMax H hH.2.1.1 + 1, y) (xMax H hH.2.1.1, y) :=
        Relation.ReflTransGen.single ⟨mem_union_left H htouch,
          mem_union_right P hy, adj4_imp_adj8 (adj4_cases.mpr (Or.inr (Or.inl (by simp))))⟩
      refine ⟨⟨_, mem_union_left H htouch⟩, fun a ha b hb => ?_⟩
      have toR : ∀ q ∈ F, Walk8 F
          (xMax H hH.2.1.1 + 1, y) q := fun q hq => by
        rcases mem_union.mp hq with hqP | hqH
        · exact rtg_mono
            (fun _ _ h => ⟨mem_union_left H h.1, mem_union_left H h.2.1, h.2.2⟩)
            (hp1 _ htouch q hqP)
        · exact hstep.trans (rtg_mono
            (fun _ _ h => ⟨mem_union_right P h.1, mem_union_right P h.2.1, h.2.2⟩)
            (hH.2.1.2 _ hy q hqH))
      exact (rtg_symm (fun _ _ h => ⟨h.2.1, h.1, adj8_symm h.2.2⟩)
        (toR a ha)).trans (toR b hb)
    have hpP := polyomino_perimeter_le hP
    rcases polyplet_perimeter_ge_and_iff hH.2.1 with ⟨hpH, hiffH⟩
    rcases polyplet_perimeter_ge_and_iff hFplet with ⟨hpF, _⟩
    rcases span_fill_ge h4sub subset_union_left subset_union_right hH.2.1.1
      with ⟨hxF, hyF⟩
    have hs := ceil_two_sqrt_le_add (card_le_xSpan_mul_ySpan H)
    change 2 * sNat H.card + 4 ≤ P.card
    by_contra hlt
    have hspF : xSpan H + 2 ≤ xSpan F ∧ ySpan H + 2 ≤ ySpan F :=
      span_fill_ge h4sub (hPF := subset_union_left) subset_union_right hH.2.1.1
    have hocH : IsOrthogonallyConvex H := hiffH.mp (by omega)
    have hsp : xSpan H + ySpan H = sNat H.card := by omega
    have hc8_ge : ∀ (S : Finset (ℤ × ℤ)), IsPolyplet S → IsOrthogonallyConvex S →
        2 * (xSpan S + ySpan S) + 4 ≤ (corona8 S).card := by
      intro S hSp hocS
      have hdeg_ge2 : ∀ v ∈ corona8 S, 2 ≤ deg4In (corona8 S) v := by
        rintro ⟨x, y⟩ hv
        have hx0 := (mem_corona8.mp hv).1
        have nbx : ¬ ((x + 1, y) ∈ S ∧ (x - 1, y) ∈ S) := fun ⟨a, b⟩ =>
          hx0 (hocS.2 y (x - 1) (x + 1) x b a (by omega) (by omega))
        have nby : ¬ ((x, y + 1) ∈ S ∧ (x, y - 1) ∈ S) := fun ⟨a, b⟩ =>
          hx0 (hocS.1 x (y - 1) (y + 1) y b a (by omega) (by omega))
        have pair2 : ∀ sx sy : ℤ, (sx = 1 ∨ sx = -1) → (sy = 1 ∨ sy = -1) →
            (x + sx, y) ∈ S → (x, y + sy) ∈ S → 2 ≤ deg4In (corona8 S) (x, y) := by
          intro sx sy hsx hsy hA hB
          have hnA : (x - sx, y) ∉ S := fun h => by
            rcases hsx with rfl | rfl
            · exact nbx ⟨hA, h⟩
            · exact nbx ⟨by simpa [sub_eq_add_neg] using h, by simpa [sub_eq_add_neg] using hA⟩
          have hnB : (x, y - sy) ∉ S := fun h => by
            rcases hsy with rfl | rfl
            · exact nby ⟨hB, h⟩
            · exact nby ⟨by simpa [sub_eq_add_neg] using h, by simpa [sub_eq_add_neg] using hB⟩
          exact two_neighbors_deg_ge_two (a := (x - sx, y)) (b := (x, y - sy))
            (fun e => by have := Prod.mk.inj e; omega)
            (adj4_mk (by rcases hsx with rfl | rfl <;> simp))
            (mem_corona8.mpr ⟨hnA, (x, y + sy), hB, adj8_mk
              (fun e => by have := Prod.mk.inj e; omega)
              (by rcases hsx with rfl | rfl <;> simp) (by rcases hsy with rfl | rfl <;> simp)⟩)
            (adj4_mk (by rcases hsy with rfl | rfl <;> simp))
            (mem_corona8.mpr ⟨hnB, (x + sx, y), hA, adj8_mk
              (fun e => by have := Prod.mk.inj e; omega)
              (by rcases hsx with rfl | rfl <;> simp) (by rcases hsy with rfl | rfl <;> simp)⟩)
        by_cases h1 : (x + 1, y) ∈ S
        · by_cases h3 : (x, y + 1) ∈ S
          · exact pair2 1 1 (Or.inl rfl) (Or.inl rfl) h1 h3
          · by_cases h4 : (x, y - 1) ∈ S
            · exact pair2 1 (-1) (Or.inl rfl) (Or.inr rfl) h1 (by simpa [sub_eq_add_neg] using h4)
            · exact two_neighbors_deg_ge_two (a := (x, y + 1)) (b := (x, y - 1))
                (fun e => by have := Prod.mk.inj e; omega) (adj4_mk (by simp))
                (mem_corona8.mpr ⟨h3, (x + 1, y), h1, adj8_mk
                  (fun e => by have := Prod.mk.inj e; omega) (by simp) (by simp)⟩)
                (adj4_mk (by simp))
                (mem_corona8.mpr ⟨h4, (x + 1, y), h1, adj8_mk
                  (fun e => by have := Prod.mk.inj e; omega) (by simp) (by simp)⟩)
        · by_cases h2 : (x - 1, y) ∈ S
          · by_cases h3 : (x, y + 1) ∈ S
            · exact pair2 (-1) 1 (Or.inr rfl) (Or.inl rfl) (by simpa [sub_eq_add_neg] using h2) h3
            · by_cases h4 : (x, y - 1) ∈ S
              · exact pair2 (-1) (-1) (Or.inr rfl) (Or.inr rfl)
                  (by simpa [sub_eq_add_neg] using h2) (by simpa [sub_eq_add_neg] using h4)
              · exact two_neighbors_deg_ge_two (a := (x, y + 1)) (b := (x, y - 1))
                  (fun e => by have := Prod.mk.inj e; omega) (adj4_mk (by simp))
                  (mem_corona8.mpr ⟨h3, (x - 1, y), h2, adj8_mk
                    (fun e => by have := Prod.mk.inj e; omega) (by simp) (by simp)⟩)
                  (adj4_mk (by simp))
                  (mem_corona8.mpr ⟨h4, (x - 1, y), h2, adj8_mk
                    (fun e => by have := Prod.mk.inj e; omega) (by simp) (by simp)⟩)
          · by_cases h3 : (x, y + 1) ∈ S
            · exact two_neighbors_deg_ge_two (a := (x + 1, y)) (b := (x - 1, y))
                (fun e => by have := Prod.mk.inj e; omega) (adj4_mk (by simp))
                (mem_corona8.mpr ⟨h1, (x, y + 1), h3, adj8_mk
                  (fun e => by have := Prod.mk.inj e; omega) (by simp) (by simp)⟩)
                (adj4_mk (by simp))
                (mem_corona8.mpr ⟨h2, (x, y + 1), h3, adj8_mk
                  (fun e => by have := Prod.mk.inj e; omega) (by simp) (by simp)⟩)
            · by_cases h4 : (x, y - 1) ∈ S
              · exact two_neighbors_deg_ge_two (a := (x + 1, y)) (b := (x - 1, y))
                  (fun e => by have := Prod.mk.inj e; omega) (adj4_mk (by simp))
                  (mem_corona8.mpr ⟨h1, (x, y - 1), h4, adj8_mk
                    (fun e => by have := Prod.mk.inj e; omega) (by simp) (by simp)⟩)
                  (adj4_mk (by simp))
                  (mem_corona8.mpr ⟨h2, (x, y - 1), h4, adj8_mk
                    (fun e => by have := Prod.mk.inj e; omega) (by simp) (by simp)⟩)
              · have hvD : (x, y) ∈ corona8 S \ corona4 S := mem_sdiff.mpr ⟨hv, fun hc4 => by
                  rcases mem_corona4.mp hc4 with ⟨_, ⟨a, b⟩, haS, ha⟩
                  have hc : (a = x + 1 ∧ b = y) ∨ (a = x - 1 ∧ b = y) ∨
                      (a = x ∧ b = y + 1) ∨ (a = x ∧ b = y - 1) := by unfold Adj4 at ha; omega
                  rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
                    contradiction⟩
                have dcase : ∀ sx sy : ℤ, (sx = 1 ∨ sx = -1) → (sy = 1 ∨ sy = -1) →
                    (x + sx, y + sy) ∈ S → (x + sx, y) ∉ S → (x, y + sy) ∉ S →
                    2 ≤ deg4In (corona8 S) (x, y) := fun sx sy hsx hsy hd hn1 hn2 =>
                  two_neighbors_deg_ge_two (a := (x + sx, y)) (b := (x, y + sy))
                    (fun e => by have := Prod.mk.inj e; omega)
                    (adj4_mk (by rcases hsx with rfl | rfl <;> simp))
                    (corona4_subset_corona8 S (mem_corona4.mpr
                      ⟨hn1, (x + sx, y + sy), hd, adj4_mk (by rcases hsy with rfl | rfl <;> simp)⟩))
                    (adj4_mk (by rcases hsy with rfl | rfl <;> simp))
                    (corona4_subset_corona8 S (mem_corona4.mpr
                      ⟨hn2, (x + sx, y + sy), hd, adj4_mk (by rcases hsx with rfl | rfl <;> simp)⟩))
                rcases (mem_diag_corona_iff.mp hvD).2.2.2.2.2 with hd | hd | hd | hd
                · exact dcase 1 1 (Or.inl rfl) (Or.inl rfl) hd h1 h3
                · exact dcase 1 (-1) (Or.inl rfl) (Or.inr rfl)
                    (by simpa [sub_eq_add_neg] using hd) h1 (by simpa [sub_eq_add_neg] using h4)
                · exact dcase (-1) 1 (Or.inr rfl) (Or.inl rfl)
                    (by simpa [sub_eq_add_neg] using hd) (by simpa [sub_eq_add_neg] using h2) h3
                · exact dcase (-1) (-1) (Or.inr rfl) (Or.inr rfl)
                    (by simpa [sub_eq_add_neg] using hd) (by simpa [sub_eq_add_neg] using h2)
                    (by simpa [sub_eq_add_neg] using h4)
      have hint : 2 * (corona8 S).card ≤ (directedInternal (corona8 S)).card := by
        have heq : directedInternal (corona8 S) = (corona8 S).biUnion fun v =>
            ((neighbors4 v).filter (· ∈ corona8 S)).image fun u => (v, u) := by
          ext ⟨u, v⟩
          simp only [mem_directedInternal, mem_biUnion, mem_image, mem_filter,
            mem_neighbors4, Prod.mk.injEq]
          exact ⟨fun ⟨hu, hv, huv⟩ => ⟨u, hu, v, ⟨huv, hv⟩, rfl, rfl⟩,
            fun ⟨_, hu, _, ⟨huv, hv⟩, rfl, rfl⟩ => ⟨hu, hv, huv⟩⟩
        rw [heq, card_biUnion]
        · calc 2 * (corona8 S).card = ∑ _v ∈ corona8 S, 2 := by
                rw [sum_const, smul_eq_mul, mul_comm]
            _ ≤ ∑ v ∈ corona8 S, deg4In (corona8 S) v :=
                sum_le_sum fun v hv => hdeg_ge2 v hv
            _ = _ := sum_congr rfl fun v _ =>
                (card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).2).symm
        · intro v₁ _ v₂ _ hne; refine disjoint_left.mpr fun e h₁ h₂ => ?_
          simp only [mem_image] at h₁ h₂
          rcases h₁ with ⟨_, _, rfl⟩; rcases h₂ with ⟨_, _, h⟩; exact hne (Prod.mk.inj h).1.symm
      have hper_le : edgePerimeter (corona8 S) ≤ 2 * (corona8 S).card := by
        have := perimeter_add_internal (corona8 S); omega
      let G := corona8 S ∪ S
      have hGne : G.Nonempty := hSp.1.mono subset_union_right
      have hdecG : edgePerimeter G + edgePerimeter S ≤ edgePerimeter (corona8 S) := by
        let revS := (directedBoundary S).image Prod.swap
        have h1 : directedBoundary G ⊆ directedBoundary (corona8 S) := fun ⟨u, v⟩ he => by
          rcases mem_directedBoundary.mp he with ⟨hu, hv, huv⟩
          rcases mem_union.mp hu with huc | huS
          · exact mem_directedBoundary.mpr ⟨huc, fun h => hv (mem_union_left S h), huv⟩
          · exact absurd (if hvS : v ∈ S then mem_union_right _ hvS
              else mem_union_left _ (corona4_subset_corona8 S
                (mem_corona4.mpr ⟨hvS, u, huS, huv⟩))) hv
        have h2 : revS ⊆ directedBoundary (corona8 S) := fun e he => by
          rcases mem_image.mp he with ⟨⟨u, v⟩, hb, rfl⟩
          rcases mem_directedBoundary.mp hb with ⟨hu, hv, huv⟩
          exact mem_directedBoundary.mpr
            ⟨corona4_subset_corona8 S (mem_corona4.mpr ⟨hv, u, hu, huv⟩),
              fun h => (mem_corona8.mp h).1 hu, adj4_symm huv⟩
        have hd : Disjoint (directedBoundary G) revS := disjoint_left.mpr fun e hA hB => by
          rcases mem_image.mp hB with ⟨⟨u, v⟩, hb, rfl⟩
          exact (mem_directedBoundary.mp hA).2.1
            (mem_union_right _ (mem_directedBoundary.mp hb).1)
        have hle := card_le_card (union_subset h1 h2)
        rwa [card_union_of_disjoint hd, card_image_of_injective _ Prod.swap_injective] at hle
      have hGplet : IsPolyplet G := ⟨hGne, fun p hp q hq => by
        have stepS : ∀ w ∈ G, ∃ u ∈ S, w = u ∨ Adj8 u w := fun w hw => by
          rcases mem_union.mp hw with hc | hs
          · rcases mem_corona8.mp hc with ⟨_, u, hu, ha⟩; exact ⟨u, hu, Or.inr ha⟩
          · exact ⟨w, hs, Or.inl rfl⟩
        obtain ⟨u, hu, hpu⟩ := stepS p hp; obtain ⟨v, hv, hqv⟩ := stepS q hq
        have mid : Walk8 G u v :=
          rtg_mono (fun a b h => ⟨mem_union_right _ h.1,
            mem_union_right _ h.2.1, h.2.2⟩) (hSp.2 u hu v hv)
        have h1 : Walk8 G p u := by
          rcases hpu with rfl | ha
          · exact Relation.ReflTransGen.refl
          · exact Relation.ReflTransGen.single ⟨hp, mem_union_right _ hu, adj8_symm ha⟩
        have h2 : Walk8 G v q := by
          rcases hqv with rfl | ha
          · exact Relation.ReflTransGen.refl
          · exact Relation.ReflTransGen.single ⟨mem_union_right _ hv, hq, ha⟩
        exact (h1.trans mid).trans h2⟩
      have hbox := hole_inside_fill_box
        (fun u hu v huv => if hv : v ∈ S then Or.inl hv
          else Or.inr (corona4_subset_corona8 S (mem_corona4.mpr ⟨hv, u, hu, huv⟩)))
        subset_union_left subset_union_right hSp.1 hGne
      have hspG : xSpan S + 2 ≤ xSpan G ∧ ySpan S + 2 ≤ ySpan G := by
        have := xSpan_eq hSp.1; have := xSpan_eq hGne
        have := ySpan_eq hSp.1; have := ySpan_eq hGne
        rcases hbox with ⟨b1, b2, b3, b4⟩
        change xMin G hGne + 1 ≤ xMin S hSp.1 at b1
        change xMax S hSp.1 + 1 ≤ xMax G hGne at b2
        change yMin G hGne + 1 ≤ yMin S hSp.1 at b3
        change yMax S hSp.1 + 1 ≤ yMax G hGne at b4; omega
      have hpS := (polyplet_perimeter_ge_and_iff hSp).1
      have hpG := (polyplet_perimeter_ge_and_iff hGplet).1
      omega
    have := (hc8_ge H hH.2.1 hocH).trans (card_le_card h8sub)
    omega

/-! #### Exact `8`-connected polyplet minimum `a_{8,4}(n)` via telescoping parity-Minkowski shift -/

private lemma card_unit_square_shift {A : Finset (ℤ × ℤ)} (hA : A.Nonempty) (sx sy : ℤ)
    (hsx : sx = 1 ∨ sx = -1) (hsy : sy = 1 ∨ sy = -1) :
    let N := A.biUnion fun p => {p, (p.1 + sx, p.2), (p.1, p.2 + sy), (p.1 + sx, p.2 + sy)}
    A.card + (A.image Prod.fst).card + (A.image Prod.snd).card + 1 ≤ N.card := by
  intro N
  let B := A ∪ A.image fun p => (p.1 + sx, p.2)
  let rowS : ℤ → Finset ℤ := fun b => (A.filter fun p => p.2 = b).image Prod.fst
  have rowExt_ex : ∀ b ∈ A.image Prod.snd, ∃ x : ℤ, (x, b) ∈ B \ A := by
    intro b hb
    rcases mem_image.mp hb with ⟨⟨a₀, b₀⟩, hab₀, rfl⟩
    have hne : (rowS b₀).Nonempty :=
      ⟨a₀, mem_image.mpr ⟨(a₀, b₀), mem_filter.mpr ⟨hab₀, rfl⟩, rfl⟩⟩
    rcases hsx with rfl | rfl
    · refine ⟨(rowS b₀).max' hne + 1, mem_sdiff.mpr ⟨?_, fun hmem => ?_⟩⟩
      · rcases mem_image.mp (max'_mem (rowS b₀) hne) with ⟨⟨a', b'⟩, hp', he⟩
        rcases mem_filter.mp hp' with ⟨ha'A, hb'e⟩
        exact mem_union_right _
          (mem_image.mpr ⟨(a', b'), ha'A, Prod.ext (by dsimp at he ⊢; rw [he]) hb'e⟩)
      · exact absurd (Finset.le_max' (rowS b₀) _ (mem_image.mpr
          ⟨(_, b₀), mem_filter.mpr ⟨hmem, rfl⟩, rfl⟩)) (by omega)
    · refine ⟨(rowS b₀).min' hne - 1, mem_sdiff.mpr ⟨?_, fun hmem => ?_⟩⟩
      · rcases mem_image.mp (min'_mem (rowS b₀) hne) with ⟨⟨a', b'⟩, hp', he⟩
        rcases mem_filter.mp hp' with ⟨ha'A, hb'e⟩
        exact mem_union_right _
          (mem_image.mpr ⟨(a', b'), ha'A, Prod.ext (by dsimp at he ⊢; rw [he]; ring1) hb'e⟩)
      · exact absurd (min'_le (rowS b₀) _ (mem_image.mpr
          ⟨(_, b₀), mem_filter.mpr ⟨hmem, rfl⟩, rfl⟩)) (by omega)
  let rowExt : ℤ → ℤ × ℤ := fun b =>
    if hb : b ∈ A.image Prod.snd then (Classical.choose (rowExt_ex b hb), b) else (0, b)
  have hrow_sub : (A.image Prod.snd).image rowExt ⊆ B \ A := by
    intro q hq; rcases mem_image.mp hq with ⟨b, hb, rfl⟩
    simp only [rowExt, dif_pos hb]; exact Classical.choose_spec (rowExt_ex b hb)
  have hrow_inj : Function.Injective rowExt := fun b₁ b₂ h => by
    have := congrArg Prod.snd h; dsimp only [rowExt] at this; split_ifs at this <;> exact this
  have hBcard : A.card + (A.image Prod.snd).card ≤ B.card := by
    have hAB : A ⊆ B := subset_union_left
    have h1 := card_le_card hrow_sub
    rw [card_image_of_injective _ hrow_inj, card_sdiff_of_subset hAB] at h1
    have := card_le_card hAB; omega
  have hBproj : (A.image Prod.fst).card + 1 ≤ (B.image Prod.fst).card := by
    let xs := A.image Prod.fst
    let xnew : ℤ := if sx = 1 then xs.max' (hA.image Prod.fst) + 1
      else xs.min' (hA.image Prod.fst) - 1
    have hnot : xnew ∉ xs := by
      intro hm
      rcases hsx with rfl | rfl
      · simp only [xnew, if_true] at hm
        have := Finset.le_max' xs _ hm; omega
      · simp only [xnew, show (-1 : ℤ) ≠ 1 by omega, if_false] at hm
        have := min'_le xs _ hm; omega
    have hsub : insert xnew xs ⊆ B.image Prod.fst := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hxs
      · rcases hsx with rfl | rfl
        · obtain ⟨⟨a, b⟩, hab, ha⟩ := mem_image.mp (max'_mem xs (hA.image Prod.fst))
          exact mem_image.mpr ⟨(a + 1, b), mem_union_right _
            (mem_image.mpr ⟨(a, b), hab, rfl⟩), by dsimp only [xnew]; rw [if_pos rfl, ← ha]⟩
        · obtain ⟨⟨a, b⟩, hab, ha⟩ := mem_image.mp (min'_mem xs (hA.image Prod.fst))
          exact mem_image.mpr ⟨(a + -1, b), mem_union_right _
            (mem_image.mpr ⟨(a, b), hab, rfl⟩), by
              dsimp only [xnew]; rw [if_neg (by omega), ← ha]; ring1⟩
      · rcases mem_image.mp hxs with ⟨p, hp, rfl⟩
        exact mem_image.mpr ⟨p, mem_union_left _ hp, rfl⟩
    have := card_le_card hsub
    rwa [card_insert_of_notMem hnot] at this
  have hN_eq : N = B ∪ B.image fun p => (p.1, p.2 + sy) := by
    ext q
    simp only [N, B, mem_biUnion, mem_union, mem_image, mem_insert, mem_singleton]; constructor
    · rintro ⟨p, hp, rfl | rfl | rfl | rfl⟩
      · exact Or.inl (Or.inl hp)
      · exact Or.inl (Or.inr ⟨p, hp, rfl⟩)
      · exact Or.inr ⟨p, Or.inl hp, rfl⟩
      · exact Or.inr ⟨(p.1 + sx, p.2), Or.inr ⟨p, hp, rfl⟩, rfl⟩
    · rintro ((hp | ⟨p, hp, rfl⟩) | ⟨_, (hp | ⟨p, hp, rfl⟩), rfl⟩)
      · exact ⟨q, hp, Or.inl rfl⟩
      · exact ⟨p, hp, Or.inr (Or.inl rfl)⟩
      · exact ⟨_, hp, Or.inr (Or.inr (Or.inl rfl))⟩
      · exact ⟨p, hp, Or.inr (Or.inr (Or.inr rfl))⟩
  let colS : ℤ → Finset ℤ := fun a => (B.filter fun p => p.1 = a).image Prod.snd
  have colExt_ex : ∀ a ∈ B.image Prod.fst, ∃ y : ℤ, (a, y) ∈ N \ B := by
    intro a ha
    rcases mem_image.mp ha with ⟨⟨a₀, b₀⟩, hab₀, rfl⟩
    have hne : (colS a₀).Nonempty :=
      ⟨b₀, mem_image.mpr ⟨(a₀, b₀), mem_filter.mpr ⟨hab₀, rfl⟩, rfl⟩⟩
    rcases hsy with rfl | rfl
    · refine ⟨(colS a₀).max' hne + 1, mem_sdiff.mpr ⟨?_, fun hmem => ?_⟩⟩
      · rcases mem_image.mp (max'_mem (colS a₀) hne) with ⟨⟨a', b'⟩, hp', he⟩
        rcases mem_filter.mp hp' with ⟨ha'B, ha'e⟩
        rw [hN_eq]; exact mem_union_right _
          (mem_image.mpr ⟨(a', b'), ha'B, Prod.ext ha'e (by dsimp at he ⊢; rw [he])⟩)
      · exact absurd (Finset.le_max' (colS a₀) _ (mem_image.mpr
          ⟨(a₀, _), mem_filter.mpr ⟨hmem, rfl⟩, rfl⟩)) (by omega)
    · refine ⟨(colS a₀).min' hne - 1, mem_sdiff.mpr ⟨?_, fun hmem => ?_⟩⟩
      · rcases mem_image.mp (min'_mem (colS a₀) hne) with ⟨⟨a', b'⟩, hp', he⟩
        rcases mem_filter.mp hp' with ⟨ha'B, ha'e⟩
        rw [hN_eq]; exact mem_union_right _ (mem_image.mpr
          ⟨(a', b'), ha'B, Prod.ext ha'e (by dsimp at he ⊢; rw [he]; ring1)⟩)
      · exact absurd (min'_le (colS a₀) _ (mem_image.mpr
          ⟨(a₀, _), mem_filter.mpr ⟨hmem, rfl⟩, rfl⟩)) (by omega)
  let colExt : ℤ → ℤ × ℤ := fun a =>
    if ha : a ∈ B.image Prod.fst then (a, Classical.choose (colExt_ex a ha)) else (a, 0)
  have hcol_sub : (B.image Prod.fst).image colExt ⊆ N \ B := by
    intro q hq; rcases mem_image.mp hq with ⟨a, ha, rfl⟩
    simp only [colExt, dif_pos ha]; exact Classical.choose_spec (colExt_ex a ha)
  have hcol_inj : Function.Injective colExt := fun a₁ a₂ h => by
    have := congrArg Prod.fst h; dsimp only [colExt] at this; split_ifs at this <;> exact this
  have hNcard : B.card + (B.image Prod.fst).card ≤ N.card := by
    have h1 := card_le_card hcol_sub
    have hBN : B ⊆ N := by rw [hN_eq]; exact subset_union_left
    rw [card_image_of_injective _ hcol_inj, card_sdiff_of_subset hBN] at h1
    have := card_le_card hBN
    omega
  omega

private lemma polyomino_site_perimeter_bound {H : Finset (ℤ × ℤ)}
    (hH : IsPolyomino H) (hcard2 : 2 ≤ H.card) :
    let t := (corona4 H).card
    6 ≤ t ∧ H.card ≤ (t - 2) ^ 2 / 8 + (if t % 4 = 0 then 1 else 0) := by
  intro t
  let HE := H.filter fun p => (p.1 + p.2) % 2 = 0
  let HO := H.filter fun p => (p.1 + p.2) % 2 ≠ 0
  have hH_split : H.card = HE.card + HO.card :=
    (card_filter_add_card_filter_not (s := H) _).symm
  obtain ⟨p₁, hp₁, p₂, hp₂, hne12⟩ := one_lt_card.mp (show 1 < H.card by omega)
  have hedge : ∃ u ∈ H, ∃ v ∈ H, Adj4 u v := by
    have hw := hH.2 p₁ hp₁ p₂ hp₂
    induction hw with
    | refl => exact absurd rfl hne12
    | @tail b c _ hbc _ => exact ⟨b, hbc.1, c, hbc.2.1, hbc.2.2⟩
  rcases hedge with ⟨u₀, hu₀, v₀, hv₀, huv₀⟩
  have hpar_flip : ∀ u v : ℤ × ℤ, Adj4 u v → ((u.1 + u.2) % 2 = 0 ↔ (v.1 + v.2) % 2 ≠ 0) := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h; rw [adj4_cases] at h; simp only [Prod.mk.injEq] at h; omega
  have hHEne : HE.Nonempty := by
    by_cases h : (u₀.1 + u₀.2) % 2 = 0
    · exact ⟨u₀, mem_filter.mpr ⟨hu₀, h⟩⟩
    · exact ⟨v₀, mem_filter.mpr ⟨hv₀, by have := hpar_flip u₀ v₀ huv₀; omega⟩⟩
  have hHOne : HO.Nonempty := by
    by_cases h : (u₀.1 + u₀.2) % 2 = 0
    · exact ⟨v₀, mem_filter.mpr ⟨hv₀, (hpar_flip u₀ v₀ huv₀).mp h⟩⟩
    · exact ⟨u₀, mem_filter.mpr ⟨hu₀, h⟩⟩
  let phiE : ℤ × ℤ → ℤ × ℤ := fun p => ((p.1 + p.2) / 2, (p.1 - p.2) / 2)
  let phiO : ℤ × ℤ → ℤ × ℤ := fun p => ((p.1 + p.2 - 1) / 2, (p.1 - p.2 - 1) / 2)
  have phiE_inj : Set.InjOn phiE {p : ℤ × ℤ | (p.1 + p.2) % 2 = 0} := by
    rintro ⟨a, b⟩ ha ⟨c, d⟩ hc h
    change (a + b) % 2 = 0 at ha; change (c + d) % 2 = 0 at hc
    simp only [phiE, Prod.mk.injEq] at h; exact Prod.ext (by omega) (by omega)
  have phiO_inj : Set.InjOn phiO {p : ℤ × ℤ | (p.1 + p.2) % 2 ≠ 0} := by
    rintro ⟨a, b⟩ ha ⟨c, d⟩ hc h
    change (a + b) % 2 ≠ 0 at ha; change (c + d) % 2 ≠ 0 at hc
    simp only [phiO, Prod.mk.injEq] at h; exact Prod.ext (by omega) (by omega)
  let A := HE.image phiE
  let B := HO.image phiO
  have hAc : A.card = HE.card := card_image_of_injOn
    (phiE_inj.mono fun p hp => (mem_filter.mp hp).2)
  have hBc : B.card = HO.card := card_image_of_injOn
    (phiO_inj.mono fun p hp => (mem_filter.mp hp).2)
  let NA := A.biUnion fun p => {p, (p.1 + -1, p.2), (p.1, p.2 + -1), (p.1 + -1, p.2 + -1)}
  let NB := B.biUnion fun p => {p, (p.1 + 1, p.2), (p.1, p.2 + 1), (p.1 + 1, p.2 + 1)}
  have hNA_sub : NA \ B ⊆ ((corona4 H).filter fun q => (q.1 + q.2) % 2 ≠ 0).image phiO := by
    intro w hw
    rcases mem_sdiff.mp hw with ⟨hwN, hwB⟩
    simp only [NA, A, mem_biUnion, mem_image, mem_insert, mem_singleton] at hwN
    rcases hwN with ⟨_, ⟨⟨x, y⟩, hxy, rfl⟩, hw4⟩
    rcases mem_filter.mp hxy with ⟨hxyH, hxyE⟩
    let q : ℤ × ℤ := (w.1 + w.2 + 1, w.1 - w.2)
    have hqO : (q.1 + q.2) % 2 ≠ 0 := by simp [q]; omega
    have hphi : phiO q = w := by rcases w with ⟨a, b⟩; simp only [phiO, q, Prod.mk.injEq]; omega
    have hqH : q ∉ H := fun h => hwB (hphi ▸ mem_image_of_mem phiO
      (mem_filter.mpr ⟨h, hqO⟩))
    have hadj : Adj4 (x, y) q := by
      simp only [phiE, q, Adj4] at hw4 ⊢; rcases hw4 with rfl | rfl | rfl | rfl <;> omega
    exact mem_image.mpr ⟨q, mem_filter.mpr
      ⟨mem_corona4.mpr ⟨hqH, (x, y), hxyH, hadj⟩, hqO⟩, hphi⟩
  have hNB_sub : NB \ A ⊆ ((corona4 H).filter fun q => (q.1 + q.2) % 2 = 0).image phiE := by
    intro w hw
    rcases mem_sdiff.mp hw with ⟨hwN, hwA⟩
    simp only [NB, B, mem_biUnion, mem_image, mem_insert, mem_singleton] at hwN
    rcases hwN with ⟨_, ⟨⟨x, y⟩, hxy, rfl⟩, hw4⟩
    rcases mem_filter.mp hxy with ⟨hxyH, hxyO⟩
    let q : ℤ × ℤ := (w.1 + w.2, w.1 - w.2)
    have hqE : (q.1 + q.2) % 2 = 0 := by simp [q]; omega
    have hphi : phiE q = w := by rcases w with ⟨a, b⟩; simp only [phiE, q, Prod.mk.injEq]; omega
    have hqH : q ∉ H := fun h => hwA (hphi ▸ mem_image_of_mem phiE
      (mem_filter.mpr ⟨h, hqE⟩))
    have hadj : Adj4 (x, y) q := by
      simp only [phiO, q, Adj4] at hw4 ⊢; rcases hw4 with rfl | rfl | rfl | rfl <;> omega
    exact mem_image.mpr ⟨q, mem_filter.mpr
      ⟨mem_corona4.mpr ⟨hqH, (x, y), hxyH, hadj⟩, hqE⟩, hphi⟩
  set c₁ := (A.image Prod.fst).card; set r₁ := (A.image Prod.snd).card
  set c₂ := (B.image Prod.fst).card; set r₂ := (B.image Prod.snd).card
  have hshA := card_unit_square_shift (hHEne.image phiE) (-1) (-1) (Or.inr rfl) (Or.inr rfl)
  have hshB := card_unit_square_shift (hHOne.image phiO) 1 1 (Or.inl rfl) (Or.inl rfl)
  have ht_split : t = ((corona4 H).filter fun q => (q.1 + q.2) % 2 = 0).card +
      ((corona4 H).filter fun q => (q.1 + q.2) % 2 ≠ 0).card :=
    (card_filter_add_card_filter_not (s := corona4 H) _).symm
  have htO : (NA \ B).card ≤ ((corona4 H).filter fun q => (q.1 + q.2) % 2 ≠ 0).card :=
    (card_le_card hNA_sub).trans card_image_le
  have htE : (NB \ A).card ≤ ((corona4 H).filter fun q => (q.1 + q.2) % 2 = 0).card :=
    (card_le_card hNB_sub).trans card_image_le
  have hdiffA : NA.card ≤ (NA \ B).card + B.card := by
    have := card_sdiff_add_card_inter NA B
    have := card_le_card (inter_subset_right (s₁ := NA) (s₂ := B)); omega
  have hdiffB : NB.card ≤ (NB \ A).card + A.card := by
    have := card_sdiff_add_card_inter NB A
    have := card_le_card (inter_subset_right (s₁ := NB) (s₂ := A)); omega
  change A.card + c₁ + r₁ + 1 ≤ NA.card at hshA
  change B.card + c₂ + r₂ + 1 ≤ NB.card at hshB
  have ht_ge : c₁ + r₁ + c₂ + r₂ + 2 ≤ t := by omega
  have hc1_pos : 1 ≤ c₁ := card_pos.mpr ((hHEne.image phiE).image Prod.fst)
  have hr1_pos : 1 ≤ r₁ := card_pos.mpr ((hHEne.image phiE).image Prod.snd)
  have hc2_pos : 1 ≤ c₂ := card_pos.mpr ((hHOne.image phiO).image Prod.fst)
  have hr2_pos : 1 ≤ r₂ := card_pos.mpr ((hHOne.image phiO).image Prod.snd)
  have diag_balance : ∀ (g : ℤ × ℤ → ℤ), (∀ u v, Adj4 u v → (g u - g v).natAbs = 1) →
      let IA := (HE.image fun p => g p / 2)
      let IB := (HO.image fun p => (g p - 1) / 2)
      (∀ p ∈ H, (g p) % 2 = 0 ↔ (p.1 + p.2) % 2 = 0) →
      IA.card ≤ IB.card + 1 ∧ IB.card ≤ IA.card + 1 := by
    intro g hg IA IB hpar
    let U := H.image g
    have hUne : U.Nonempty := hH.1.image g
    let u₀ := U.min' hUne
    let u₁ := U.max' hUne
    have hUeq : U = Icc u₀ u₁ := by
      ext z
      simp only [U, mem_image, mem_Icc]
      refine ⟨fun ⟨p, hp, hpe⟩ => hpe ▸ ⟨min'_le U _ (mem_image_of_mem g hp),
        Finset.le_max' U _ (mem_image_of_mem g hp)⟩, fun ⟨hz1, hz2⟩ => ?_⟩
      obtain ⟨pa, hpa, hga⟩ := mem_image.mp (min'_mem U hUne)
      obtain ⟨pb, hpb, hgb⟩ := mem_image.mp (max'_mem U hUne)
      have hwalk : ∀ q, Walk4 H pa q →
          g pa ≤ z → z ≤ g q → ∃ a ∈ H, g a = z := by
        intro q hw h1; induction hw with
        | refl => intro h2; exact ⟨pa, hpa, by omega⟩
        | @tail p q _ hpq ih =>
          intro h2
          by_cases hzp : z ≤ g p
          · exact ih hzp
          · have := hg p q hpq.2.2; exact ⟨q, hpq.2.1, by omega⟩
      exact hwalk pb (hH.2 pa hpa pb hpb) (hga.symm ▸ hz1) (hgb.symm ▸ hz2)
    have hIA_eq : IA = ((Icc u₀ u₁).filter fun z => z % 2 = 0).image (· / 2) := by
      ext a
      simp only [IA, HE, mem_image, mem_filter, ← hUeq]; constructor
      · rintro ⟨p, ⟨hp, hpe⟩, rfl⟩
        exact ⟨g p, ⟨mem_image_of_mem g hp, (hpar p hp).mpr hpe⟩, rfl⟩
      · rintro ⟨z, ⟨huU, hze⟩, rfl⟩
        rcases mem_image.mp huU with ⟨p, hp, rfl⟩
        exact ⟨p, ⟨hp, (hpar p hp).mp hze⟩, rfl⟩
    have hIB_eq : IB = ((Icc u₀ u₁).filter fun z => z % 2 ≠ 0).image fun z => (z - 1) / 2 :=
      by
      ext a
      simp only [IB, HO, mem_image, mem_filter, ← hUeq]; constructor
      · rintro ⟨p, ⟨hp, hpo⟩, rfl⟩
        exact ⟨g p, ⟨mem_image_of_mem g hp, fun h => hpo ((hpar p hp).mp h)⟩, rfl⟩
      · rintro ⟨z, ⟨huU, hzo⟩, rfl⟩
        rcases mem_image.mp huU with ⟨p, hp, rfl⟩
        exact ⟨p, ⟨hp, fun h => hzo ((hpar p hp).mpr h)⟩, rfl⟩
    have hcA : IA.card = ((Icc u₀ u₁).filter fun z => z % 2 = 0).card := by
      rw [hIA_eq]; refine card_image_of_injOn fun a ha b hb h => ?_
      have := (mem_filter.mp ha).2; have := (mem_filter.mp hb).2; omega
    have hcB : IB.card = ((Icc u₀ u₁).filter fun z => z % 2 ≠ 0).card := by
      rw [hIB_eq]; refine card_image_of_injOn fun a ha b hb h => ?_
      have := (mem_filter.mp ha).2; have := (mem_filter.mp hb).2; omega
    rw [hcA, hcB]; have hle_u : u₀ ≤ u₁ := min'_le U u₁ (max'_mem U hUne)
    have hdu : u₁ = u₀ + ((u₁ - u₀).toNat : ℤ) := by omega
    set d := (u₁ - u₀).toNat; rw [hdu]; clear hle_u hcA hcB hIA_eq hIB_eq hUeq
    have hpar_icc : ∀ m : ℕ,
        let e := ((Icc u₀ (u₀ + m)).filter fun z => z % 2 = 0).card
        let o := ((Icc u₀ (u₀ + m)).filter fun z => z % 2 ≠ 0).card
        if m % 2 = 1 then e = o else if u₀ % 2 = 0 then e = o + 1 else o = e + 1 := by
      intro m; induction m with
      | zero =>
        simp only [Nat.zero_mod, zero_ne_one, ↓reduceIte, CharP.cast_eq_zero, add_zero,
          Icc_self, filter_singleton, ne_eq]
        by_cases h : u₀ % 2 = 0
        · simp [h]
        · simp [h]
      | succ m ih =>
        have hins : Icc u₀ (u₀ + ↑(m + 1)) =
            insert (u₀ + ↑(m + 1)) (Icc u₀ (u₀ + m)) := by
          ext z; simp only [mem_Icc, mem_insert]; omega
        have hnm : u₀ + ↑(m + 1) ∉ Icc u₀ (u₀ + m) := by simp [mem_Icc]
        have ce : ∀ (p : ℤ → Prop) [DecidablePred p],
            (insert (u₀ + ↑(m + 1)) ((Icc u₀ (u₀ + m)).filter p)).card =
              ((Icc u₀ (u₀ + m)).filter p).card + 1 := fun p _ =>
          card_insert_of_notMem fun h => hnm (mem_filter.mp h).1
        simp only [hins, filter_insert]
        by_cases hm1 : m % 2 = 1 <;> by_cases hu0 : u₀ % 2 = 0
        · have he : (u₀ + ↑(m + 1)) % 2 = 0 := by omega
          have hne' : ¬ (u₀ + ↑(m + 1)) % 2 ≠ 0 := not_not.mpr he
          rw [if_pos hm1] at ih
          rw [if_neg (by omega), if_pos hu0, if_pos he, if_neg hne', ce]; omega
        · have he : (u₀ + ↑(m + 1)) % 2 ≠ 0 := by omega
          rw [if_pos hm1] at ih
          rw [if_neg (by omega), if_neg hu0, if_neg he, if_pos he, ce]; omega
        · have he : (u₀ + ↑(m + 1)) % 2 ≠ 0 := by omega
          rw [if_neg hm1, if_pos hu0] at ih
          rw [if_pos (by omega), if_neg he, if_pos he, ce]; omega
        · have he : (u₀ + ↑(m + 1)) % 2 = 0 := by omega
          have hne' : ¬ (u₀ + ↑(m + 1)) % 2 ≠ 0 := not_not.mpr he
          rw [if_neg hm1, if_neg hu0] at ih
          rw [if_pos (by omega), if_pos he, if_neg hne', ce]; omega
    have hsp := hpar_icc d; dsimp only at hsp; split_ifs at hsp <;> omega
  have hbal_c := diag_balance (fun p => p.1 + p.2)
    (fun ⟨a, b⟩ ⟨c, d⟩ h => by rw [adj4_cases] at h; simp only [Prod.mk.injEq] at h; omega)
    (fun _ _ => Iff.rfl)
  have hbal_r := diag_balance (fun p => p.1 - p.2)
    (fun ⟨a, b⟩ ⟨c, d⟩ h => by rw [adj4_cases] at h; simp only [Prod.mk.injEq] at h; omega)
    (fun ⟨a, b⟩ _ => by omega)
  have hIAc : (HE.image fun p => (p.1 + p.2) / 2) = A.image Prod.fst := by
    rw [image_image]; rfl
  have hIBc : (HO.image fun p => (p.1 + p.2 - 1) / 2) = B.image Prod.fst := by
    rw [image_image]; rfl
  have hIAr : (HE.image fun p => (p.1 - p.2) / 2) = A.image Prod.snd := by
    rw [image_image]; rfl
  have hIBr : (HO.image fun p => (p.1 - p.2 - 1) / 2) = B.image Prod.snd := by
    rw [image_image]; rfl
  rw [hIAc, hIBc] at hbal_c; rw [hIAr, hIBr] at hbal_r; have hAbox : A.card ≤ c₁ * r₁ := by
    rw [← card_product]; exact card_le_card fun p hp => mem_product.mpr
      ⟨mem_image_of_mem Prod.fst hp, mem_image_of_mem Prod.snd hp⟩
  have hBbox : B.card ≤ c₂ * r₂ := by
    rw [← card_product]; exact card_le_card fun p hp => mem_product.mpr
      ⟨mem_image_of_mem Prod.fst hp, mem_image_of_mem Prod.snd hp⟩
  set p := c₁ + r₁; set q := c₂ + r₂; have hp_am : c₁ * r₁ ≤ p ^ 2 / 4 := by
    have : 4 * (c₁ * r₁) ≤ p ^ 2 := by
      have h : 4 * ((c₁ : ℤ) * r₁) ≤ ((c₁ : ℤ) + r₁) ^ 2 := by linarith [sq_nonneg ((c₁ : ℤ) - r₁)]
      rw [show p = c₁ + r₁ from rfl]; exact_mod_cast h
    omega
  have hq_am : c₂ * r₂ ≤ q ^ 2 / 4 := by
    have : 4 * (c₂ * r₂) ≤ q ^ 2 := by
      have h : 4 * ((c₂ : ℤ) * r₂) ≤ ((c₂ : ℤ) + r₂) ^ 2 := by linarith [sq_nonneg ((c₂ : ℤ) - r₂)]
      rw [show q = c₂ + r₂ from rfl]; exact_mod_cast h
    omega
  have hH_le : H.card ≤ p ^ 2 / 4 + q ^ 2 / 4 := by omega
  have hpq_sum : p + q ≤ t - 2 := by omega
  have hpq_diff : p ≤ q + 2 ∧ q ≤ p + 2 := ⟨by omega, by omega⟩
  refine ⟨by omega, hH_le.trans ?_⟩
  set s := p + q
  have hstep1 : p ^ 2 / 4 + q ^ 2 / 4 ≤ s ^ 2 / 8 + (if s % 4 = 2 then 1 else 0) := by
    have hdiff : q = p ∨ q = p + 1 ∨ q = p + 2 ∨ p = q + 1 ∨ p = q + 2 := by omega
    have div_even : ∀ k : ℕ, (2 * k) ^ 2 / 4 = k ^ 2 := fun k => by
      rw [show (2 * k) ^ 2 = 4 * k ^ 2 by ring1]; omega
    have div_odd : ∀ k : ℕ, (2 * k + 1) ^ 2 / 4 = k ^ 2 + k := fun k => by
      rw [show (2 * k + 1) ^ 2 = 4 * (k ^ 2 + k) + 1 by ring1]; omega
    have d8 : ∀ a b : ℕ, b < 8 → (8 * a + b) / 8 = a := fun a b _ => by omega
    have sq_pair : ∀ m : ℕ, m ^ 2 / 4 + (m + 1) ^ 2 / 4 = (2 * m + 1) ^ 2 / 8 ∧
        m ^ 2 / 4 + (m + 2) ^ 2 / 4 = (2 * m + 2) ^ 2 / 8 +
          (if (2 * m + 2) % 4 = 2 then 1 else 0) := fun m => by
      rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · rw [show k + k = 2 * k by ring1, div_even, div_odd,
          show 2 * k + 2 = 2 * (k + 1) by ring1, div_even,
          show (2 * (2 * k) + 1) ^ 2 = 8 * (2 * k ^ 2 + k) + 1 by ring1, d8 _ _ (by omega),
          show (2 * (2 * k) + 2) ^ 2 = 8 * (2 * k ^ 2 + 2 * k) + 4 by ring1,
          d8 _ _ (by omega), if_pos (by omega)]; constructor <;> ring1
      · rw [div_odd, show 2 * k + 1 + 1 = 2 * (k + 1) by ring1, div_even,
          show 2 * k + 1 + 2 = 2 * (k + 1) + 1 by ring1, div_odd,
          show (2 * (2 * k + 1) + 1) ^ 2 = 8 * (2 * k ^ 2 + 3 * k + 1) + 1 by ring1,
          d8 _ _ (by omega),
          show (2 * (2 * k + 1) + 2) ^ 2 = 8 * (2 * k ^ 2 + 4 * k + 2) + 0 by ring1,
          d8 _ _ (by omega), if_neg (by omega)]; constructor <;> ring1
    rcases hdiff with h | h | h | h | h
    · have hs : s = 2 * p := by omega
      rw [h, hs]; rcases Nat.even_or_odd p with ⟨k, hk⟩ | ⟨k, hk⟩
      · rw [hk, show k + k = 2 * k by ring1, div_even,
          show (2 * (2 * k)) ^ 2 = 8 * (2 * k ^ 2) + 0 by ring1, d8 _ _ (by omega),
          if_neg (by omega)]; omega
      · rw [hk, div_odd, show (2 * (2 * k + 1)) ^ 2 = 8 * (2 * k ^ 2 + 2 * k) + 4 by ring1,
          d8 _ _ (by omega), if_pos (by omega)]; omega
    · have hs : s = 2 * p + 1 := by omega
      rw [h, hs, (sq_pair p).1]; omega
    · have hs : s = 2 * p + 2 := by omega
      rw [h, hs, (sq_pair p).2]
    · have hs : s = 2 * q + 1 := by omega
      rw [h, hs, add_comm, (sq_pair q).1]; omega
    · have hs : s = 2 * q + 2 := by omega
      rw [h, hs, add_comm, (sq_pair q).2]
  refine hstep1.trans ?_
  have hs4 : 4 ≤ s := by omega
  by_cases hEq : s = t - 2
  · rw [hEq]
    have : ((t - 2) % 4 = 2) ↔ (t % 4 = 0) := by omega
    by_cases h4 : t % 4 = 0
    · rw [if_pos (this.mpr h4), if_pos h4]
    · rw [if_neg (fun h => h4 (this.mp h)), if_neg h4]
  · have hlt : s + 1 ≤ t - 2 := by omega
    have hsq : s ^ 2 + 8 ≤ (t - 2) ^ 2 :=
      calc s ^ 2 + 8 ≤ s ^ 2 + 2 * s + 1 := by omega
        _ = (s + 1) ^ 2 := by ring1
        _ ≤ (t - 2) ^ 2 := Nat.pow_le_pow_left hlt 2
    split_ifs <;> omega

private lemma kingEnclosingFormula_spec {n : ℕ} (hn : 1 ≤ n) :
    kingEnclosingFormula n = ⌈Real.sqrt (8 * (n : ℝ) - 4)⌉₊ + 2 ∧
      (∀ t : ℕ, (n = 1 → 4 ≤ t) →
        (2 ≤ n → 6 ≤ t ∧ n ≤ (t - 2) ^ 2 / 8 + (if t % 4 = 0 then 1 else 0)) →
        kingEnclosingFormula n ≤ t) ∧
      (2 ≤ n → 6 ≤ kingEnclosingFormula n ∧
        n ≤ (kingEnclosingFormula n - 2) ^ 2 / 8 +
          (if kingEnclosingFormula n % 4 = 0 then 1 else 0) ∧
        (kingEnclosingFormula n - 3) ^ 2 / 8 +
          (if (kingEnclosingFormula n - 1) % 4 = 0 ∧ 6 ≤ kingEnclosingFormula n - 1
            then 1 else 0) < n) := by
  have ceil_sqrt_le : ∀ (m k : ℕ), ⌈Real.sqrt (m : ℝ)⌉₊ ≤ k ↔ m ≤ k ^ 2 := fun m k => by
    rw [Nat.ceil_le]
    exact ⟨fun h => by
        have := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
        rw [Real.sq_sqrt (Nat.cast_nonneg m)] at this; exact_mod_cast this,
      fun h => le_of_sq_le_sq
        (by rw [Real.sq_sqrt (Nat.cast_nonneg m)]; exact_mod_cast h) (Nat.cast_nonneg k)⟩
  have hsub : (8 * (n : ℝ) - 4) = ((8 * n - 4 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring1
  have h2s : ⌈2 * Real.sqrt (2 * (n : ℝ))⌉₊ = ⌈Real.sqrt ((8 * n : ℕ) : ℝ)⌉₊ := by
    have : 2 * Real.sqrt (2 * (n : ℝ)) = Real.sqrt ((8 * n : ℕ) : ℝ) := by
      rw [eq_comm, Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), mul_pow,
        Real.sq_sqrt (by positivity)]
      push_cast; ring1
    rw [this]
  have g_iff : ∀ t : ℕ, 4 ≤ t →
      (n ≤ (t - 2) ^ 2 / 8 + (if t % 4 = 0 then 1 else 0) ↔ 8 * n - 4 ≤ (t - 2) ^ 2) := by
    intro t ht
    set u := t - 2; have hmod : (t % 4 = 0) ↔ (u % 4 = 2) := by omega
    by_cases h4 : u % 4 = 2
    · rw [if_pos (hmod.mpr h4)]
      obtain ⟨q, hq⟩ : ∃ q, u = 4 * q + 2 := ⟨u / 4, by omega⟩
      have hu2 : u ^ 2 = 8 * (2 * q ^ 2 + 2 * q) + 4 := by rw [hq]; ring1
      rw [hu2]; omega
    · rw [if_neg (fun h => h4 (hmod.mp h))]
      have hrem : u ^ 2 % 8 = 0 ∨ u ^ 2 % 8 = 1 := by
        have : u % 4 = 0 ∨ u % 4 = 1 ∨ u % 4 = 3 := by omega
        obtain ⟨q, hq⟩ : ∃ q, u = 4 * q + u % 4 := ⟨u / 4, by omega⟩
        rcases this with hr | hr | hr
        · rw [hr] at hq; rw [hq, show (4 * q + 0) ^ 2 = 8 * (2 * q ^ 2) by ring1]; omega
        · rw [hr] at hq; rw [hq, show (4 * q + 1) ^ 2 = 8 * (2 * q ^ 2 + q) + 1 by ring1]; omega
        · rw [hr] at hq
          rw [hq, show (4 * q + 3) ^ 2 = 8 * (2 * q ^ 2 + 3 * q + 1) + 1 by ring1]; omega
      omega
  have h1 : kingEnclosingFormula n = ⌈Real.sqrt (8 * (n : ℝ) - 4)⌉₊ + 2 := by
    unfold kingEnclosingFormula; rw [h2s, hsub]; set a := ⌈Real.sqrt ((8 * n : ℕ) : ℝ)⌉₊
    set b := ⌈Real.sqrt ((8 * n - 4 : ℕ) : ℝ)⌉₊; have hab : b ≤ a := (ceil_sqrt_le _ _).mpr
      (by have := (ceil_sqrt_le (8 * n) a).mp le_rfl; omega)
    have ha_pos : 2 ≤ a := by
      by_contra h; have := (ceil_sqrt_le (8 * n) 1).mp (by omega); omega
    have ha_lo : (a - 1) ^ 2 < 8 * n := by
      by_contra h; have := (ceil_sqrt_le (8 * n) (a - 1)).mpr (by omega); omega
    have ha_hi : 8 * n ≤ a ^ 2 := (ceil_sqrt_le (8 * n) a).mp le_rfl
    by_cases hsq : IsSquare (2 * n - 1)
    · rw [if_pos hsq]
      rcases hsq with ⟨r, hr⟩
      have hrodd : Odd r := by
        rcases Nat.even_or_odd r with ⟨q, hq⟩ | ho
        · have : 2 * n - 1 = 4 * q ^ 2 := by rw [hr, hq]; ring1
          omega
        · exact ho
      have h8n4 : 8 * n - 4 = (2 * r) ^ 2 := by
        have : 4 * (2 * n - 1) = (2 * r) ^ 2 := by rw [hr]; ring1
        omega
      have hb_eq : b = 2 * r := le_antisymm
        ((ceil_sqrt_le _ _).mpr (by omega))
        (by
          by_cases hr0 : r = 0
          · omega
          · by_contra hlt
            have := (ceil_sqrt_le (8 * n - 4) (2 * r - 1)).mp (by omega)
            have hle1 : 1 ≤ 2 * r := by omega
            zify [hle1] at this h8n4
            have : ((2 : ℤ) * r - 1) ^ 2 = (2 * r) ^ 2 - 4 * r + 1 := by ring1
            omega)
      have ha_eq : a = 2 * r + 1 := le_antisymm
        ((ceil_sqrt_le _ _).mpr (by
          have hr1 : 1 ≤ r := by rcases hrodd with ⟨t, rfl⟩; omega
          rw [show (2 * r + 1) ^ 2 = (2 * r) ^ 2 + 4 * r + 1 by ring1]; omega))
        (by by_contra hlt; have := (ceil_sqrt_le (8 * n) (2 * r)).mp (by omega); omega)
      omega
    · rw [if_neg hsq]
      suffices b = a by omega
      apply le_antisymm hab
      by_contra hlt
      have hb_hi : 8 * n - 4 ≤ (a - 1) ^ 2 := (ceil_sqrt_le _ (a - 1)).mp (by omega)
      have hmod8 : (a - 1) ^ 2 % 8 = 0 ∨ (a - 1) ^ 2 % 8 = 1 ∨ (a - 1) ^ 2 % 8 = 4 := by
        have : (a - 1) % 4 = 0 ∨ (a - 1) % 4 = 1 ∨ (a - 1) % 4 = 2 ∨ (a - 1) % 4 = 3 := by omega
        obtain ⟨q, hq⟩ : ∃ q, a - 1 = 4 * q + (a - 1) % 4 := ⟨(a - 1) / 4, by omega⟩
        rcases this with hr | hr | hr | hr
        · rw [hr] at hq; rw [hq, show (4 * q + 0) ^ 2 = 8 * (2 * q ^ 2) by ring1]; omega
        · rw [hr] at hq; rw [hq, show (4 * q + 1) ^ 2 = 8 * (2 * q ^ 2 + q) + 1 by ring1]; omega
        · rw [hr] at hq
          rw [hq, show (4 * q + 2) ^ 2 = 8 * (2 * q ^ 2 + 2 * q) + 4 by ring1]; omega
        · rw [hr] at hq
          rw [hq, show (4 * q + 3) ^ 2 = 8 * (2 * q ^ 2 + 3 * q + 1) + 1 by ring1]; omega
      have hEq4 : (a - 1) ^ 2 = 8 * n - 4 := by omega
      rcases Nat.even_or_odd (a - 1) with ⟨r, hr⟩ | ⟨r, hr⟩
      · apply hsq; refine ⟨r, ?_⟩
        have h1' : (2 * r) ^ 2 = 8 * n - 4 := by rw [show 2 * r = a - 1 by omega]; exact hEq4
        rw [show (2 * r) ^ 2 = 4 * (r * r) by ring1] at h1'; omega
      · rw [hr, show (2 * r + 1) ^ 2 = 4 * (r ^ 2 + r) + 1 by ring1] at hEq4; omega
  set T := kingEnclosingFormula n
  have hT_eq : T = ⌈Real.sqrt ((8 * n - 4 : ℕ) : ℝ)⌉₊ + 2 := by rw [← hsub]; exact h1
  refine ⟨h1, ?_, ?_⟩
  · intro t ht1 ht2
    rcases eq_or_lt_of_le hn with rfl | hn2
    · have : ⌈Real.sqrt ((8 * 1 - 4 : ℕ) : ℝ)⌉₊ = 2 := by
        rw [show (8 * 1 - 4 : ℕ) = 4 by norm_num, show ((4 : ℕ) : ℝ) = (2 : ℝ) ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]; norm_num
      have := ht1 rfl; omega
    · rcases ht2 hn2 with ⟨ht6, hng⟩
      rw [g_iff t (by omega)] at hng
      have := (ceil_sqrt_le (8 * n - 4) (t - 2)).mpr hng
      omega
  · intro hn2
    have hT6 : 6 ≤ T := by
      by_contra hlt
      have := (ceil_sqrt_le (8 * n - 4) 3).mp (by omega); omega
    have hhi : n ≤ (T - 2) ^ 2 / 8 + (if T % 4 = 0 then 1 else 0) := by
      rw [g_iff T (by omega)]
      exact (ceil_sqrt_le (8 * n - 4) (T - 2)).mp (by omega)
    have hlo : (T - 3) ^ 2 / 8 + (if (T - 1) % 4 = 0 ∧ 6 ≤ T - 1 then 1 else 0) < n := by
      by_cases hT6' : T = 6
      · rw [hT6']; norm_num; omega
      · have h7 : 6 ≤ T - 1 := by omega
        simp only [h7, and_true]
        by_contra hge
        have hle' : n ≤ ((T - 1) - 2) ^ 2 / 8 + (if (T - 1) % 4 = 0 then 1 else 0) := by
          rw [show T - 1 - 2 = T - 3 by omega]; omega
        rw [g_iff (T - 1) (by omega)] at hle'
        have := (ceil_sqrt_le (8 * n - 4) (T - 1 - 2)).mpr hle'
        omega
    exact ⟨hT6, hhi, hlo⟩

private noncomputable def aztecDiamond (r : ℕ) : Finset (ℤ × ℤ) :=
  ((Icc (-(r : ℤ)) (r : ℤ)) ×ˢ (Icc (-(r : ℤ)) (r : ℤ))).filter
    fun p => p.1.natAbs + p.2.natAbs ≤ r

private lemma mem_aztecDiamond {r : ℕ} {p : ℤ × ℤ} :
    p ∈ aztecDiamond r ↔ p.1.natAbs + p.2.natAbs ≤ r := by
  simp only [aztecDiamond, mem_filter, mem_product, mem_Icc]
  exact ⟨fun h => h.2, fun h => ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, h⟩⟩

private lemma card_aztecDiamond (r : ℕ) :
    (aztecDiamond r).card = 2 * r ^ 2 + 2 * r + 1 := by
  induction r with
  | zero =>
    have hEq : aztecDiamond 0 = {(0, 0)} := by
      ext ⟨x, y⟩; simp only [mem_aztecDiamond, mem_singleton, Prod.mk.injEq]; omega
    simp [hEq]
  | succ r ih =>
    let S := (aztecDiamond (r + 1)).filter fun p => p.1.natAbs + p.2.natAbs = r + 1
    have hpart : aztecDiamond (r + 1) = aztecDiamond r ∪ S := by
      ext p; simp only [S, mem_union, mem_filter, mem_aztecDiamond]; omega
    have hdisj : Disjoint (aztecDiamond r) S := disjoint_left.mpr fun p h1 h2 => by
      simp only [S, mem_filter, mem_aztecDiamond] at h1 h2; omega
    let f : Fin 4 × Fin (r + 1) → ℤ × ℤ := fun ⟨i, j⟩ =>
      if i.1 = 0 then ((j.1 : ℤ), ((r + 1 : ℕ) : ℤ) - j.1)
      else if i.1 = 1 then (((r + 1 : ℕ) : ℤ) - j.1, -(j.1 : ℤ))
      else if i.1 = 2 then (-(j.1 : ℤ), -((r + 1 : ℕ) : ℤ) + j.1)
      else (-((r + 1 : ℕ) : ℤ) + j.1, (j.1 : ℤ))
    have hS : S = univ.image f := by
      ext ⟨x, y⟩
      simp only [S, mem_filter, mem_aztecDiamond, mem_image, mem_univ, true_and, Prod.exists, f]
      constructor
      · rintro ⟨_, h⟩
        by_cases h0 : 0 ≤ x ∧ 0 < y
        · exact ⟨⟨0, by omega⟩, ⟨x.toNat, by omega⟩, Prod.ext (by simp; omega) (by simp; omega)⟩
        · by_cases h1 : 0 < x ∧ y ≤ 0
          · exact ⟨⟨1, by omega⟩, ⟨(-y).toNat, by omega⟩,
              Prod.ext (by simp; omega) (by simp; omega)⟩
          · by_cases h2 : x ≤ 0 ∧ y < 0
            · exact ⟨⟨2, by omega⟩, ⟨(-x).toNat, by omega⟩,
                Prod.ext (by simp; omega) (by simp; omega)⟩
            · exact ⟨⟨3, by omega⟩, ⟨y.toNat, by omega⟩,
                Prod.ext (by simp; omega) (by simp; omega)⟩
      · rintro ⟨⟨i, hi⟩, ⟨j, hj⟩, he⟩
        rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl <;>
          (simp only [↓reduceIte, Nat.reduceEqDiff, Prod.mk.injEq] at he; omega)
    have hinj : Function.Injective f :=
        fun ⟨⟨i₁, hi₁⟩, ⟨j₁, hj₁⟩⟩ ⟨⟨i₂, hi₂⟩, ⟨j₂, hj₂⟩⟩ he => by
      rcases (show i₁ = 0 ∨ i₁ = 1 ∨ i₁ = 2 ∨ i₁ = 3 by omega) with rfl | rfl | rfl | rfl <;>
        rcases (show i₂ = 0 ∨ i₂ = 1 ∨ i₂ = 2 ∨ i₂ = 3 by omega) with rfl | rfl | rfl | rfl <;>
        (simp only [f, ↓reduceIte, Nat.reduceEqDiff, Prod.mk.injEq] at he
         first | exact Prod.ext rfl (Fin.ext (by dsimp only; omega)) | omega)
    have hScard : S.card = 4 * (r + 1) := by
      rw [hS, card_image_of_injective _ hinj, card_univ, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_fin]
    rw [hpart, card_union_of_disjoint hdisj, ih, hScard]; ring1

private def aztecSpiralPt (k j : ℕ) : ℤ × ℤ :=
  if j < k - 1 then (1 + (j : ℤ), ((k - 1 : ℕ) : ℤ) - j)
  else if j < 2 * k - 1 then (-((j - (k - 1) : ℕ) : ℤ), (k : ℤ) - ((j - (k - 1) : ℕ) : ℤ))
  else if j < 3 * k - 1 then
    (-(k : ℤ) + ((j - (2 * k - 1) : ℕ) : ℤ), -((j - (2 * k - 1) : ℕ) : ℤ))
  else if j < 4 * k - 1 then
    (((j - (3 * k - 1) : ℕ) : ℤ), -(k : ℤ) + ((j - (3 * k - 1) : ℕ) : ℤ))
  else ((k : ℤ), 0)

private noncomputable def aztecSpiral (k m : ℕ) : Finset (ℤ × ℤ) :=
  aztecDiamond (k - 1) ∪ (Finset.range m).image (aztecSpiralPt k)

private lemma isPolyplet_detour {C A : Finset (ℤ × ℤ)} {p : ℤ × ℤ}
    (hC : IsPolyplet C) (hp : p ∈ C) (hA : IsPolyplet A)
    (hbridge : ∀ q ∈ C.erase p, Adj8 q p → ∃ a ∈ A, Adj8 q a) :
    IsPolyplet (C.erase p ∪ A) := by
  set D := C.erase p ∪ A; obtain ⟨a₀, ha₀⟩ := hA.1
  have ha₀D : a₀ ∈ D := mem_union_right _ ha₀
  have aConn : ∀ a ∈ A, ∀ b ∈ A,
      Walk8 D a b := fun a ha b hb =>
    rtg_mono (fun _ _ h => ⟨mem_union_right _ h.1, mem_union_right _ h.2.1, h.2.2⟩)
      (hA.2 a ha b hb)
  have lift : ∀ u v : ℤ × ℤ, Relation.ReflTransGen (fun x y => x ∈ C ∧ y ∈ C ∧ Adj8 x y) u v →
      (u = p → Relation.ReflTransGen (fun x y => x ∈ D ∧ y ∈ D ∧ Adj8 x y) a₀
        (if v = p then a₀ else v)) ∧
      (u ≠ p → u ∈ C → Relation.ReflTransGen (fun x y => x ∈ D ∧ y ∈ D ∧ Adj8 x y) u
        (if v = p then a₀ else v)) := by
    intro u v hw
    induction hw with
    | refl =>
      exact ⟨fun h => by simp only [h, ↓reduceIte]; exact .refl,
        fun h _ => by simp only [h, ↓reduceIte]; exact .refl⟩
    | @tail b c _ hbc ih =>
      have step : Relation.ReflTransGen (fun x y => x ∈ D ∧ y ∈ D ∧ Adj8 x y)
          (if b = p then a₀ else b) (if c = p then a₀ else c) := by
        by_cases hbp : b = p
        · have hcp : c ≠ p := fun h => hbc.2.2.1 (hbp.trans h.symm)
          simp only [hbp, hcp, ↓reduceIte]
          obtain ⟨a, ha, hca⟩ := hbridge c (mem_erase.mpr ⟨hcp, hbc.2.1⟩)
            (hbp ▸ adj8_symm hbc.2.2)
          exact (aConn a₀ ha₀ a ha).tail ⟨mem_union_right _ ha,
            mem_union_left _ (mem_erase.mpr ⟨hcp, hbc.2.1⟩), adj8_symm hca⟩
        · by_cases hcp : c = p
          · simp only [hbp, hcp, ↓reduceIte]
            obtain ⟨a, ha, hba⟩ := hbridge b (mem_erase.mpr ⟨hbp, hbc.1⟩) (hcp ▸ hbc.2.2)
            exact (Relation.ReflTransGen.single
              ⟨mem_union_left _ (mem_erase.mpr ⟨hbp, hbc.1⟩),
                mem_union_right _ ha, hba⟩).trans (aConn a ha a₀ ha₀)
          · simp only [hbp, hcp, ↓reduceIte]
            exact .single ⟨mem_union_left _ (mem_erase.mpr ⟨hbp, hbc.1⟩),
              mem_union_left _ (mem_erase.mpr ⟨hcp, hbc.2.1⟩), hbc.2.2⟩
      exact ⟨fun hu => (ih.1 hu).trans step, fun hu huC => (ih.2 hu huC).trans step⟩
  refine ⟨⟨a₀, ha₀D⟩, isEightConnected_of_root ha₀D fun q hq => ?_⟩
  rcases mem_union.mp hq with hqE | hqA
  · rcases mem_erase.mp hqE with ⟨hqp, hqC⟩
    simpa [hqp] using (lift p q (hC.2 p hp q hqC)).1 rfl
  · exact aConn a₀ ha₀ q hqA

private lemma corona4_insert_eq {H : Finset (ℤ × ℤ)} {p : ℤ × ℤ} (hp : p ∈ corona4 H) :
    corona4 (insert p H) = (corona4 H).erase p ∪ (neighbors4 p \ (H ∪ corona4 H)) := by
  ext q
  simp only [mem_corona4, mem_insert, mem_union, mem_erase, mem_sdiff, mem_neighbors4]; constructor
  · rintro ⟨hn, u, rfl | hu, huq⟩
    · by_cases hqC : q ∈ corona4 H
      · exact Or.inl ⟨fun e => hn (Or.inl e), mem_corona4.mp hqC⟩
      · exact Or.inr ⟨huq, fun h => h.elim (fun hH => hn (Or.inr hH)) (hqC ∘ mem_corona4.mpr)⟩
    · exact Or.inl ⟨fun e => hn (Or.inl e), fun hH => hn (Or.inr hH), u, hu, huq⟩
  · rintro (⟨hqp, hqH, u, hu, huq⟩ | ⟨hpq, hn⟩)
    · exact ⟨fun h => h.elim hqp hqH, u, Or.inr hu, huq⟩
    · exact ⟨fun h => h.elim (fun e => hn (Or.inr (mem_corona4.mp (e ▸ hp))))
        (fun hH => hn (Or.inl hH)), p, Or.inl rfl, hpq⟩

private def aztecSpiralAdd (k j : ℕ) : Finset (ℤ × ℤ) :=
  let p := aztecSpiralPt k j
  if j = 0 then {(1, (k : ℤ)), (2, ((k - 1 : ℕ) : ℤ))}
  else if j < k - 1 then {(p.1 + 1, p.2)}
  else if j = k - 1 then {(0, (k : ℤ) + 1), (-1, (k : ℤ))}
  else if j < 2 * k - 1 then {(p.1 - 1, p.2)}
  else if j = 2 * k - 1 then {(-(k : ℤ) - 1, 0), (-(k : ℤ), -1)}
  else if j < 3 * k - 1 then {(p.1, p.2 - 1)}
  else if j = 3 * k - 1 then {(0, -(k : ℤ) - 1), (1, -(k : ℤ))}
  else {(p.1 + 1, p.2)}

private lemma aztecSpiral_add_eq (k j : ℕ) (hk : 2 ≤ k) (hm : j + 1 ≤ 4 * k)
    (pt_norm : ∀ i < 4 * k, (aztecSpiralPt k i).1.natAbs + (aztecSpiralPt k i).2.natAbs = k) :
    neighbors4 (aztecSpiralPt k j) \ (aztecSpiral k j ∪ corona4 (aztecSpiral k j)) =
      aztecSpiralAdd k j := by
  set H := aztecSpiral k j; set p := aztecSpiralPt k j
  let A := neighbors4 p \ (H ∪ corona4 H)
  have memH : ∀ q : ℤ × ℤ, q ∈ H ↔ q.1.natAbs + q.2.natAbs ≤ k - 1 ∨
      ∃ i < j, aztecSpiralPt k i = q := fun q => by
    simp only [H, aztecSpiral, mem_union, mem_aztecDiamond, mem_image, mem_range]
  have hinD : ∀ a b : ℤ, a.natAbs + b.natAbs ≤ k - 1 → (a, b) ∈ H := fun a b h =>
    (memH _).mpr (Or.inl h)
  have hinS : ∀ i < j, aztecSpiralPt k i ∈ H := fun i hi => (memH _).mpr (Or.inr ⟨i, hi, rfl⟩)
  have pt_ne1 : ∀ (a b : ℤ) (i : ℕ), i < 4 * k - 1 →
      (i < k - 1 → (1 + (i : ℤ) - a).natAbs + (((k - 1 : ℕ) : ℤ) - i - b).natAbs ≠ 1) →
      (k - 1 ≤ i → i < 2 * k - 1 →
        (-((i - (k - 1) : ℕ) : ℤ) - a).natAbs +
          ((k : ℤ) - ((i - (k - 1) : ℕ) : ℤ) - b).natAbs ≠ 1) →
      (2 * k - 1 ≤ i → i < 3 * k - 1 →
        (-(k : ℤ) + ((i - (2 * k - 1) : ℕ) : ℤ) - a).natAbs +
          (-((i - (2 * k - 1) : ℕ) : ℤ) - b).natAbs ≠ 1) →
      (3 * k - 1 ≤ i →
        (((i - (3 * k - 1) : ℕ) : ℤ) - a).natAbs + (-(k : ℤ) +
          ((i - (3 * k - 1) : ℕ) : ℤ) - b).natAbs ≠ 1) →
      ((aztecSpiralPt k i).1 - a).natAbs + ((aztecSpiralPt k i).2 - b).natAbs ≠ 1 := by
    intro a b i hi f1 f2 f3 f4; unfold aztecSpiralPt
    split_ifs with g1 g2 g3
    · exact f1 g1
    · exact f2 (by omega) g2
    · exact f3 (by omega) g3
    · exact f4 (by omega)
  have not_HC : ∀ a b : ℤ, k + 1 ≤ a.natAbs + b.natAbs →
      (∀ i < j, ((aztecSpiralPt k i).1 - a).natAbs + ((aztecSpiralPt k i).2 - b).natAbs ≠ 1) →
      (a, b) ∉ H ∪ corona4 H := fun a b hnorm hno hmem => by
    rcases mem_union.mp hmem with hH | hC
    · rcases (memH (a, b)).mp hH with hle | ⟨i, hi, hip⟩
      · omega
      · have := pt_norm i (by omega); rw [hip] at this; omega
    · rcases mem_corona4.mp hC with ⟨_, u, hu, hua⟩
      rcases (memH u).mp hu with hle | ⟨i, hi, hip⟩
      · unfold Adj4 at hua; omega
      · exact hno i hi (hip.symm ▸ hua)
  have in_HC : ∀ a b : ℤ, (a, b) ∈ H ∨ (∃ u ∈ H, Adj4 u (a, b)) → (a, b) ∈ H ∪ corona4 H := by
    rintro a b (hH | ⟨u, hu, ha⟩)
    · exact mem_union_left _ hH
    · exact if hH : (a, b) ∈ H then mem_union_left _ hH
        else mem_union_right _ (mem_corona4.mpr ⟨hH, u, hu, ha⟩)
  set A : Finset (ℤ × ℤ) := neighbors4 p \ (H ∪ corona4 H)
  have filt : ∀ B : Finset (ℤ × ℤ), B ⊆ neighbors4 p →
      (∀ q ∈ B, q ∉ H ∪ corona4 H) →
      (∀ q ∈ neighbors4 p, q ∉ B → q ∈ H ∪ corona4 H) → A = B := fun B hsub hout hin => by
    ext q; simp only [A, mem_sdiff]
    exact ⟨fun ⟨hN, hn⟩ => by by_contra hB; exact hn (hin q hN hB), fun hB => ⟨hsub hB, hout q hB⟩⟩
  have dp : p = aztecSpiralPt k j := rfl
  have dp' : p = aztecSpiralPt k j := rfl
  unfold aztecSpiralAdd; rw [← dp']
  split_ifs with c0 c1 c2 c3 c4 c5 c6
  · have hpv : p = (1, ((k - 1 : ℕ) : ℤ)) := by
      simp only [dp', aztecSpiralPt, c0, show 0 < k - 1 by omega, ↓reduceIte, Nat.cast_zero,
        add_zero, sub_zero]
    refine filt _ (fun q hq => by
        simp only [neighbors4, hpv, mem_insert, mem_singleton] at hq ⊢; rcases hq with rfl | rfl
        · exact Or.inr (Or.inr (Or.inl (Prod.ext rfl (by omega))))
        · exact Or.inl rfl)
      (fun q hq => by
        simp only [mem_insert, mem_singleton] at hq
        rcases hq with rfl | rfl <;> exact not_HC _ _ (by omega) fun i hi => by omega)
      (fun q hq hqB => by
        simp only [neighbors4, hpv, mem_insert, mem_singleton] at hq hqB
        rcases hq with rfl | rfl | rfl | rfl
        · exact absurd (Or.inr rfl) hqB
        · exact in_HC _ _ (Or.inl (hinD _ _ (by omega)))
        · exact absurd (Or.inl (show ((1 : ℤ), ((k - 1 : ℕ) : ℤ) + 1) = (1, (k : ℤ)) from
            Prod.ext rfl (by omega))) hqB
        · exact in_HC _ _ (Or.inl (hinD _ _ (by omega))))
  · have hpv : p = (1 + (j : ℤ), ((k - 1 : ℕ) : ℤ) - j) := by
      simp only [dp', aztecSpiralPt, c1, ↓reduceIte]
    refine filt _ (fun q hq => by rw [mem_singleton.mp hq]; simp [neighbors4])
      (fun q hq => by
        rw [mem_singleton.mp hq, hpv]; exact not_HC _ _ (by omega) fun i hi => by
          exact pt_ne1 _ _ i (by omega) (fun _ => by omega) (fun _ _ => by omega) (fun _ _ =>
            by omega) (fun _ => by omega))
      (fun q hq hqB => by
        rw [mem_singleton] at hqB; simp only [neighbors4, mem_insert, mem_singleton] at hq
        rcases hq with rfl | rfl | rfl | rfl
        · exact absurd rfl hqB
        · exact in_HC _ _ (Or.inl (by rw [hpv]; exact hinD _ _ (by omega)))
        · refine in_HC _ _ (Or.inr ⟨aztecSpiralPt k (j - 1), hinS _ (by omega), adj4_mk ?_⟩)
          rw [hpv]; simp only [aztecSpiralPt, show j - 1 < k - 1 by omega, ↓reduceIte]; omega
        · exact in_HC _ _ (Or.inl (by rw [hpv]; exact hinD _ _ (by omega))))
  · have hpv : p = (0, (k : ℤ)) := by
      rw [dp']; unfold aztecSpiralPt; rw [if_neg (by omega), if_pos (by omega)]; simp [c2]
    refine filt _ (fun q hq => by
        simp only [neighbors4, hpv, mem_insert, mem_singleton] at hq ⊢
        rcases hq with rfl | rfl <;> simp)
      (fun q hq => by
        simp only [mem_insert, mem_singleton] at hq
        rcases hq with rfl | rfl <;> exact not_HC _ _ (by omega) fun i hi => by
          exact pt_ne1 _ _ i (by omega) (fun _ => by omega) (fun _ _ => by omega) (fun _ _ =>
            by omega) (fun _ => by omega))
      (fun q hq hqB => by
        simp only [neighbors4, hpv, mem_insert, mem_singleton] at hq hqB
        rcases hq with rfl | rfl | rfl | rfl
        · refine in_HC _ _ (Or.inr ⟨aztecSpiralPt k 0, hinS 0 (by omega), adj4_mk ?_⟩)
          simp only [aztecSpiralPt, show 0 < k - 1 by omega, ↓reduceIte]; omega
        · exact absurd (Or.inr (by simp)) hqB
        · exact absurd (Or.inl rfl) hqB
        · exact in_HC _ _ (Or.inl (hinD _ _ (by omega))))
  · have hpv : p = (-((j - (k - 1) : ℕ) : ℤ), (k : ℤ) - ((j - (k - 1) : ℕ) : ℤ)) := by
      simp only [dp', aztecSpiralPt, show ¬ j < k - 1 by omega, c3, ↓reduceIte]
    refine filt _ (fun q hq => by rw [mem_singleton.mp hq]; simp [neighbors4])
      (fun q hq => by
        rw [mem_singleton.mp hq, hpv]; exact not_HC _ _ (by omega) fun i hi => by
          exact pt_ne1 _ _ i (by omega) (fun _ => by omega) (fun _ _ => by omega) (fun _ _ =>
            by omega) (fun _ => by omega))
      (fun q hq hqB => by
        rw [mem_singleton] at hqB; simp only [neighbors4, mem_insert, mem_singleton] at hq
        rcases hq with rfl | rfl | rfl | rfl
        · exact in_HC _ _ (Or.inl (by rw [hpv]; exact hinD _ _ (by omega)))
        · exact absurd rfl hqB
        · refine in_HC _ _ (Or.inr ⟨aztecSpiralPt k (j - 1), hinS _ (by omega), adj4_mk ?_⟩)
          rw [hpv]; simp only [aztecSpiralPt, show ¬ j - 1 < k - 1 by omega,
            show j - 1 < 2 * k - 1 by omega, ↓reduceIte]; omega
        · exact in_HC _ _ (Or.inl (by rw [hpv]; exact hinD _ _ (by omega))))
  · have hpv : p = (-(k : ℤ), 0) := by
      rw [dp']; unfold aztecSpiralPt
      rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]; simp [c4]
    refine filt _ (fun q hq => by
        simp only [neighbors4, hpv, mem_insert, mem_singleton] at hq ⊢
        rcases hq with rfl | rfl <;> simp)
      (fun q hq => by
        simp only [mem_insert, mem_singleton] at hq
        rcases hq with rfl | rfl <;> exact not_HC _ _ (by omega) fun i hi => by
          exact pt_ne1 _ _ i (by omega) (fun _ => by omega) (fun _ _ => by omega) (fun _ _ =>
            by omega) (fun _ => by omega))
      (fun q hq hqB => by
        simp only [neighbors4, hpv, mem_insert, mem_singleton] at hq hqB
        rcases hq with rfl | rfl | rfl | rfl
        · exact in_HC _ _ (Or.inl (hinD _ _ (by omega)))
        · exact absurd (Or.inl rfl) hqB
        · refine in_HC _ _ (Or.inr ⟨aztecSpiralPt k (2 * k - 2), hinS _ (by omega), adj4_mk ?_⟩)
          simp only [aztecSpiralPt, show ¬ 2 * k - 2 < k - 1 by omega,
            show 2 * k - 2 < 2 * k - 1 by omega, ↓reduceIte]; omega
        · exact absurd (Or.inr (by simp)) hqB)
  · have hpv : p =
        (-(k : ℤ) + ((j - (2 * k - 1) : ℕ) : ℤ), -((j - (2 * k - 1) : ℕ) : ℤ)) := by
      simp only [dp', aztecSpiralPt, show ¬ j < k - 1 by omega, show ¬ j < 2 * k - 1 by omega,
        c5, ↓reduceIte]
    refine filt _ (fun q hq => by rw [mem_singleton.mp hq]; simp [neighbors4])
      (fun q hq => by
        rw [mem_singleton.mp hq, hpv]; exact not_HC _ _ (by omega) fun i hi => by
          exact pt_ne1 _ _ i (by omega) (fun _ => by omega) (fun _ _ => by omega) (fun _ _ =>
            by omega) (fun _ => by omega))
      (fun q hq hqB => by
        rw [mem_singleton] at hqB; simp only [neighbors4, mem_insert, mem_singleton] at hq
        rcases hq with rfl | rfl | rfl | rfl
        · exact in_HC _ _ (Or.inl (by rw [hpv]; exact hinD _ _ (by omega)))
        · refine in_HC _ _ (Or.inr ⟨aztecSpiralPt k (j - 1), hinS _ (by omega), adj4_mk ?_⟩)
          rw [hpv]; simp only [aztecSpiralPt, show ¬ j - 1 < k - 1 by omega,
            show ¬ j - 1 < 2 * k - 1 by omega, show j - 1 < 3 * k - 1 by omega, ↓reduceIte]
          omega
        · exact in_HC _ _ (Or.inl (by rw [hpv]; exact hinD _ _ (by omega)))
        · exact absurd rfl hqB)
  · have hpv : p = (0, -(k : ℤ)) := by
      rw [dp']; unfold aztecSpiralPt
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      simp [c6]
    refine filt _ (fun q hq => by
        simp only [neighbors4, hpv, mem_insert, mem_singleton] at hq ⊢
        rcases hq with rfl | rfl <;> simp)
      (fun q hq => by
        simp only [mem_insert, mem_singleton] at hq
        rcases hq with rfl | rfl <;> exact not_HC _ _ (by omega) fun i hi => by
          exact pt_ne1 _ _ i (by omega) (fun _ => by omega) (fun _ _ => by omega) (fun _ _ =>
            by omega) (fun _ => by omega))
      (fun q hq hqB => by
        simp only [neighbors4, hpv, mem_insert, mem_singleton] at hq hqB
        rcases hq with rfl | rfl | rfl | rfl
        · exact absurd (Or.inr (by simp)) hqB
        · refine in_HC _ _ (Or.inr ⟨aztecSpiralPt k (3 * k - 2), hinS _ (by omega), adj4_mk ?_⟩)
          simp only [aztecSpiralPt, show ¬ 3 * k - 2 < k - 1 by omega,
            show ¬ 3 * k - 2 < 2 * k - 1 by omega, show 3 * k - 2 < 3 * k - 1 by omega,
            ↓reduceIte]; omega
        · exact in_HC _ _ (Or.inl (hinD _ _ (by omega)))
        · exact absurd (Or.inl rfl) hqB)
  · by_cases c7 : j < 4 * k - 1
    · have hpv : p =
          (((j - (3 * k - 1) : ℕ) : ℤ), -(k : ℤ) + ((j - (3 * k - 1) : ℕ) : ℤ)) := by
        simp only [dp', aztecSpiralPt, show ¬ j < k - 1 by omega,
          show ¬ j < 2 * k - 1 by omega, show ¬ j < 3 * k - 1 by omega, c7, ↓reduceIte]
      refine filt _ (fun q hq => by rw [mem_singleton.mp hq]; simp [neighbors4])
        (fun q hq => by
          rw [mem_singleton.mp hq, hpv]; exact not_HC _ _ (by omega) fun i hi => by
            exact pt_ne1 _ _ i (by omega) (fun _ => by omega) (fun _ _ => by omega) (fun _ _ =>
              by omega) (fun _ => by omega))
        (fun q hq hqB => by
          rw [mem_singleton] at hqB; simp only [neighbors4, mem_insert, mem_singleton] at hq
          rcases hq with rfl | rfl | rfl | rfl
          · exact absurd rfl hqB
          · exact in_HC _ _ (Or.inl (by rw [hpv]; exact hinD _ _ (by omega)))
          · exact in_HC _ _ (Or.inl (by rw [hpv]; exact hinD _ _ (by omega)))
          · refine in_HC _ _ (Or.inr ⟨aztecSpiralPt k (j - 1), hinS _ (by omega), adj4_mk ?_⟩)
            rw [hpv]; simp only [aztecSpiralPt, show ¬ j - 1 < k - 1 by omega,
              show ¬ j - 1 < 2 * k - 1 by omega, show ¬ j - 1 < 3 * k - 1 by omega,
              show j - 1 < 4 * k - 1 by omega, ↓reduceIte]; omega)
    · have hpv : p = ((k : ℤ), 0) := by
        simp only [dp', aztecSpiralPt, show ¬ j < k - 1 by omega,
          show ¬ j < 2 * k - 1 by omega, show ¬ j < 3 * k - 1 by omega, c7, ↓reduceIte]
      refine filt _ (fun q hq => by rw [mem_singleton.mp hq]; simp [neighbors4])
        (fun q hq => by
          rw [mem_singleton.mp hq, hpv]; exact not_HC _ _ (by omega) fun i hi => by
            exact pt_ne1 _ _ i (by omega) (fun _ => by omega) (fun _ _ => by omega) (fun _ _ =>
              by omega) (fun _ => by omega))
        (fun q hq hqB => by
          rw [mem_singleton] at hqB; simp only [neighbors4, mem_insert, mem_singleton] at hq
          rcases hq with rfl | rfl | rfl | rfl
          · exact absurd rfl hqB
          · exact in_HC _ _ (Or.inl (by rw [hpv]; exact hinD _ _ (by omega)))
          · refine in_HC _ _ (Or.inr ⟨aztecSpiralPt k (k - 2), hinS _ (by omega), adj4_mk ?_⟩)
            rw [hpv]; simp only [aztecSpiralPt, show k - 2 < k - 1 by omega, ↓reduceIte]; omega
          · refine in_HC _ _ (Or.inr
              ⟨aztecSpiralPt k (4 * k - 2), hinS _ (by omega), adj4_mk ?_⟩)
            rw [hpv]; simp only [aztecSpiralPt, show ¬ 4 * k - 2 < k - 1 by omega,
              show ¬ 4 * k - 2 < 2 * k - 1 by omega, show ¬ 4 * k - 2 < 3 * k - 1 by omega,
              show 4 * k - 2 < 4 * k - 1 by omega, ↓reduceIte]; omega)

private lemma aztecSpiral_add_bridge_lo (k j : ℕ) (hk : 2 ≤ k) (hlo : j < 2 * k - 1) (x y : ℤ)
    (hqnorm : k ≤ x.natAbs + y.natAbs)
    (hnotS : ∀ i < j, (aztecSpiralPt k i).1 ≠ x ∨ (aztecSpiralPt k i).2 ≠ y)
    (hqne : x ≠ (aztecSpiralPt k j).1 ∨ y ≠ (aztecSpiralPt k j).2)
    (hqd : (x - (aztecSpiralPt k j).1).natAbs ≤ 1 ∧ (y - (aztecSpiralPt k j).2).natAbs ≤ 1) :
    ∃ a ∈ aztecSpiralAdd k j, (x - a.1).natAbs ≤ 1 ∧ (y - a.2).natAbs ≤ 1 := by
  have d1 (u v : ℤ) (h : (x - u).natAbs ≤ 1 ∧ (y - v).natAbs ≤ 1) :
      (x - (u, v).1).natAbs ≤ 1 ∧ (y - (u, v).2).natAbs ≤ 1 := h
  unfold aztecSpiralAdd; dsimp only; by_cases c0 : j = 0
  · have hp : aztecSpiralPt k j = (1, (k : ℤ) - 1) := by
      unfold aztecSpiralPt; rw [if_pos (by omega)]; ext <;> dsimp only <;> omega
    rw [if_pos c0]; rw [hp] at hqd hqne; dsimp only at hqd hqne
    exact if hx : x ≤ 1 then ⟨(1, k), mem_insert_self _ _, d1 _ _ (by omega)⟩
      else ⟨(2, ((k - 1 : ℕ) : ℤ)), mem_insert_of_mem (mem_singleton_self _), d1 _ _ (by omega)⟩
  · rw [if_neg c0]; by_cases c1 : j < k - 1
    · have hs := hnotS (j - 1) (by omega); unfold aztecSpiralPt at hs; rw [if_pos (by omega)] at hs
      have hp : aztecSpiralPt k j = (1 + (j : ℤ), ((k - 1 : ℕ) : ℤ) - j) := if_pos c1
      rw [if_pos c1]; rw [hp] at hqd hqne ⊢; dsimp only at hs hqd hqne ⊢
      exact ⟨_, mem_singleton_self _, d1 _ _ (by omega)⟩
    · rw [if_neg c1]; by_cases c2 : j = k - 1
      · have hs := hnotS 0 (by omega); unfold aztecSpiralPt at hs; rw [if_pos (by omega)] at hs
        have hp : aztecSpiralPt k j = (0, (k : ℤ)) := by
          unfold aztecSpiralPt; rw [if_neg c1, if_pos hlo]; ext <;> dsimp only <;> omega
        rw [if_pos c2]; rw [hp] at hqd hqne; dsimp only at hs hqd hqne
        exact if hx : 0 ≤ x then ⟨(0, (k : ℤ) + 1), mem_insert_self _ _, d1 _ _ (by omega)⟩
          else ⟨(-1, (k : ℤ)), mem_insert_of_mem (mem_singleton_self _), d1 _ _ (by omega)⟩
      · have hs := hnotS (j - 1) (by omega)
        unfold aztecSpiralPt at hs; rw [if_neg (by omega), if_pos (by omega)] at hs
        have hp : aztecSpiralPt k j =
            (-((j - (k - 1) : ℕ) : ℤ), (k : ℤ) - ((j - (k - 1) : ℕ) : ℤ)) := by
          unfold aztecSpiralPt; rw [if_neg c1, if_pos hlo]
        rw [if_neg c2, if_pos hlo]; rw [hp] at hqd hqne ⊢; dsimp only at hs hqd hqne ⊢
        exact ⟨_, mem_singleton_self _, d1 _ _ (by omega)⟩

private lemma aztecSpiral_add_bridge_hi (k j : ℕ) (hk : 2 ≤ k) (hhi : 2 * k - 1 ≤ j)
    (hm : j + 1 ≤ 4 * k) (x y : ℤ) (hqnorm : k ≤ x.natAbs + y.natAbs)
    (hnotS : ∀ i < j, (aztecSpiralPt k i).1 ≠ x ∨ (aztecSpiralPt k i).2 ≠ y)
    (hqne : x ≠ (aztecSpiralPt k j).1 ∨ y ≠ (aztecSpiralPt k j).2)
    (hqd : (x - (aztecSpiralPt k j).1).natAbs ≤ 1 ∧ (y - (aztecSpiralPt k j).2).natAbs ≤ 1) :
    ∃ a ∈ aztecSpiralAdd k j, (x - a.1).natAbs ≤ 1 ∧ (y - a.2).natAbs ≤ 1 := by
  have d1 (u v : ℤ) (h : (x - u).natAbs ≤ 1 ∧ (y - v).natAbs ≤ 1) :
      (x - (u, v).1).natAbs ≤ 1 ∧ (y - (u, v).2).natAbs ≤ 1 := h
  have pt3 (i : ℕ) (hi : 2 * k - 1 ≤ i) : aztecSpiralPt k i =
      if i < 3 * k - 1 then (-(k : ℤ) + ((i - (2 * k - 1) : ℕ) : ℤ), -((i - (2 * k - 1) : ℕ) : ℤ))
      else if i < 4 * k - 1 then
        (((i - (3 * k - 1) : ℕ) : ℤ), -(k : ℤ) + ((i - (3 * k - 1) : ℕ) : ℤ))
      else ((k : ℤ), 0) := by unfold aztecSpiralPt; rw [if_neg (by omega), if_neg (by omega)]
  unfold aztecSpiralAdd; dsimp only; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega)]; split_ifs with c4 c5 c6
  · have hs := hnotS (2 * k - 2) (by omega)
    unfold aztecSpiralPt at hs; rw [if_neg (by omega), if_pos (by omega)] at hs
    have hp : aztecSpiralPt k j = (-(k : ℤ), 0) := by
      rw [pt3 j hhi, if_pos (by omega)]; ext <;> dsimp only <;> omega
    rw [hp] at hqd hqne; dsimp only at hs hqd hqne
    exact if hy : 0 ≤ y then ⟨(-(k : ℤ) - 1, 0), mem_insert_self _ _, d1 _ _ (by omega)⟩
      else ⟨(-(k : ℤ), -1), mem_insert_of_mem (mem_singleton_self _), d1 _ _ (by omega)⟩
  · have hs := hnotS (j - 1) (by omega); rw [pt3 _ (by omega), if_pos (by omega)] at hs
    rw [pt3 j hhi, if_pos c5] at hqd hqne ⊢; dsimp only at hs hqd hqne ⊢
    exact ⟨_, mem_singleton_self _, d1 _ _ (by omega)⟩
  · have hs := hnotS (3 * k - 2) (by omega); rw [pt3 _ (by omega), if_pos (by omega)] at hs
    have hp : aztecSpiralPt k j = (0, -(k : ℤ)) := by
      rw [pt3 j hhi, if_neg c5, if_pos (by omega)]; ext <;> dsimp only <;> omega
    rw [hp] at hqd hqne; dsimp only at hs hqd hqne
    exact if hx : x ≤ 0 then ⟨(0, -(k : ℤ) - 1), mem_insert_self _ _, d1 _ _ (by omega)⟩
      else ⟨(1, -(k : ℤ)), mem_insert_of_mem (mem_singleton_self _), d1 _ _ (by omega)⟩
  · by_cases c7 : j < 4 * k - 1
    · have hs := hnotS (j - 1) (by omega)
      rw [pt3 _ (by omega), if_neg (by omega), if_pos (by omega)] at hs
      rw [pt3 j hhi, if_neg c5, if_pos c7] at hqd hqne ⊢; dsimp only at hs hqd hqne ⊢
      exact ⟨_, mem_singleton_self _, d1 _ _ (by omega)⟩
    · have s1 := hnotS (k - 2) (by omega); unfold aztecSpiralPt at s1; rw [if_pos (by omega)] at s1
      have hs2 := hnotS (4 * k - 2) (by omega)
      rw [pt3 _ (by omega), if_neg (by omega), if_pos (by omega)] at hs2
      rw [pt3 j hhi, if_neg c5, if_neg c7] at hqd hqne ⊢; dsimp only at s1 hs2 hqd hqne ⊢
      exact ⟨((k : ℤ) + 1, 0), mem_singleton_self _, d1 _ _ (by omega)⟩

private lemma aztecSpiral_add_bridge (k j : ℕ) (hk : 2 ≤ k) (hm : j + 1 ≤ 4 * k)
    (hA : neighbors4 (aztecSpiralPt k j) \ (aztecSpiral k j ∪ corona4 (aztecSpiral k j)) =
      aztecSpiralAdd k j) : ∀ q ∈ (corona4 (aztecSpiral k j)).erase (aztecSpiralPt k j),
      Adj8 q (aztecSpiralPt k j) → ∃ a ∈ aztecSpiralAdd k j, Adj8 q a := by
  rintro ⟨x, y⟩ hq hqp; rcases mem_erase.mp hq with ⟨hqp', hqC⟩
  have hqn : k ≤ x.natAbs + y.natAbs := by
    by_contra h; exact (mem_corona4.mp hqC).1 (mem_union_left _ (mem_aztecDiamond.mpr (by omega)))
  have hnS (i : ℕ) (hi : i < j) : (aztecSpiralPt k i).1 ≠ x ∨ (aztecSpiralPt k i).2 ≠ y :=
    not_and_or.mp fun ⟨e1, e2⟩ => (mem_corona4.mp hqC).1 ((Prod.ext e1 e2 : _ = (x, y)) ▸
      mem_union_right _ (mem_image.mpr ⟨i, mem_range.mpr hi, rfl⟩))
  have hne := not_and_or.mp fun ⟨e1, e2⟩ => hqp' (Prod.ext e1 e2)
  have hqd : (x - (aztecSpiralPt k j).1).natAbs ≤ 1 ∧ (y - (aztecSpiralPt k j).2).natAbs ≤ 1 := by
    unfold Adj8 at hqp; exact ⟨by omega, by omega⟩
  rcases (if h : j < 2 * k - 1 then aztecSpiral_add_bridge_lo k j hk h x y hqn hnS hne hqd
    else aztecSpiral_add_bridge_hi k j hk (by omega) hm x y hqn hnS hne hqd) with ⟨a, ha, g1, g2⟩
  exact ⟨a, ha, adj8_mk (fun e => (mem_sdiff.mp (hA ▸ ha)).2 (mem_union_right _ (e ▸ hqC))) g1 g2⟩

private lemma aztecSpiral_step_spec (k m : ℕ) (hk : 2 ≤ k) (hm : m ≤ 4 * k) :
    IsPolyomino (aztecSpiral k m) ∧ (aztecSpiral k m).card = 2 * k ^ 2 - 2 * k + 1 + m ∧
      IsPolyplet (corona4 (aztecSpiral k m)) ∧
      (corona4 (aztecSpiral k m)).card = 4 * k +
        (if m = 0 then 0 else if m < k then 1 else if m < 2 * k then 2
         else if m < 3 * k then 3 else 4) := by
  have pt_norm : ∀ j < 4 * k,
      (aztecSpiralPt k j).1.natAbs + (aztecSpiralPt k j).2.natAbs = k := by
    intro j hj; unfold aztecSpiralPt; split_ifs <;> dsimp only <;> omega
  have pt_inj : ∀ i < 4 * k, ∀ j < 4 * k,
      aztecSpiralPt k i = aztecSpiralPt k j → i = j := by
    intro i hi j hj he; unfold aztecSpiralPt at he
    split_ifs at he <;> simp only [Prod.mk.injEq] at he <;> omega
  induction m with
  | zero =>
    have hEq : aztecSpiral k 0 = aztecDiamond (k - 1) := by simp [aztecSpiral]
    rw [hEq]; have hpoly : IsPolyomino (aztecDiamond (k - 1)) := by
      have h0 : ((0 : ℤ),
        0) ∈ aztecDiamond (k - 1) := mem_aztecDiamond.mpr (by simp only [Int.natAbs_zero, add_zero,
        zero_le])
      refine ⟨⟨(0, 0), h0⟩, isFourConnected_of_root h0 ?_⟩
      rintro ⟨x, y⟩ hxy; rw [mem_aztecDiamond] at hxy
      exact (walk4_horiz_any fun z _ _ => mem_aztecDiamond.mpr (by omega)).trans
        (walk4_vert_any fun z _ _ => mem_aztecDiamond.mpr (by omega))
    have hcard : (aztecDiamond (k - 1)).card = 2 * k ^ 2 - 2 * k + 1 := by
      rw [card_aztecDiamond (k - 1)]
      rcases Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega) with ⟨r, rfl⟩
      rw [show r.succ - 1 = r from rfl, Nat.succ_eq_add_one]
      have : 2 * (r + 1) ^ 2 = 2 * r ^ 2 + 4 * r + 2 := by ring1
      omega
    have hcor : ∀ x y : ℤ, (x, y) ∈ corona4 (aztecDiamond (k - 1)) ↔
        x.natAbs + y.natAbs = k := fun x y => by
      simp only [mem_corona4, mem_aztecDiamond]
      refine ⟨fun ⟨hn, ⟨a, b⟩, ha, hadj⟩ => by unfold Adj4 at hadj; dsimp only at *; omega,
        fun hk' => ⟨by omega, ?_⟩⟩
      by_cases hx : 0 < x
      · exact ⟨(x - 1, y), by omega, adj4_mk (by simp)⟩
      · by_cases hx' : x < 0
        · exact ⟨(x + 1, y), by omega, adj4_mk (by simp)⟩
        · by_cases hy : 0 < y
          · exact ⟨(x, y - 1), by omega, adj4_mk (by simp)⟩
          · exact ⟨(x, y + 1), by omega, adj4_mk (by simp)⟩
    have hc_card : (corona4 (aztecDiamond (k - 1))).card = 4 * k := by
      have hdj0 : Disjoint (aztecDiamond (k - 1)) (corona4 (aztecDiamond (k - 1))) :=
        disjoint_right.mpr fun _ h => (mem_corona4.mp h).1
      have hun : aztecDiamond k = aztecDiamond (k - 1) ∪ corona4 (aztecDiamond (k - 1)) := by
        ext ⟨x, y⟩; simp only [mem_union, mem_aztecDiamond, hcor]; omega
      have hc := congrArg Finset.card hun
      rw [card_union_of_disjoint hdj0, card_aztecDiamond k, hcard] at hc
      have : 2 * k ≤ 2 * k ^ 2 := by rw [sq]; exact Nat.mul_le_mul_left 2 (Nat.le_mul_self k)
      omega
    have hplet : IsPolyplet (corona4 (aztecDiamond (k - 1))) := by
      have hroot : ((0 : ℤ), (k : ℤ)) ∈ corona4 (aztecDiamond (k - 1)) := (hcor 0 k).mpr (by omega)
      have climb : ∀ d : ℕ, ∀ a b : ℤ, a.natAbs + b.natAbs = k → ((k : ℤ) - b).toNat ≤ d →
          Relation.ReflTransGen (fun u v => u ∈ corona4 (aztecDiamond (k - 1)) ∧
            v ∈ corona4 (aztecDiamond (k - 1)) ∧ Adj8 u v) (0, k) (a, b) := by
        intro d; induction d with
        | zero =>
          intro a b hab hd
          obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = (k : ℤ) := by omega
          exact .refl
        | succ d ih =>
          intro a b hab hd
          by_cases hbk : b = (k : ℤ)
          · obtain rfl : a = 0 := by omega
            exact hbk ▸ .refl
          · have hblo : -(k : ℤ) ≤ b := by omega
            set a' : ℤ := if b < 0 then (if 0 ≤ a then a + 1 else a - 1)
              else (if 0 < a then a - 1 else a + 1)
            have ha' : a'.natAbs + (b + 1).natAbs = k := by
              dsimp only [a']; split_ifs <;> omega
            exact (ih a' (b + 1) ha' (by omega)).tail
              ⟨(hcor _ _).mpr ha', (hcor _ _).mpr hab, adj8_mk
                (fun e => by have := Prod.mk.inj e; omega)
                (by dsimp only; simp only [a']; split_ifs <;> omega) (by simp)⟩
      refine ⟨⟨(0, k), hroot⟩, isEightConnected_of_root hroot ?_⟩
      rintro ⟨a, b⟩ h; exact climb ((k : ℤ) - b).toNat a b ((hcor a b).mp h) le_rfl
    exact ⟨hpoly, by simp [hcard], hplet, by simp [hc_card]⟩
  | succ j ih =>
    rcases ih (by omega) with ⟨hpoly, hcard, hplet, hcc⟩
    set H := aztecSpiral k j; set p := aztecSpiralPt k j
    have memH : ∀ q : ℤ × ℤ, q ∈ H ↔ q.1.natAbs + q.2.natAbs ≤ k - 1 ∨
        ∃ i < j, aztecSpiralPt k i = q := fun q => by
      simp only [H, aztecSpiral, mem_union, mem_aztecDiamond, mem_image, mem_range]
    have hsucc : aztecSpiral k (j + 1) = insert p H := by
      simp only [aztecSpiral, range_add_one, image_insert, union_insert, H, p]
    have hp_notH : p ∉ H := fun h => by
      rcases (memH p).mp h with hle | ⟨i, hi, hip⟩
      · have := pt_norm j (by omega); change p.1.natAbs + p.2.natAbs = k at this; omega
      · exact absurd (pt_inj i (by omega) j (by omega) hip) (by omega)
    have hinD : ∀ a b : ℤ, a.natAbs + b.natAbs ≤ k - 1 → (a, b) ∈ H := fun a b h =>
      (memH _).mpr (Or.inl h)
    have hinS : ∀ i < j, aztecSpiralPt k i ∈ H := fun i hi => (memH _).mpr (Or.inr ⟨i, hi, rfl⟩)
    have hp_cor : p ∈ corona4 H := by
      refine mem_corona4.mpr ⟨hp_notH, ?_⟩
      change ∃ u ∈ H, Adj4 u (aztecSpiralPt k j)
      unfold aztecSpiralPt; split_ifs with h1 h2 h3 h4
      · exact ⟨(j, ((k - 1 : ℕ) : ℤ) - j), hinD _ _ (by omega), adj4_mk (by simp)⟩
      · by_cases he : j = k - 1
        · exact ⟨(0, ((k - 1 : ℕ) : ℤ)), hinD _ _ (by omega), adj4_mk (by omega)⟩
        · exact ⟨(-((j - (k - 1) : ℕ) : ℤ), (k : ℤ) - ((j - (k - 1) : ℕ) : ℤ) - 1),
            hinD _ _ (by omega), adj4_mk (by simp)⟩
      · by_cases he : j = 2 * k - 1
        · exact ⟨(-((k - 1 : ℕ) : ℤ), 0), hinD _ _ (by omega), adj4_mk (by omega)⟩
        · exact ⟨(-(k : ℤ) + ((j - (2 * k - 1) : ℕ) : ℤ) + 1, -((j - (2 * k - 1) : ℕ) : ℤ)),
            hinD _ _ (by omega), adj4_mk (by simp)⟩
      · by_cases he : j = 3 * k - 1
        · exact ⟨(0, -((k - 1 : ℕ) : ℤ)), hinD _ _ (by omega), adj4_mk (by omega)⟩
        · exact ⟨(((j - (3 * k - 1) : ℕ) : ℤ), -(k : ℤ) + ((j - (3 * k - 1) : ℕ) : ℤ) + 1),
            hinD _ _ (by omega), adj4_mk (by simp)⟩
      · exact ⟨(((k - 1 : ℕ) : ℤ), 0), hinD _ _ (by omega), adj4_mk (by omega)⟩
    have hpoly' : IsPolyomino (insert p H) := by
      rcases mem_corona4.mp hp_cor with ⟨_, u, hu, hup⟩
      refine ⟨⟨p, mem_insert_self p H⟩, ?_⟩
      have hEq : insert p H = H ∪ {p} := by
        ext q; simp only [mem_insert, mem_union, mem_singleton, or_comm]
      rw [hEq]
      exact isFourConnected_union hpoly.2 (fun a ha b hb => by
        rw [mem_singleton.mp ha, mem_singleton.mp hb])
        ⟨u, hu, p, mem_singleton_self p, hup⟩
    let A := neighbors4 p \ (H ∪ corona4 H)
    have hA_eq : A = aztecSpiralAdd k j := aztecSpiral_add_eq k j hk hm pt_norm
    have cpair : ∀ a b c d : ℤ, ¬(a = c ∧ b = d) → ({(a, b), (c, d)} : Finset _).card = 2 :=
      fun a b c d h => card_pair fun e => h ⟨(Prod.mk.inj e).1, (Prod.mk.inj e).2⟩
    have hA_card : A.card =
        if j = 0 ∨ j = k - 1 ∨ j = 2 * k - 1 ∨ j = 3 * k - 1 then 2 else 1 := by
      rw [hA_eq]; dsimp only [aztecSpiralAdd]; clear_value H p
      by_cases c0 : j = 0
      · rw [if_pos c0, if_pos (Or.inl c0)]; exact cpair _ _ _ _ (by omega)
      · rw [if_neg c0]; by_cases c1 : j < k - 1
        · rw [if_pos c1, if_neg (by omega)]; exact card_singleton _
        · rw [if_neg c1]; by_cases c2 : j = k - 1
          · rw [if_pos c2, if_pos (Or.inr (Or.inl c2))]; exact cpair _ _ _ _ (by omega)
          · rw [if_neg c2]; by_cases c3 : j < 2 * k - 1
            · rw [if_pos c3, if_neg (by omega)]; exact card_singleton _
            · rw [if_neg c3]; by_cases c4 : j = 2 * k - 1
              · rw [if_pos c4, if_pos (Or.inr (Or.inr (Or.inl c4)))]
                exact cpair _ _ _ _ (by omega)
              · rw [if_neg c4]; by_cases c5 : j < 3 * k - 1
                · rw [if_pos c5, if_neg (by omega)]; exact card_singleton _
                · rw [if_neg c5]; by_cases c6 : j = 3 * k - 1
                  · rw [if_pos c6, if_pos (Or.inr (Or.inr (Or.inr c6)))]
                    exact cpair _ _ _ _ (by omega)
                  · rw [if_neg c6, if_neg (by omega)]; exact card_singleton _
    have pair_plet : ∀ u v : ℤ × ℤ, Adj8 u v → IsPolyplet {u, v} := fun u v huv =>
      ⟨⟨u, mem_insert_self u {v}⟩, isEightConnected_of_root (mem_insert_self u {v}) fun q hq => by
        simp only [mem_insert, mem_singleton] at hq; rcases hq with rfl | rfl
        · exact .refl
        · exact .single ⟨by simp, by simp, huv⟩⟩
    have sing_plet : ∀ u : ℤ × ℤ, IsPolyplet {u} := fun u =>
      ⟨⟨u, by simp⟩, fun a ha b hb => by
        rw [mem_singleton.mp ha, mem_singleton.mp hb]⟩
    have hA_plet : IsPolyplet A := by
      rw [hA_eq]; dsimp only [aztecSpiralAdd]; split_ifs
      · exact pair_plet _ _ (adj8_mk (fun e => by have := Prod.mk.inj e; omega)
          (by simp) (by omega))
      · exact sing_plet _
      · exact pair_plet _ _ (adj8_mk (fun e => by have := Prod.mk.inj e; omega)
          (by dsimp; omega) (by dsimp; omega))
      · exact sing_plet _
      · exact pair_plet _ _ (adj8_mk (fun e => by have := Prod.mk.inj e; omega)
          (by dsimp; omega) (by dsimp; omega))
      · exact sing_plet _
      · exact pair_plet _ _ (adj8_mk (fun e => by have := Prod.mk.inj e; omega)
          (by dsimp; omega) (by dsimp; omega))
      · exact sing_plet _
    have hbridge : ∀ q ∈ (corona4 H).erase p, Adj8 q p → ∃ a ∈ A, Adj8 q a :=
      fun q hq hqp => hA_eq.symm ▸ aztecSpiral_add_bridge k j hk hm hA_eq q hq hqp
    rw [hsucc, card_insert_of_notMem hp_notH, hcard, corona4_insert_eq hp_cor]
    have hdisj : Disjoint ((corona4 H).erase p) A := disjoint_left.mpr fun q h1 h2 =>
      (mem_sdiff.mp h2).2 (mem_union_right _ (mem_erase.mp h1).2)
    have hposC : 1 ≤ (corona4 H).card := card_pos.mpr ⟨p, hp_cor⟩
    refine ⟨hpoly', by omega, isPolyplet_detour hplet hp_cor hA_plet hbridge, ?_⟩
    rw [card_union_of_disjoint hdisj, card_erase_of_mem hp_cor, hcc, hA_card]
    let step : ℕ → ℕ := fun x =>
      if x = 0 then 0 else if x < k then 1 else if x < 2 * k then 2 else if x < 3 * k then 3 else 4
    set w := if j = 0 ∨ j = k - 1 ∨ j = 2 * k - 1 ∨ j = 3 * k - 1 then 2 else 1
    have hwuv : w + step j = 1 + step (j + 1) := by
      have sv : ∀ x, (x = 0 → step x = 0) ∧ (0 < x → x < k → step x = 1) ∧
          (k ≤ x → x < 2 * k → step x = 2) ∧ (2 * k ≤ x → x < 3 * k → step x = 3) ∧
          (3 * k ≤ x → step x = 4) := fun x => by
        dsimp only [step]; refine ⟨fun h => by rw [if_pos h],
          fun a b => by rw [if_neg (by omega), if_pos b],
          fun a b => by rw [if_neg (by omega), if_neg (by omega), if_pos b],
          fun a b => by rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos b],
          fun a => by
            rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]⟩
      rcases sv j with ⟨a0, a1, a2, a3, a4⟩; rcases sv (j + 1) with ⟨_, b1, b2, b3, b4⟩
      by_cases c : j = 0 ∨ j = k - 1 ∨ j = 2 * k - 1 ∨ j = 3 * k - 1
      · rw [show w = 2 from if_pos c]; rcases c with c | c | c | c
        · rw [a0 c, b1 (by omega) (by omega)]
        · rw [a1 (by omega) (by omega), b2 (by omega) (by omega)]
        · rw [a2 (by omega) (by omega), b3 (by omega) (by omega)]
        · rw [a3 (by omega) (by omega), b4 (by omega)]
      · rw [show w = 1 from if_neg c]
        rcases (show (0 < j ∧ j < k - 1) ∨ (k ≤ j ∧ j < 2 * k - 1) ∨
            (2 * k ≤ j ∧ j < 3 * k - 1) ∨ 3 * k ≤ j by omega) with h | h | h | h
        · rw [a1 h.1 (by omega), b1 (by omega) (by omega)]
        · rw [a2 h.1 (by omega), b2 (by omega) (by omega)]
        · rw [a3 h.1 (by omega), b3 (by omega) (by omega)]
        · rw [a4 h, b4 (by omega)]
    change 4 * k + step j - 1 + w = 4 * k + step (j + 1); omega

private lemma corona4_mem_king (H : Finset (ℤ × ℤ)) (hH : IsPolyomino H)
    (hC : IsPolyplet (corona4 H)) : (corona4 H).card ∈ kingEnclosingSizes H.card :=
  ⟨corona4 H, H, hC, ⟨sdiff_disjoint, hH, fun u hu v huv =>
    if hv : v ∈ H then Or.inl hv else Or.inr (mem_corona4.mpr ⟨hv, u, hu, huv⟩)⟩, rfl, rfl⟩

private lemma kingEnclosingSizes_rect (w l : ℕ) (hw : 1 ≤ w) (hl : 1 ≤ l) :
    2 * (w + l) ∈ kingEnclosingSizes (w * l) := by
  let H := Ico (0 : ℤ) w ×ˢ Ico (0 : ℤ) l
  have h0 : ((0 : ℤ), 0) ∈ H := by simp [H]; omega
  have hH : IsPolyomino H := ⟨⟨(0, 0), h0⟩, isFourConnected_of_root h0 fun p hp => by
    rcases p with ⟨x, y⟩; simp only [H, mem_product, mem_Ico] at hp
    exact (walk4_horiz_any fun z _ _ => by simp [H]; omega).trans
      (walk4_vert_any fun z _ _ => by simp [H]; omega)⟩
  have hCeq : corona4 H =
      (Ico (0 : ℤ) w ×ˢ {(-1 : ℤ), (l : ℤ)}) ∪
        ({(-1 : ℤ), (w : ℤ)} ×ˢ Ico (0 : ℤ) l) := by
    ext ⟨x, y⟩
    simp only [H, mem_corona4, mem_product, mem_Ico, mem_union, mem_insert, mem_singleton]
    refine ⟨fun ⟨hn, ⟨a, b⟩, ha, hadj⟩ => by
      rw [adj4_cases] at hadj; simp only [Prod.mk.injEq] at hadj; omega, ?_⟩
    rintro (⟨hx, rfl | rfl⟩ | ⟨rfl | rfl, hy⟩)
    · exact ⟨by omega, (x, 0), by omega, adj4_mk (by simp)⟩
    · exact ⟨by omega, (x, (l : ℤ) - 1), by omega, adj4_mk (by simp)⟩
    · exact ⟨by omega, (0, y), by omega, adj4_mk (by simp)⟩
    · exact ⟨by omega, ((w : ℤ) - 1, y), by omega, adj4_mk (by simp)⟩
  have hCc : (corona4 H).card = 2 * (w + l) := by
    rw [hCeq, card_union_of_disjoint (disjoint_left.mpr fun ⟨x, y⟩ h1 h2 => by
      simp only [mem_product, mem_Ico, mem_insert, mem_singleton] at h1 h2; omega)]
    simp only [card_product, Int.card_Ico, sub_zero, Int.toNat_natCast,
      card_pair (show (-1 : ℤ) ≠ l by omega),
      card_pair (show (-1 : ℤ) ≠ w by omega)]; ring1
  have hHc : H.card = w * l := by simp [H, Int.card_Ico]
  have inC : ∀ x y : ℤ, (((0 ≤ x ∧ x < w) ∧ (y = -1 ∨ y = l)) ∨
      ((x = -1 ∨ x = w) ∧ (0 ≤ y ∧ y < l))) → (x, y) ∈ corona4 H := fun x y h => by
    rw [hCeq]; simp only [mem_union, mem_product, mem_Ico, mem_insert, mem_singleton]; exact h
  have hr : ((0 : ℤ), (-1 : ℤ)) ∈ corona4 H := inC 0 (-1) (by omega)
  have sh : ∀ y₀ x₁ x₂ : ℤ, (∀ z, min x₁ x₂ ≤ z → z ≤ max x₁ x₂ → (z, y₀) ∈ corona4 H) →
      Relation.ReflTransGen (fun u v => u ∈ corona4 H ∧ v ∈ corona4 H ∧ Adj8 u v)
        (x₁, y₀) (x₂, y₀) := fun y₀ x₁ x₂ hm =>
    rtg_mono (fun _ _ h => ⟨h.1, h.2.1, adj4_imp_adj8 h.2.2⟩) (walk4_horiz_any hm)
  have sv : ∀ x₀ y₁ y₂ : ℤ, (∀ z, min y₁ y₂ ≤ z → z ≤ max y₁ y₂ → (x₀, z) ∈ corona4 H) →
      Relation.ReflTransGen (fun u v => u ∈ corona4 H ∧ v ∈ corona4 H ∧ Adj8 u v)
        (x₀, y₁) (x₀, y₂) := fun x₀ y₁ y₂ hm =>
    rtg_mono (fun _ _ h => ⟨h.1, h.2.1, adj4_imp_adj8 h.2.2⟩) (walk4_vert_any hm)
  have wL : Relation.ReflTransGen (fun u v => u ∈ corona4 H ∧ v ∈ corona4 H ∧ Adj8 u v)
      (0, -1) (-1, 0) := .single ⟨hr, inC _ _ (by omega),
        adj8_mk (fun e => by have := Prod.mk.inj e; omega) (by simp) (by simp)⟩
  have wT : Relation.ReflTransGen (fun u v => u ∈ corona4 H ∧ v ∈ corona4 H ∧ Adj8 u v)
      (0, -1) (0, l) :=
        (wL.trans (sv (-1) 0 ((l : ℤ) - 1) fun z _ _ =>
        inC _ _ (by omega))).trans (.single ⟨inC _ _ (by omega),
          inC _ _ (by omega),
          adj8_mk (fun e => by have := Prod.mk.inj e; omega) (by simp) (by simp)⟩)
  have wR : Relation.ReflTransGen (fun u v => u ∈ corona4 H ∧ v ∈ corona4 H ∧ Adj8 u v)
      (0, -1) (w, 0) :=
        (sh (-1) 0 ((w : ℤ) - 1) fun z _ _ =>
        inC _ _ (by omega)).trans (.single ⟨inC _ _ (by omega), inC _ _ (by omega),
          adj8_mk (fun e => by have := Prod.mk.inj e; omega) (by simp) (by simp)⟩)
  have hCp : IsPolyplet (corona4 H) :=
    ⟨⟨(0, -1), hr⟩, isEightConnected_of_root hr fun p hp => by
      rcases p with ⟨x, y⟩; rw [hCeq] at hp
      simp only [mem_union, mem_product, mem_Ico, mem_insert, mem_singleton] at hp
      rcases hp with ⟨_, rfl | rfl⟩ | ⟨rfl | rfl, _⟩
      · exact sh (-1) 0 x fun z _ _ => inC _ _ (by omega)
      · exact wT.trans (sh l 0 x fun z _ _ => inC _ _ (by omega))
      · exact wL.trans (sv (-1) 0 y fun z _ _ => inC _ _ (by omega))
      · exact wR.trans (sv w 0 y fun z _ _ => inC _ _ (by omega))⟩
  rw [← hCc, ← hHc]; exact corona4_mem_king H hH hCp

private lemma kingEnclosingSizes_three : 7 ∈ kingEnclosingSizes 3 := by
  let H : Finset (ℤ × ℤ) := {(0, 0), (1, 0), (0, 1)}
  have rH : ((0 : ℤ), 0) ∈ H := mem_insert_self _ _
  have hH : IsPolyomino H := ⟨⟨(0, 0), rH⟩, isFourConnected_of_root rH fun q hq => by
    simp only [H, mem_insert, mem_singleton] at hq
    rcases hq with rfl | rfl | rfl
    · exact .refl
    · exact .single ⟨rH, by simp [H], adj4_mk (by simp)⟩
    · exact .single ⟨rH, by simp [H], adj4_mk (by simp)⟩⟩
  let C : Finset (ℤ × ℤ) := {(-1, 1), (0, 2), (1, 1), (2, 0), (1, -1), (0, -1), (-1, 0)}
  have hCe : corona4 H = C := by
    ext ⟨x, y⟩
    simp only [mem_corona4, H, C, mem_insert, mem_singleton, Prod.mk.injEq, Adj4,
      exists_eq_or_imp, exists_eq_left, not_or]
    constructor
    · rintro ⟨⟨_, _, _⟩, h | h | h⟩ <;> omega
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> omega
  have a8 : ∀ p q : ℤ × ℤ, p ∈ C → q ∈ C → Adj8 p q → Walk8 C p q :=
    fun _ _ hp hq h => .single ⟨hp, hq, h⟩
  have w1 : Walk8 C (-1, 1) (0, 2) := a8 _ _ (by simp [C]) (by simp [C]) (by simp [Adj8])
  have w2 : Walk8 C (-1, 1) (1, 1) :=
    w1.trans (a8 _ _ (by simp [C]) (by simp [C]) (by simp [Adj8]))
  have w3 : Walk8 C (-1, 1) (2, 0) :=
    w2.trans (a8 _ _ (by simp [C]) (by simp [C]) (by simp [Adj8]))
  have w4 : Walk8 C (-1, 1) (1, -1) :=
    w3.trans (a8 _ _ (by simp [C]) (by simp [C]) (by simp [Adj8]))
  have w5 : Walk8 C (-1, 1) (0, -1) :=
    w4.trans (a8 _ _ (by simp [C]) (by simp [C]) (by simp [Adj8]))
  have w6 : Walk8 C (-1, 1) (-1, 0) := a8 _ _ (by simp [C]) (by simp [C]) (by simp [Adj8])
  have rC : ((-1 : ℤ), 1) ∈ C := mem_insert_self _ _
  have hCp : IsPolyplet C := ⟨⟨(-1, 1), rC⟩, isEightConnected_of_root rC fun q hq => by
    simp only [C, mem_insert, mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact .refl
    · exact w1
    · exact w2
    · exact w3
    · exact w4
    · exact w5
    · exact w6⟩
  have hHc : H.card = 3 := by simp [H]
  have hCc : C.card = 7 := by simp [C]
  rw [← hCc, ← hCe, ← hHc]; exact corona4_mem_king H hH (hCe ▸ hCp)

private lemma kingEnclosingFormula_mem {n : ℕ} (hn : 1 ≤ n) :
    kingEnclosingFormula n ∈ kingEnclosingSizes n := by
  have mk_mem : ∀ H : Finset (ℤ × ℤ), IsPolyomino H → IsPolyplet (corona4 H) →
      (corona4 H).card ∈ kingEnclosingSizes H.card := fun H hH hC =>
    ⟨corona4 H, H, hC, ⟨sdiff_disjoint, hH, fun u hu v huv =>
      if hv : v ∈ H then Or.inl hv else Or.inr (mem_corona4.mpr ⟨hv, u, hu, huv⟩)⟩, rfl, rfl⟩
  have fval : ∀ m t : ℕ, 1 ≤ m → t ^ 2 < 8 * m - 4 → 8 * m - 4 ≤ (t + 1) ^ 2 →
      kingEnclosingFormula m = t + 3 := fun m t hm hlo hhi => by
    rw [(kingEnclosingFormula_spec hm).1]
    have h1 : (t : ℝ) < Real.sqrt (((8 * m - 4 : ℕ) : ℝ)) := by
      rw [Real.lt_sqrt (by positivity)]; exact_mod_cast hlo
    have h2 : Real.sqrt (((8 * m - 4 : ℕ) : ℝ)) ≤ ((t + 1 : ℕ) : ℝ) := by
      rw [Real.sqrt_le_iff]; exact ⟨by positivity, by exact_mod_cast hhi⟩
    have hcast : 8 * (m : ℝ) - 4 = ((8 * m - 4 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring1
    rw [hcast, le_antisymm (Nat.ceil_le.mpr h2) (Nat.add_one_le_iff.mpr (Nat.lt_ceil.mpr h1))]
  by_cases hn5 : 6 ≤ n
  · set k := (Nat.sqrt (8 * n - 5) + 2) / 4
    have hsq1 := Nat.sqrt_le (8 * n - 5)
    have hsq2 := Nat.lt_succ_sqrt (8 * n - 5)
    have hk2 : 2 ≤ k := by have := Nat.le_sqrt.mpr (show 6 * 6 ≤ 8 * n - 5 by omega); omega
    have h2k : 2 * k ≤ 2 * k ^ 2 := by rw [sq]; exact Nat.mul_le_mul_left 2 (Nat.le_mul_self k)
    have hbase_le : 2 * k ^ 2 - 2 * k + 1 ≤ n := by
      have hle : (4 * k - 2) * (4 * k - 2) ≤ 8 * n - 5 :=
        (Nat.mul_le_mul (show 4 * k - 2 ≤ Nat.sqrt (8 * n - 5) by omega) (by omega)).trans hsq1
      have : ((4 * k - 2 : ℕ) : ℤ) * ((4 * k - 2 : ℕ) : ℤ) = 16 * (k : ℤ) ^ 2 - 16 * k + 4 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring1
      have : ((2 * k ^ 2 - 2 * k + 1 : ℕ) : ℤ) = 2 * (k : ℤ) ^ 2 - 2 * k + 1 := by
        push_cast [Nat.cast_sub h2k]; rfl
      have : ((4 * k - 2 : ℕ) : ℤ) * ((4 * k - 2 : ℕ) : ℤ) ≤ ((8 * n - 5 : ℕ) : ℤ) :=
        by exact_mod_cast hle
      omega
    set m := n - (2 * k ^ 2 - 2 * k + 1)
    have hm_le : m ≤ 4 * k := by
      have hlt : 8 * n - 5 < (4 * k + 2) * (4 * k + 2) :=
        hsq2.trans_le (Nat.mul_le_mul (by omega) (by omega))
      set kk := k * k
      have h2 : n + 2 * k = 2 * kk + 1 + m := by
        have hn' : n = 2 * k ^ 2 - 2 * k + 1 + m := by omega
        rw [sq] at hn' h2k
        change n = 2 * kk - 2 * k + 1 + m at hn'; change 2 * k ≤ 2 * kk at h2k
        clear_value m k kk; omega
      have h3 : (4 * k + 2) * (4 * k + 2) = 16 * kk + 16 * k + 4 := by dsimp [kk]; ring1
      have h5 : 5 ≤ 8 * n := by omega
      clear_value m k kk; omega
    rcases aztecSpiral_step_spec k m hk2 hm_le with ⟨hH, hcH, hC, hcC⟩
    have hn_eq : n = 2 * k ^ 2 - 2 * k + 1 + m := by omega
    have hfeq : kingEnclosingFormula n = (corona4 (aztecSpiral k m)).card := by
      rw [hcC]
      have h8 : ((8 * n - 4 : ℕ) : ℤ) = 16 * (k : ℤ) ^ 2 - 16 * k + 4 + 8 * m := by
        rw [Nat.cast_sub (by omega), hn_eq]; push_cast [Nat.cast_sub h2k]; ring1
      have s3 : (4 * (k : ℤ) - 3) ^ 2 = 16 * (k : ℤ) ^ 2 - 24 * k + 9 := by ring1
      have s2 : (4 * (k : ℤ) - 2) ^ 2 = 16 * (k : ℤ) ^ 2 - 16 * k + 4 := by ring1
      have s1 : (4 * (k : ℤ) - 1) ^ 2 = 16 * (k : ℤ) ^ 2 - 8 * k + 1 := by ring1
      have s0 : (4 * (k : ℤ)) ^ 2 = 16 * (k : ℤ) ^ 2 := by ring1
      have sp1 : (4 * (k : ℤ) + 1) ^ 2 = 16 * (k : ℤ) ^ 2 + 8 * k + 1 := by ring1
      have sp2 : (4 * (k : ℤ) + 2) ^ 2 = 16 * (k : ℤ) ^ 2 + 16 * k + 4 := by ring1
      have hk2z : (2 : ℤ) ≤ k := by exact_mod_cast hk2
      have hmz : (m : ℤ) ≤ 4 * k := by exact_mod_cast hm_le
      have fv : ∀ t : ℕ, ((t : ℤ)) ^ 2 < ((8 * n - 4 : ℕ) : ℤ) →
          ((8 * n - 4 : ℕ) : ℤ) ≤ ((t : ℤ) + 1) ^ 2 → kingEnclosingFormula n = t + 3 :=
        fun t a b => fval n t hn (by exact_mod_cast a) (by exact_mod_cast b)
      have c3 : ((4 * k - 3 : ℕ) : ℤ) = 4 * k - 3 := by omega
      have c2' : ((4 * k - 2 : ℕ) : ℤ) = 4 * k - 2 := by omega
      have c1' : ((4 * k - 1 : ℕ) : ℤ) = 4 * k - 1 := by omega
      clear_value m k
      split_ifs with c0 c1 c2 c3
      · have : (m : ℤ) = 0 := by exact_mod_cast c0
        rw [fv (4 * k - 3) (by rw [c3]; linarith) (by rw [c3]; linarith)]; omega
      · have : (1 : ℤ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
        have : (m : ℤ) < k := by exact_mod_cast c1
        rw [fv (4 * k - 2) (by rw [c2']; linarith) (by rw [c2']; linarith)]; omega
      · have : (k : ℤ) ≤ m := by exact_mod_cast (show k ≤ m by omega)
        have : (m : ℤ) < 2 * k := by exact_mod_cast c2
        rw [fv (4 * k - 1) (by rw [c1']; linarith) (by rw [c1']; linarith)]; omega
      · have : 2 * (k : ℤ) ≤ m := by exact_mod_cast (show 2 * k ≤ m by omega)
        have : (m : ℤ) < 3 * k := by exact_mod_cast c3
        rw [fv (4 * k) (by push_cast; linarith) (by push_cast; linarith)]
      · have : 3 * (k : ℤ) ≤ m := by exact_mod_cast (show 3 * k ≤ m by omega)
        rw [fv (4 * k + 1) (by push_cast; linarith) (by push_cast; linarith)]
    rw [hfeq, show n = (aztecSpiral k m).card by omega]; exact mk_mem _ hH hC
  · have hrect := kingEnclosingSizes_rect
    rcases (show n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 by omega) with rfl | rfl | rfl | rfl | rfl
    · rw [fval 1 1 (by omega) (by omega) (by omega)]; simpa using hrect 1 1 (by omega) (by omega)
    · rw [fval 2 3 (by omega) (by omega) (by omega)]; simpa using hrect 2 1 (by omega) (by omega)
    · rw [fval 3 4 (by omega) (by omega) (by omega)]; exact kingEnclosingSizes_three
    · rw [fval 4 5 (by omega) (by omega) (by omega)]; simpa using hrect 2 2 (by omega) (by omega)
    · rw [fval 5 5 (by omega) (by omega) (by omega)]
      rcases aztecSpiral_step_spec 2 0 (by omega) (by omega) with ⟨hH, hcH, hC, hcC⟩
      have hm := mk_mem _ hH hC; simp only [hcH, hcC, ↓reduceIte] at hm; exact hm

/-- **Main Theorem 4c (Exact `8`-Connected Polyplet Enclosing a `4`-Connected Hole — `√2` Constant
Collapse, cf. Sieben 2008 and OEIS A261491)**: for every `n ≥ 1`, the least cardinality of an
`8`-connected polyplet admitting a `4`-connected hole of size `n` is `kingEnclosingFormula n`
(`⌈2 * √(2n)⌉₊ + 1` when `2n - 1` is a square and `⌈2 * √(2n)⌉₊ + 2` otherwise), which coincides
uniformly with `⌈√(8n - 4)⌉₊ + 2` (data `4, 6, 7, 8, 8, 9, 10, 10, 11, 11, 12, 12, 12, 13, ...`,
asymptotic to `2 * √2 * √n` in contrast to `4 * √n` for `4`-connected polyominoes). -/
theorem min_king_enclosing_size (n : ℕ) (hn : 1 ≤ n) :
    IsLeast (kingEnclosingSizes n) (kingEnclosingFormula n) ∧
      kingEnclosingFormula n = ⌈Real.sqrt (8 * (n : ℝ) - 4)⌉₊ + 2 := by
  rcases kingEnclosingFormula_spec hn with ⟨heq, hmin, _⟩
  refine ⟨⟨kingEnclosingFormula_mem hn, ?_⟩, heq⟩
  rintro _ ⟨P, H, _, hH, rfl, rfl⟩
  have hcor : (corona4 H).card ≤ P.card := card_le_card (corona4_subset_of_hole hH)
  refine (hmin (corona4 H).card (fun h1 => ?_)
    (fun h2 => polyomino_site_perimeter_bound hH.2.1 h2)).trans hcor
  obtain ⟨p, rfl⟩ := card_eq_one.mp h1
  have hsub : neighbors4 p ⊆ corona4 {p} := fun q hq => mem_corona4.mpr
    ⟨fun h => adj4_irrefl p (by
      have := mem_neighbors4.mp hq; rwa [mem_singleton.mp h] at this),
     p, mem_singleton_self p, mem_neighbors4.mp hq⟩
  exact (card_neighbors4 p).symm.le.trans (card_le_card hsub)

private lemma disjoint_image_of_inj {α β : Type*} [DecidableEq β] {f : α → β}
    (hf : Function.Injective f) {s t : Finset α} (h : Disjoint s t) :
    Disjoint (s.image f) (t.image f) :=
  disjoint_left.mpr fun _ ha hb => by
    rcases mem_image.mp ha with ⟨a, ha', rfl⟩
    rcases mem_image.mp hb with ⟨b, hb', he⟩
    exact disjoint_left.mp h ha' (hf he ▸ hb')

/-! ### Section 5: Higher-dimensional `ℤ^d` polycube cavities and the `d ≥ 3` phase transition -/

private lemma adjGrid_symm {d : ℕ} {p q : Cell d} (h : AdjGrid p q) : AdjGrid q p := by
  unfold AdjGrid at h ⊢; rw [← h]; refine sum_congr rfl fun i _ => ?_
  rw [← Int.natAbs_neg (q i - p i)]
  congr 1; ring1

private lemma adjGrid_iff {d : ℕ} {p q : Cell d} :
    AdjGrid p q ↔ ∃ i : Fin d, (p i - q i).natAbs = 1 ∧ ∀ j : Fin d, j ≠ i → p j = q j := by
  unfold AdjGrid; constructor
  · intro h
    have hex : ∃ i ∈ univ, 0 < (p i - q i).natAbs := by
      by_contra hall; push Not at hall
      have : ∑ i : Fin d, (p i - q i).natAbs = 0 :=
        sum_eq_zero fun i hi => Nat.eq_zero_of_le_zero (hall i hi)
      omega
    rcases hex with ⟨i, _, hi⟩
    have hrest : ∑ j ∈ univ.erase i, (p j - q j).natAbs = 0 := by
      have := add_sum_erase univ (fun j => (p j - q j).natAbs) (mem_univ i)
      omega
    refine ⟨i, by
      have := add_sum_erase univ (fun j => (p j - q j).natAbs) (mem_univ i)
      omega, fun j hji => ?_⟩
    have hz := (sum_eq_zero_iff.mp hrest) j (mem_erase.mpr ⟨hji, mem_univ j⟩)
    omega
  · rintro ⟨i, hi, hrest⟩
    rw [← add_sum_erase univ _ (mem_univ i), hi, sum_eq_zero fun j hj => by
        rw [hrest j (mem_erase.mp hj).1]; simp]; rfl

private lemma isGridConnected_of_root {d : ℕ} {S : Finset (Cell d)} {r : Cell d} (_hr : r ∈ S)
    (h : ∀ p ∈ S, WalkG S r p) :
    IsGridConnected S := fun p hp q hq =>
  (rtg_symm (fun _ _ huv => ⟨huv.2.1, huv.1, adjGrid_symm huv.2.2⟩)
    (h p hp)).trans (h q hq)

private lemma walkGrid_axis {d : ℕ} {S : Finset (Cell d)} (p : Cell d) (i : Fin d) (a b : ℤ)
    (hmem : ∀ z : ℤ, min a b ≤ z → z ≤ max a b → Function.update p i z ∈ S) :
    WalkG S
      (Function.update p i a) (Function.update p i b) := by
  have up : ∀ x y : ℤ, x ≤ y →
      (∀ z : ℤ, x ≤ z → z ≤ y → Function.update p i z ∈ S) →
      WalkG S
        (Function.update p i x) (Function.update p i y) := by
    intro x y hxy hm
    obtain ⟨k, hk⟩ : ∃ k : ℕ, y = x + k := ⟨(y - x).toNat, by omega⟩
    subst hk
    induction k with
    | zero => simp only [CharP.cast_eq_zero, add_zero]; exact .refl
    | succ k ih =>
      refine (ih (by omega) fun z g1 g2 => hm z g1 (by omega)).tail
        ⟨hm (x + k) (by omega) (by omega), hm (x + ↑(k + 1)) (by omega) (by omega),
         adjGrid_iff.mpr ⟨i, by push_cast; simp, fun j hji => by simp [hji]⟩⟩
  rcases le_total a b with h | h
  · exact up a b h fun z g1 g2 => hmem z (by omega) (by omega)
  · exact rtg_symm (fun _ _ e => ⟨e.2.1, e.1, adjGrid_symm e.2.2⟩)
      (up b a h fun z g1 g2 => hmem z (by omega) (by omega))

/-- Exact equivalence `polycubeCavitySizes 2 n = enclosingSizes n`: the `d = 2` case of the `ℤ^d`
polycube problem is literally OEIS A283056. -/
theorem polycubeCavitySizes_two_eq (n : ℕ) :
    polycubeCavitySizes 2 n = enclosingSizes n := by
  let e : Cell 2 → ℤ × ℤ := fun p => (p 0, p 1)
  let f : ℤ × ℤ → Cell 2 := fun q i => if i = 0 then q.1 else q.2
  have hef : ∀ q, e (f q) = q := fun ⟨a, b⟩ => rfl
  have hfe : ∀ p, f (e p) = p := fun p => by
    ext i; fin_cases i <;> rfl
  have he_inj : Function.Injective e := Function.LeftInverse.injective hfe
  have hf_inj : Function.Injective f := Function.LeftInverse.injective hef
  have hadj : ∀ p q : Cell 2, Adj4 (e p) (e q) ↔ AdjGrid p q := fun p q => by
    simp [Adj4, AdjGrid, Fin.sum_univ_two, e]
  ext m
  constructor
  · rintro ⟨P, H, hP, hH, rfl, rfl⟩
    refine ⟨P.image e, H.image e, ⟨hP.1.image e, fun a ha b hb => ?_⟩,
      ⟨disjoint_image_of_inj he_inj hH.1,
       ⟨hH.2.1.1.image e, fun a ha b hb => ?_⟩, fun u hu v huv => ?_⟩,
      card_image_of_injective _ he_inj, card_image_of_injective _ he_inj⟩
    · rcases mem_image.mp ha with ⟨a', ha', rfl⟩; rcases mem_image.mp hb with ⟨b', hb', rfl⟩
      have h := hP.2 a' ha' b' hb'; clear ha hb ha' hb'
      induction h with
      | refl => exact .refl
      | tail _ hs ih => exact ih.tail ⟨mem_image_of_mem e hs.1, mem_image_of_mem e hs.2.1,
          (hadj _ _).mpr hs.2.2⟩
    · rcases mem_image.mp ha with ⟨a', ha', rfl⟩; rcases mem_image.mp hb with ⟨b', hb', rfl⟩
      have h := hH.2.1.2 a' ha' b' hb'; clear ha hb ha' hb'
      induction h with
      | refl => exact .refl
      | tail _ hs ih => exact ih.tail ⟨mem_image_of_mem e hs.1, mem_image_of_mem e hs.2.1,
          (hadj _ _).mpr hs.2.2⟩
    · rcases mem_image.mp hu with ⟨u', hu', rfl⟩
      rcases hH.2.2 u' hu' (f v) ((hadj u' (f v)).mp (by rwa [hef])) with h1 | h2
      · left; rw [← hef v]; exact mem_image_of_mem e h1
      · right; rw [← hef v]; exact mem_image_of_mem e h2
  · rintro ⟨P, H, hP, hH, rfl, rfl⟩
    refine ⟨P.image f, H.image f, ⟨hP.1.image f, fun a ha b hb => ?_⟩,
      ⟨disjoint_image_of_inj hf_inj hH.1,
       ⟨hH.2.1.1.image f, fun a ha b hb => ?_⟩, fun u hu v huv => ?_⟩,
      card_image_of_injective _ hf_inj, card_image_of_injective _ hf_inj⟩
    · rcases mem_image.mp ha with ⟨a', ha', rfl⟩; rcases mem_image.mp hb with ⟨b', hb', rfl⟩
      have h := hP.2 a' ha' b' hb'; clear ha hb ha' hb'; induction h with
      | refl => exact .refl
      | tail _ hs ih => exact ih.tail ⟨mem_image_of_mem f hs.1,
          mem_image_of_mem f hs.2.1, (hadj _ _).mp (by simpa [hef] using hs.2.2)⟩
    · rcases mem_image.mp ha with ⟨a', ha', rfl⟩; rcases mem_image.mp hb with ⟨b', hb', rfl⟩
      have h := hH.2.1.2 a' ha' b' hb'; clear ha hb ha' hb'; induction h with
      | refl => exact .refl
      | tail _ hs ih => exact ih.tail ⟨mem_image_of_mem f hs.1,
          mem_image_of_mem f hs.2.1, (hadj _ _).mp (by simpa [hef] using hs.2.2)⟩
    · rcases mem_image.mp hu with ⟨u', hu', rfl⟩
      rcases hH.2.2 u' hu' (e v) (by simpa [hef] using (hadj (f u') v).mpr huv) with h1 | h2
      · left; rw [← hfe v]; exact mem_image_of_mem f h1
      · right; rw [← hfe v]; exact mem_image_of_mem f h2

/-- **Main Theorem 5a (Exact `ℤ^d` Orthotope-Cavity Theorem via Signed-Axis Spanning-Tree
Filtration)**: for every dimension `d ≥ 2` and every axis-aligned box `orthotope L = ∏ᵢ [0, Lᵢ)`
(`Lᵢ ≥ 1`), the least cardinality of a `d`-dimensional polycube admitting `orthotope L` as a
cavity is `orthotopeSurface L + (2 * d - 1)`. -/
theorem min_polycube_orthotope_cavity {d : ℕ} (hd : 2 ≤ d) (L : Fin d → ℕ)
    (hL : ∀ i : Fin d, 1 ≤ L i) :
    IsLeast
      {m : ℕ | ∃ P : Finset (Cell d), IsPolycube P ∧ IsCavity P (orthotope L) ∧ P.card = m}
      (orthotopeSurface L + (2 * d - 1)) := by
  classical
  let H := orthotope L
  have memH : ∀ p : Cell d, p ∈ H ↔ ∀ i : Fin d, 0 ≤ p i ∧ p i < (L i : ℤ) := fun p => by
    simp [H, orthotope, Fintype.mem_piFinset]
  let slab : Fin d × Bool → Finset (Cell d) := fun ⟨i, b⟩ =>
    (Fintype.piFinset fun j : Fin d =>
      if j = i then {if b then (L i : ℤ) else -1} else Ico (0 : ℤ) (L j : ℤ))
  have mem_slab : ∀ (i : Fin d) (b : Bool) (p : Cell d), p ∈ slab (i, b) ↔
      p i = (if b then (L i : ℤ) else -1) ∧ ∀ j : Fin d, j ≠ i → 0 ≤ p j ∧ p j < L j := by
    intro i b p
    simp only [slab, Fintype.mem_piFinset]; constructor
    · intro h
      refine ⟨by simpa using h i, fun j hji => by simpa [hji] using h j⟩
    · rintro ⟨hi, hj⟩ j
      by_cases hji : j = i
      · subst hji; simpa using hi
      · simpa [hji] using hj j hji
  have slab_disj : (Set.univ : Set (Fin d × Bool)).PairwiseDisjoint slab := by
    rintro ⟨i₁, b₁⟩ _ ⟨i₂, b₂⟩ _ hne
    refine disjoint_left.mpr fun p h1 h2 => ?_
    rw [mem_slab] at h1; rw [mem_slab] at h2
    by_cases hi : i₁ = i₂
    · subst hi
      have hb : b₁ ≠ b₂ := fun h => hne (by rw [h])
      cases b₁ <;> cases b₂ <;> simp_all
    · have := h2.2 i₁ hi; have := h1.1; cases b₁ <;> simp_all
  have slab_card : ∀ (i : Fin d) (b : Bool),
      (slab (i, b)).card = ∏ j ∈ univ.erase i, L j := by
    intro i b
    simp only [slab, Fintype.card_piFinset]; rw [← mul_prod_erase univ _ (mem_univ i)]
    simp only [if_true, card_singleton, one_mul]; refine prod_congr rfl fun j hj => ?_
    rw [if_neg (mem_erase.mp hj).1, Int.card_Ico]; simp
  let N := (univ : Finset (Fin d × Bool)).biUnion slab
  have hNcard : N.card = orthotopeSurface L := by
    rw [card_biUnion (fun a _ b _ h => slab_disj trivial trivial h), Fintype.sum_prod_type]
    simp only [slab_card, Fintype.sum_bool, ← two_mul, mul_sum, orthotopeSurface]
  let supp : Cell d → Finset (Fin d × Bool) := fun p =>
    univ.filter fun ib : Fin d × Bool =>
      if ib.2 then (L ib.1 : ℤ) ≤ p ib.1 else p ib.1 < 0
  have supp_empty_iff : ∀ p, supp p = ∅ ↔ p ∈ H := fun p => by
    simp only [supp, filter_eq_empty_iff, mem_univ, forall_true_left, memH,
      Prod.forall, Bool.forall_bool]
    exact ⟨fun h i => ⟨by have := (h i).1; simp at this; omega,
        by have := (h i).2; simp at this; omega⟩,
      fun h i => ⟨by have := (h i).1; simp; omega, by have := (h i).2; simp; omega⟩⟩
  have supp_slab : ∀ ib p, p ∈ slab ib → supp p = {ib} := by
    rintro ⟨i, b⟩ p hp
    rw [mem_slab] at hp; ext ⟨j, c⟩
    simp only [supp, mem_filter, mem_univ, true_and, mem_singleton, Prod.mk.injEq]
    by_cases hji : j = i
    · subst hji; have := hL j; have := hp.1; cases b <;> cases c <;> simp_all; omega
    · have := hp.2 j hji; cases c <;> simp [hji] <;> omega
  have supp_step : ∀ u v : Cell d, AdjGrid u v → (supp v \ supp u).card ≤ 1 := by
    intro u v huv
    rcases adjGrid_iff.mp huv with ⟨i, hi, hrest⟩
    refine card_le_one.mpr fun ⟨j₁, b₁⟩ h1 ⟨j₂, b₂⟩ h2 => ?_
    simp only [supp, mem_sdiff, mem_filter, mem_univ, true_and] at h1 h2
    have hj1 : j₁ = i := by by_contra h; rw [hrest j₁ h] at h1; exact h1.2 h1.1
    have hj2 : j₂ = i := by by_contra h; rw [hrest j₂ h] at h2; exact h2.2 h2.1
    have := hL i; subst hj1; subst hj2
    cases b₁ <;> cases b₂ <;> simp_all <;> omega
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, by omega⟩
  have hi01 : i0 ≠ i1 := by intro h; exact absurd (congrArg Fin.val h) (by simp [i0, i1])
  refine ⟨?_, ?_⟩
  · let mkRib : Fin d → Bool → Fin d → Bool → Cell d := fun a ba b bb k =>
      if k = a then (if ba then (L a : ℤ) else -1)
      else if k = b then (if bb then (L b : ℤ) else -1) else 0
    let B1 := ((univ.erase i0) ×ˢ (univ : Finset Bool)).image
      fun jb => mkRib i0 false jb.1 jb.2
    let rTop : Cell d := mkRib i0 true i1 false
    let B := insert rTop B1
    have supp_rib : ∀ a ba b bb, a ≠ b → supp (mkRib a ba b bb) = {(a, ba), (b, bb)} := by
      intro a ba b bb hab
      ext ⟨k, c⟩
      simp only [supp, mkRib, mem_filter, mem_univ, true_and, mem_insert,
        mem_singleton, Prod.mk.injEq]
      by_cases hka : k = a
      · subst hka; have := hL k; cases ba <;> cases c <;> simp <;> omega
      · by_cases hkb : k = b
        · subst hkb; have := hL k; cases bb <;> cases c <;> simp [hka]; omega
        · have := hL k; cases c <;> simp [hka, hkb]; omega
    have hB1c : B1.card = 2 * (d - 1) := by
      rw [card_image_of_injOn]
      · simp [card_erase_of_mem (mem_univ i0), mul_comm]
      · rintro ⟨j₁, b₁⟩ h1 ⟨j₂, b₂⟩ h2 hEq
        have hj1 : i0 ≠ j₁ := (mem_erase.mp (mem_product.mp h1).1).1.symm
        have hj2 : i0 ≠ j₂ := (mem_erase.mp (mem_product.mp h2).1).1.symm
        have hs : ({(i0, false), (j₁, b₁)} : Finset _) = {(i0, false), (j₂, b₂)} := by
          have e1 := supp_rib i0 false j₁ b₁ hj1; have e2 := supp_rib i0 false j₂ b₂ hj2
          dsimp only at hEq; rw [← e1, ← e2, hEq]
        have hm : (j₁, b₁) ∈ ({(i0, false), (j₂, b₂)} : Finset _) := by rw [← hs]; simp
        simp only [mem_insert, mem_singleton] at hm
        exact hm.resolve_left fun h => hj1 (congrArg Prod.fst h).symm
    have hrTop_not : rTop ∉ B1 := by
      intro hm
      rcases mem_image.mp hm with ⟨⟨j, b⟩, hj, hEq⟩
      have hji : i0 ≠ j := (mem_erase.mp (mem_product.mp hj).1).1.symm
      have hs : ({(i0, false), (j, b)} : Finset _) = {(i0, true), (i1, false)} := by
        rw [← supp_rib i0 false j b hji, ← supp_rib i0 true i1 false hi01, hEq]
      have hm' : (i0, true) ∈ ({(i0, false), (j, b)} : Finset _) := by rw [hs]; simp
      simp only [mem_insert, mem_singleton, Prod.mk.injEq] at hm'; rcases hm' with ⟨_, h⟩ | ⟨h, _⟩
      · exact Bool.noConfusion h
      · exact hji h
    have hBc : B.card = 2 * d - 1 := by rw [card_insert_of_notMem hrTop_not, hB1c]; omega
    have hdNB : Disjoint N B := by
      rw [disjoint_left]; intro p hpN hpB
      rcases mem_biUnion.mp hpN with ⟨ib, _, hpib⟩
      have hc1 : (supp p).card = 1 := by rw [supp_slab ib p hpib]; simp
      have hc2 : (supp p).card = 2 := by
        rcases mem_insert.mp hpB with rfl | hp1
        · rw [supp_rib i0 true i1 false hi01, card_pair (fun h => hi01 (congrArg Prod.fst h))]
        · rcases mem_image.mp hp1 with ⟨⟨j, b⟩, hj, rfl⟩
          have hji : i0 ≠ j := (mem_erase.mp (mem_product.mp hj).1).1.symm
          rw [supp_rib i0 false j b hji, card_pair (by intro h; injection h; exact hji ‹_›)]
      omega
    let P := N ∪ B
    have hdPH : Disjoint P H := by
      rw [disjoint_right]; intro p hpH hpP
      have he : supp p = ∅ := (supp_empty_iff p).mpr hpH
      rcases mem_union.mp hpP with hpN | hpB
      · rcases mem_biUnion.mp hpN with ⟨ib, _, hs⟩
        have := supp_slab ib p hs; rw [he] at this; exact singleton_ne_empty ib this.symm
      · rcases mem_insert.mp hpB with rfl | hp1
        · exact absurd ((supp_rib i0 true i1 false hi01).symm.trans he) (by simp)
        · rcases mem_image.mp hp1 with ⟨⟨j, b⟩, hj, rfl⟩
          have hji : i0 ≠ j := (mem_erase.mp (mem_product.mp hj).1).1.symm
          exact absurd ((supp_rib i0 false j b hji).symm.trans he) (by simp)
    let baseCell : Fin d → Bool → Cell d := fun i b k =>
      if k = i then (if b then (L i : ℤ) else -1) else 0
    have base_in_slab : ∀ i b, baseCell i b ∈ slab (i, b) := fun i b =>
      (mem_slab i b _).mpr ⟨by simp [baseCell], fun j hji => by
        simpa [baseCell, hji] using Nat.succ_le_iff.mp (hL j)⟩
    have box_walk : ∀ (S : Finset (Cell d)) (p q : Cell d),
        (∀ r : Cell d, (∀ k, min (p k) (q k) ≤ r k ∧ r k ≤ max (p k) (q k)) → r ∈ S) →
        WalkG S p q := by
      intro S p q hbox
      suffices ∀ m : ℕ, m ≤ d →
          let mid : Cell d := fun k => if k.val < m then q k else p k
          WalkG S p mid by
        convert this d le_rfl using 1; ext k; simp [k.isLt]
      intro m hm
      induction m with
      | zero => exact .refl
      | succ m ih =>
        let prev : Cell d := fun k => if k.val < m then q k else p k
        let next : Cell d := fun k => if k.val < m + 1 then q k else p k
        let idx : Fin d := ⟨m, by omega⟩
        have hp_eq : Function.update prev idx (p idx) = prev := by
          ext k; by_cases h : k = idx
          · subst h; simp [prev, idx]
          · simp [h]
        have hn_eq : Function.update prev idx (q idx) = next := by
          ext k; by_cases h : k = idx
          · subst h; simp [next, idx]
          · have hne : k.val ≠ m := fun hv => h (Fin.ext hv)
            simp only [Function.update_of_ne h, prev, next]
            by_cases hlt : k.val < m
            · simp [hlt, show k.val < m + 1 by omega]
            · simp [hlt, show ¬ k.val < m + 1 by omega]
        have h1 : WalkG S
            (Function.update prev idx (p idx)) (Function.update prev idx (q idx)) := by
          refine walkGrid_axis prev idx (p idx) (q idx) fun z g1 g2 => hbox _ fun k => ?_
          by_cases h : k = idx
          · subst h; rw [Function.update_self]; exact ⟨g1, g2⟩
          · simp only [Function.update_of_ne h, prev]; split_ifs <;> omega
        rw [hp_eq, hn_eq] at h1; exact (ih (by omega)).trans h1
    have slab_to_base : ∀ i b p, p ∈ slab (i, b) →
        WalkG P (baseCell i b) p := by
      intro i b p hp
      have hb := (mem_slab i b _).mp (base_in_slab i b)
      have hp' := (mem_slab i b _).mp hp
      refine box_walk P (baseCell i b) p fun r hr => mem_union_left B
        (mem_biUnion.mpr ⟨(i, b), mem_univ _, (mem_slab i b r).mpr ⟨?_, ?_⟩⟩)
      · have := hr i; rw [hb.1, hp'.1] at this; simp at this; omega
      · intro j hji
        have := hr j; have := hb.2 j hji; have := hp'.2 j hji; omega
    let edgeCell : Fin d → Bool → Fin d → Bool → Cell d := fun a ba b bb k =>
      if k = a then (if ba then (L a : ℤ) else -1)
      else if k = b then (if bb then (L b : ℤ) - 1 else 0) else 0
    have edge_in : ∀ a ba b bb, a ≠ b → edgeCell a ba b bb ∈ slab (a, ba) :=
      fun a ba b bb _ => (mem_slab a ba _).mpr ⟨by simp [edgeCell], fun j hja => by
        have := hL j; have := hL b; simp only [edgeCell, if_neg hja]
        by_cases hjb : j = b
        · subst hjb; cases bb <;> simp <;> omega
        · simp [hjb]; omega⟩
    have edge_adj1 : ∀ a ba b bb, a ≠ b → AdjGrid (edgeCell a ba b bb) (mkRib a ba b bb) :=
      fun a ba b bb hab => adjGrid_iff.mpr ⟨b, by cases bb <;> simp [edgeCell, mkRib, hab.symm],
        fun k hkb => by simp [edgeCell, mkRib, hkb]⟩
    have edge_adj2 : ∀ a ba b bb, a ≠ b → AdjGrid (mkRib a ba b bb) (edgeCell b bb a ba) :=
      fun a ba b bb hab => adjGrid_iff.mpr ⟨a, by cases ba <;> simp [edgeCell, mkRib, hab],
        fun k hka => by
          by_cases hkb : k = b
          · subst hkb; simp [edgeCell, mkRib, hab.symm]
          · simp [edgeCell, mkRib, hka, hkb]⟩
    have walk_to_rib : ∀ a ba b bb (h : a ≠ b), mkRib a ba b bb ∈ P →
        WalkG P
          (baseCell a ba) (mkRib a ba b bb) := fun a ba b bb h hr =>
      (slab_to_base a ba _ (edge_in a ba b bb h)).tail
        ⟨mem_union_left B (mem_biUnion.mpr
            ⟨(a, ba), mem_univ _, edge_in a ba b bb h⟩), hr, edge_adj1 a ba b bb h⟩
    have walk_from_rib : ∀ a ba b bb (h : a ≠ b), mkRib a ba b bb ∈ P →
        WalkG P
          (mkRib a ba b bb) (baseCell b bb) := fun a ba b bb h hr =>
      (Relation.ReflTransGen.single ⟨hr, mem_union_left B (mem_biUnion.mpr
          ⟨(b, bb), mem_univ _, edge_in b bb a ba h.symm⟩), edge_adj2 a ba b bb h⟩).trans
        (rtg_symm (fun _ _ e => ⟨e.2.1, e.1, adjGrid_symm e.2.2⟩)
          (slab_to_base b bb _ (edge_in b bb a ba h.symm)))
    have base_inP : ∀ i b, baseCell i b ∈ P := fun i b =>
      mem_union_left B (mem_biUnion.mpr ⟨(i, b), mem_univ _, base_in_slab i b⟩)
    have rib1_inP : ∀ j ≠ i0, ∀ b, mkRib i0 false j b ∈ P := fun j hj b =>
      mem_union_right N (mem_insert_of_mem (mem_image.mpr
        ⟨(j, b), mem_product.mpr ⟨mem_erase.mpr ⟨hj, mem_univ j⟩, mem_univ b⟩, rfl⟩))
    have rTop_inP : rTop ∈ P := mem_union_right N (mem_insert_self rTop B1)
    have root_to_base : ∀ i b,
        WalkG P
          (baseCell i0 false) (baseCell i b) := by
      intro i b
      by_cases hi : i = i0
      · subst hi
        cases b
        · exact Relation.ReflTransGen.refl
        · exact ((walk_to_rib i0 false i1 false hi01 (rib1_inP i1 hi01.symm false)).trans
            (walk_from_rib i0 false i1 false hi01 (rib1_inP i1 hi01.symm false))).trans
            (rtg_symm (fun _ _ e => ⟨e.2.1, e.1, adjGrid_symm e.2.2⟩)
              ((walk_to_rib i0 true i1 false hi01 rTop_inP).trans
                (walk_from_rib i0 true i1 false hi01 rTop_inP)))
      · exact (walk_to_rib i0 false i b (Ne.symm hi) (rib1_inP i hi b)).trans
          (walk_from_rib i0 false i b (Ne.symm hi) (rib1_inP i hi b))
    have hPpoly : IsPolycube P := by
      refine ⟨⟨baseCell i0 false, base_inP i0 false⟩,
        isGridConnected_of_root (base_inP i0 false) fun p hp => ?_⟩
      rcases mem_union.mp hp with hpN | hpB
      · rcases mem_biUnion.mp hpN with ⟨⟨i, b⟩, _, hs⟩
        exact (root_to_base i b).trans (slab_to_base i b p hs)
      · rcases mem_insert.mp hpB with rfl | hp1
        · exact (root_to_base i1 false).trans
            (rtg_symm (fun _ _ e => ⟨e.2.1, e.1, adjGrid_symm e.2.2⟩)
              (walk_from_rib i0 true i1 false hi01 rTop_inP))
        · rcases mem_image.mp hp1 with ⟨⟨j, b⟩, hj, rfl⟩
          have hji : j ≠ i0 := (mem_erase.mp (mem_product.mp hj).1).1
          exact walk_to_rib i0 false j b hji.symm (rib1_inP j hji b)
    have hHpoly : IsPolycube H := by
      have h0 : (fun _ : Fin d => (0 : ℤ)) ∈ H := (memH _).mpr fun i => ⟨le_rfl,
        by exact_mod_cast hL i⟩
      refine ⟨⟨_, h0⟩, isGridConnected_of_root h0 fun p hp =>
        box_walk H _ p fun r hr => (memH r).mpr fun k => ?_⟩
      have := hr k; have := (memH p).mp hp k; omega
    have hCav : IsCavity P H := by
      refine ⟨hdPH, hHpoly, fun u hu v huv => ?_⟩
      by_cases hv : v ∈ H
      · exact Or.inl hv
      · right; apply mem_union_left
        rcases adjGrid_iff.mp huv with ⟨i, hi, hrest⟩
        have hui := (memH u).mp hu i
        have hvi : v i = -1 ∨ v i = L i := by
          by_contra hc
          exact hv ((memH v).mpr fun k => by
            by_cases hki : k = i
            · subst hki; omega
            · rw [← hrest k hki]; exact (memH u).mp hu k)
        rcases hvi with h1 | h2
        · exact mem_biUnion.mpr ⟨(i, false), mem_univ _,
            (mem_slab i false v).mpr ⟨h1, fun j hji => by
              rw [← hrest j hji]; exact (memH u).mp hu j⟩⟩
        · exact mem_biUnion.mpr ⟨(i, true), mem_univ _,
            (mem_slab i true v).mpr ⟨h2, fun j hji => by
              rw [← hrest j hji]; exact (memH u).mp hu j⟩⟩
    exact ⟨P, hPpoly, hCav, by rw [card_union_of_disjoint hdNB, hNcard, hBc]⟩
  · rintro _ ⟨P, hP, hCav, rfl⟩
    have hN_sub : N ⊆ P := by
      intro v hv
      rcases mem_biUnion.mp hv with ⟨⟨i, b⟩, _, hs⟩
      rw [mem_slab] at hs
      let u : Cell d := Function.update v i (if b then (L i : ℤ) - 1 else 0)
      have huH : u ∈ H := (memH u).mpr fun j => by
        by_cases hji : j = i
        · subst hji; have := hL j; cases b <;> simp [u] <;> omega
        · simpa [u, hji] using hs.2 j hji
      have huv : AdjGrid u v := adjGrid_iff.mpr ⟨i, by
        rw [hs.1]; cases b <;> simp [u], fun j hji => by simp [u, hji]⟩
      refine (hCav.2.2 u huH v huv).resolve_left fun hvH => ?_
      have := (supp_empty_iff v).mpr hvH
      rw [supp_slab (i, b) v ((mem_slab i b v).mpr hs)] at this; exact singleton_ne_empty _ this
    let r₀ : Cell d := fun k => if k = i0 then -1 else 0
    have hr₀N : r₀ ∈ N := mem_biUnion.mpr ⟨(i0, false), mem_univ _,
      (mem_slab i0 false r₀).mpr ⟨by simp [r₀], fun j hji => by
        simpa [r₀, hji] using Nat.succ_le_iff.mp (hL j)⟩⟩
    have hgrow : ∀ (k : ℕ) (T : Finset (Cell d)), k = P.card - T.card → r₀ ∈ T → T ⊆ P →
        (T.biUnion supp).card ≤ 1 + (T \ N).card →
        (P.biUnion supp).card ≤ 1 + (P \ N).card := by
      intro k
      induction k with
      | zero =>
        intro T hk _ hTP hinv
        have hEq : T = P := eq_of_subset_of_card_le hTP
          (by have := card_le_card hTP; omega)
        simpa [hEq] using hinv
      | succ k ih =>
        intro T hk hrT hTP hinv
        have hss : T ⊂ P := Finset.ssubset_iff_subset_ne.mpr ⟨hTP, fun h => by subst h; omega⟩
        obtain ⟨q, hqP, hqT⟩ := exists_of_ssubset hss
        have hstep : ∃ u ∈ T, ∃ v ∈ P, v ∉ T ∧ AdjGrid u v := by
          have hw := hP.2 r₀ (hTP hrT) q hqP
          induction hw with
          | refl => exact absurd hrT hqT
          | @tail b c _ hbc ihw =>
            by_cases hbT : b ∈ T
            · exact ⟨b, hbT, c, hbc.2.1, hqT, hbc.2.2⟩
            · exact ihw hbc.1 hbT
        rcases hstep with ⟨u, huT, v, hvP, hvT, huv⟩
        let T' := insert v T
        have hbi : T'.biUnion supp = T.biUnion supp ∪ (supp v \ supp u) := by
          ext x
          simp only [T', biUnion_insert, mem_union, mem_sdiff, mem_biUnion]; constructor
          · rintro (hvx | hT')
            · exact if hux : x ∈ supp u then Or.inl ⟨u, huT, hux⟩ else Or.inr ⟨hvx, hux⟩
            · exact Or.inl hT'
          · rintro (hT' | ⟨hvx, _⟩)
            · exact Or.inr hT'
            · exact Or.inl hvx
        have hinv' : (T'.biUnion supp).card ≤ 1 + (T' \ N).card := by
          by_cases hvN : v ∈ N
          · rcases mem_biUnion.mp hvN with ⟨⟨i, b⟩, _, hvs⟩
            have hsv : supp v = {(i, b)} := supp_slab (i, b) v hvs
            have hune : (supp u).Nonempty := nonempty_iff_ne_empty.mpr fun he =>
              disjoint_left.mp hCav.1 (hTP huT) ((supp_empty_iff u).mp he)
            obtain ⟨⟨j, c⟩, hjc⟩ := hune
            have hsub_vu : supp v ⊆ supp u := by
              rw [hsv, singleton_subset_iff]; rcases adjGrid_iff.mp huv with ⟨k, hk, hrest⟩
              by_cases hik : i = k
              · subst hik
                by_cases hji : j = i
                · subst hji
                  have hbc : c = b := by
                    simp only [supp, mem_filter, mem_univ, true_and] at hjc
                    have hvi := ((mem_slab j b v).mp hvs).1
                    have : (1 : ℤ) ≤ L j := by exact_mod_cast hL j
                    have : (u j - v j).natAbs = 1 := hk
                    cases b <;> cases c <;> simp only [Bool.false_eq_true, ↓reduceIte] at hjc hvi
                      <;> first | rfl | omega
                  rwa [← hbc]
                · exfalso
                  have hjv : (j, c) ∈ supp v := by
                    simp only [supp, mem_filter, mem_univ, true_and] at hjc ⊢
                    rwa [← hrest j hji]
                  rw [hsv, mem_singleton] at hjv; exact hji (congrArg Prod.fst hjv)
              · simp only [supp, mem_filter, mem_univ, true_and,
                  hrest i hik, ((mem_slab i b v).mp hvs).1]
                cases b <;> simp
            have hdiff0 : supp v \ supp u = ∅ := sdiff_eq_empty_iff_subset.mpr hsub_vu
            have hsdiff_eq : T' \ N = T \ N := by
              ext z; simp only [T', mem_sdiff, mem_insert]
              exact ⟨fun ⟨h1, h2⟩ => ⟨h1.resolve_left fun h => h2 (h ▸ hvN), h2⟩,
                fun ⟨h1, h2⟩ => ⟨Or.inr h1, h2⟩⟩
            rw [hbi, hdiff0, union_empty, hsdiff_eq]; exact hinv
          · have hsdiff_inc : (T' \ N).card = (T \ N).card + 1 := by
              have : T' \ N = insert v (T \ N) := by
                ext z; simp only [T', mem_sdiff, mem_insert]
                constructor
                · rintro ⟨rfl | hz, hn⟩
                  · exact Or.inl rfl
                  · exact Or.inr ⟨hz, hn⟩
                · rintro (rfl | ⟨hz, hn⟩)
                  · exact ⟨Or.inl rfl, hvN⟩
                  · exact ⟨Or.inr hz, hn⟩
              rw [this, card_insert_of_notMem fun h => hvT (mem_sdiff.mp h).1]
            have hle := (card_union_le (T.biUnion supp) (supp v \ supp u)).trans
              (Nat.add_le_add_left (supp_step u v huv) _)
            rw [← hbi] at hle; omega
        exact ih T' (by rw [card_insert_of_notMem hvT]; omega)
          (mem_insert_of_mem hrT) (insert_subset_iff.mpr ⟨hvP, hTP⟩) hinv'
    have hfinal := hgrow (P.card - 1) {r₀} (by simp) (mem_singleton_self r₀)
      (singleton_subset_iff.mpr (hN_sub hr₀N)) (by
        have hs0 : supp r₀ = {(i0, false)} := supp_slab (i0, false) r₀
          ((mem_slab i0 false r₀).mpr ⟨by simp [r₀], fun j hji => by
            simpa [r₀, hji] using Nat.succ_le_iff.mp (hL j)⟩)
        have hsd : ({r₀} : Finset (Cell d)) \ N = ∅ :=
          sdiff_eq_empty_iff_subset.mpr (singleton_subset_iff.mpr hr₀N)
        simp [hs0, hsd])
    have hall : P.biUnion supp = univ := by
      ext ⟨i, b⟩
      simp only [mem_univ, iff_true, mem_biUnion]
      let p : Cell d := fun k => if k = i then (if b then (L i : ℤ) else -1) else 0
      have hp : p ∈ slab (i, b) := (mem_slab i b p).mpr
        ⟨by simp [p], fun j hji => by simpa [p, hji] using Nat.succ_le_iff.mp (hL j)⟩
      exact ⟨p, hN_sub (mem_biUnion.mpr ⟨(i, b), mem_univ _, hp⟩),
        by rw [supp_slab (i, b) p hp]; simp⟩
    rw [hall] at hfinal
    have hcard_univ : (univ : Finset (Fin d × Bool)).card = 2 * d := by simp [mul_comm]
    rw [hcard_univ, card_sdiff_of_subset hN_sub] at hfinal; have := card_le_card hN_sub
    omega

/-- Translation and coordinate-permutation invariance of `ℤ^d` polycubes and cavities, yielding the
**exact unit-cavity size `4 * d - 1` and exact domino-cavity size `6 * d - 3`** in every dimension
`d ≥ 2` (specializing to `A283056(1) = 7, A283056(2) = 9` in `d = 2` and
`A399136(1) = 11, A399136(2) = 15` in `d = 3`). -/
theorem min_polycube_unit_and_domino_cavity {d : ℕ} (hd : 2 ≤ d) :
    IsLeast (polycubeCavitySizes d 1) (4 * d - 1) ∧
      IsLeast (polycubeCavitySizes d 2) (6 * d - 3) := by
  have iso_inv : ∀ (g : Cell d → Cell d), Function.Bijective g →
      (∀ u v, AdjGrid (g u) (g v) ↔ AdjGrid u v) →
      ∀ P H : Finset (Cell d), IsPolycube P → IsCavity P H →
        IsPolycube (P.image g) ∧ IsCavity (P.image g) (H.image g) ∧
          (P.image g).card = P.card := by
    classical
    intro g ⟨hinj, hsurj⟩ hga P H hP hH
    have liftC : ∀ S : Finset (Cell d), IsPolycube S → IsPolycube (S.image g) := fun S hS =>
      ⟨hS.1.image g, fun a ha b hb => by
        rcases mem_image.mp ha with ⟨a', ha', rfl⟩
        rcases mem_image.mp hb with ⟨b', hb', rfl⟩
        have hw := hS.2 a' ha' b' hb'; clear ha hb ha' hb'
        induction hw with
        | refl => exact .refl
        | tail _ hs ih =>
          exact ih.tail ⟨mem_image_of_mem g hs.1, mem_image_of_mem g hs.2.1, (hga _ _).mpr hs.2.2⟩⟩
    refine ⟨liftC P hP, ⟨disjoint_image_of_inj hinj hH.1, liftC H hH.2.1,
      fun u hu v huv => ?_⟩, card_image_of_injective _ hinj⟩
    rcases mem_image.mp hu with ⟨u', hu', rfl⟩
    obtain ⟨v', rfl⟩ := hsurj v
    exact (hH.2.2 u' hu' v' ((hga u' v').mp huv)).imp
      (mem_image_of_mem g) (mem_image_of_mem g)
  let L1 : Fin d → ℕ := fun _ => 1
  have hS1 : orthotopeSurface L1 + (2 * d - 1) = 4 * d - 1 := by
    simp [orthotopeSurface, L1]; omega
  have hc1 : (orthotope L1).card = 1 := by simp [orthotope, L1, Fintype.card_piFinset]
  let i0 : Fin d := ⟨0, by omega⟩
  let L2 : Fin d → ℕ := fun k => if k = i0 then 2 else 1
  have hS2 : orthotopeSurface L2 + (2 * d - 1) = 6 * d - 3 := by
    have hprod : ∀ i : Fin d, ∏ j ∈ univ.erase i, L2 j = if i = i0 then 1 else 2 := by
      intro i
      by_cases hi : i = i0
      · subst hi
        exact prod_eq_one fun j hj => by simp [L2, (mem_erase.mp hj).1]
      · rw [← mul_prod_erase (univ.erase i) _
          (mem_erase.mpr ⟨Ne.symm hi, mem_univ i0⟩)]
        rw [prod_eq_one fun j hj => by simp [L2, (mem_erase.mp hj).1], mul_one]
        simp only [L2, if_true, if_neg hi]
    unfold orthotopeSurface
    rw [sum_congr rfl fun i _ => hprod i, ← add_sum_erase univ _ (mem_univ i0)]
    simp only [if_true]
    rw [sum_congr rfl fun j hj => if_neg (mem_erase.mp hj).1,
      sum_const, card_erase_of_mem (mem_univ i0), smul_eq_mul]
    simp; omega
  have hc2 : (orthotope L2).card = 2 := by
    simp only [orthotope, Fintype.card_piFinset, Int.card_Ico, sub_zero, Int.toNat_natCast]
    rw [← mul_prod_erase univ _ (mem_univ i0)]; simp only [L2, if_true]
    rw [prod_eq_one fun j hj => if_neg (mem_erase.mp hj).1, mul_one]
  have hth1 := min_polycube_orthotope_cavity hd L1 (fun _ => le_rfl)
  have hth2 := min_polycube_orthotope_cavity hd L2 (fun k => by dsimp [L2]; split_ifs <;> omega)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rcases hth1.1 with ⟨P, hP, hC, hcP⟩
    exact ⟨P, orthotope L1, hP, hC, hc1, hcP.trans hS1⟩
  · rintro _ ⟨P, H, hP, hH, hcH, rfl⟩
    obtain ⟨p₀, rfl⟩ := card_eq_one.mp hcH
    let g : Cell d → Cell d := fun q k => q k - p₀ k
    have hbij : Function.Bijective g :=
      ⟨fun a b h => funext fun k => by have := congrFun h k; dsimp [g] at this; omega,
       fun b => ⟨fun k => b k + p₀ k, funext fun k => by simp [g]⟩⟩
    have hga : ∀ u v, AdjGrid (g u) (g v) ↔ AdjGrid u v := fun u v => by
      simp only [AdjGrid, g]; congr! 2 with k; congr 1; ring1
    rcases iso_inv g hbij hga P {p₀} hP hH with ⟨hPg, hCg, hcP⟩
    have hEq : ({p₀} : Finset (Cell d)).image g = orthotope L1 := by
      ext q; simp only [image_singleton, mem_singleton, orthotope, L1,
        Fintype.mem_piFinset, mem_Ico, g, sub_self, Nat.cast_one]
      exact ⟨fun h k => by
        rw [h]; exact ⟨le_rfl, by norm_num⟩, fun h => funext fun k => by have := h k; omega⟩
    rw [hEq] at hCg; rw [← hS1, ← hcP]; exact hth1.2 ⟨P.image g, hPg, hCg, rfl⟩
  · rcases hth2.1 with ⟨P, hP, hC, hcP⟩
    exact ⟨P, orthotope L2, hP, hC, hc2, hcP.trans hS2⟩
  · classical
    rintro _ ⟨P, H, hP, hH, hcH, rfl⟩
    obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hcH
    have hadj : AdjGrid a b := by
      have hw := hH.2.1.2 a (by simp) b (by simp)
      cases hw with
      | refl => exact absurd rfl hab
      | @tail c _ _ h2 =>
        rcases mem_insert.mp h2.1 with rfl | hc
        · exact h2.2.2
        · rw [mem_singleton.mp hc] at h2
          exfalso; rcases adjGrid_iff.mp h2.2.2 with ⟨k, hk, _⟩; simp at hk
    rcases adjGrid_iff.mp hadj with ⟨ax, hax, hrest⟩
    let lo : Cell d := fun k => if k = ax then min (a ax) (b ax) else a k
    let σ : Equiv.Perm (Fin d) := Equiv.swap ax i0
    let g : Cell d → Cell d := fun q k => q (σ k) - lo (σ k)
    have hbij : Function.Bijective g :=
      ⟨fun u v h => funext fun k => by
        have := congrFun h (σ.symm k); simp only [g, Equiv.apply_symm_apply] at this; omega,
       fun v => ⟨fun k => v (σ.symm k) + lo k, funext fun k => by simp [g]⟩⟩
    have hga : ∀ u v, AdjGrid (g u) (g v) ↔ AdjGrid u v := fun u v => by
      simp only [AdjGrid, g]; have : ∀ k, (u (σ k) - lo (σ k) - (v (σ k) - lo (σ k))).natAbs =
          (u (σ k) - v (σ k)).natAbs := fun k => by congr 1; ring1
      simp_rw [this]
      rw [Equiv.sum_comp σ fun k => (u k - v k).natAbs]
    rcases iso_inv g hbij hga P {a, b} hP hH with ⟨hPg, hCg, hcP⟩
    have hEq : ({a, b} : Finset (Cell d)).image g = orthotope L2 := by
      ext q
      simp only [image_insert, image_singleton, mem_insert,
        mem_singleton, orthotope, Fintype.mem_piFinset, mem_Ico, L2]
      constructor
      · rintro (rfl | rfl) k
        · by_cases hk : k = i0
          · subst hk; simp [g, σ, lo]; omega
          · have hne : σ k ≠ ax :=
              fun h => hk (by simpa [σ] using σ.injective (h.trans (Equiv.swap_apply_right ax
              i0).symm))
            simp [hk, g, lo, hne]
        · by_cases hk : k = i0
          · subst hk; simp [g, σ, lo]; omega
          · have hne : σ k ≠ ax :=
              fun h => hk (by simpa [σ] using σ.injective (h.trans (Equiv.swap_apply_right ax
              i0).symm))
            simp [hk, g, lo, hne, hrest (σ k) hne]
      · intro hq
        have hq0 := hq i0; simp only [if_true, Nat.cast_ofNat] at hq0
        have hrest_q : ∀ k ≠ i0, q k = 0 := fun k hk => by
          have := hq k; simp only [if_neg hk, Nat.cast_one] at this; omega
        have hcases : (q i0 = 0 ∨ q i0 = 1) := by omega
        have hga0 : g a i0 = a ax - min (a ax) (b ax) := by simp [g, σ, lo]
        have hgb0 : g b i0 = b ax - min (a ax) (b ax) := by simp [g, σ, lo]
        have hgar : ∀ k ≠ i0, g a k = 0 := fun k hk => by
          have hne : σ k ≠ ax :=
            fun h => hk (by simpa [σ] using σ.injective (h.trans (Equiv.swap_apply_right ax
            i0).symm))
          simp [g, lo, hne]
        have hgbr : ∀ k ≠ i0, g b k = 0 := fun k hk => by
          have hne : σ k ≠ ax :=
            fun h => hk (by simpa [σ] using σ.injective (h.trans (Equiv.swap_apply_right ax
            i0).symm))
          simp [g, lo, hne, hrest (σ k) hne]
        by_cases hmatch : q i0 = g a i0
        · left; ext k; by_cases hk : k = i0
          · subst hk; exact hmatch
          · rw [hrest_q k hk, hgar k hk]
        · right; ext k; by_cases hk : k = i0
          · subst hk; omega
          · rw [hrest_q k hk, hgbr k hk]
    rw [hEq] at hCg; rw [← hS2, ← hcP]; exact hth2.2 ⟨P.image g, hPg, hCg, rfl⟩

private lemma discrete_loomis_whitney :
    ∀ (m : ℕ) (H : Finset (Cell (m + 1))) (_ : H.Nonempty),
      (H.card : ℝ) ^ m ≤
        ∏ i : Fin (m + 1), ((H.image fun p (j : Fin m) => p (i.succAbove j)).card : ℝ) := by
  classical
  intro m; induction m with
  | zero =>
    intro H hHne; rw [pow_zero, Fin.prod_univ_one]; exact_mod_cast card_pos.mpr (hHne.image _)
  | succ m ih =>
    intro H hHne
    let d := m + 1
    let proj : Fin (d + 1) → Cell (d + 1) → Cell d := fun i p j => p (i.succAbove j)
    let last : Fin (d + 1) := Fin.last d
    let Z : Finset ℤ := H.image fun p => p last
    let slice : ℤ → Finset (Cell d) := fun z => (H.filter fun p => p last = z).image (proj last)
    have hH_sum : (H.card : ℝ) = ∑ z ∈ Z, ((slice z).card : ℝ) := by
      have h1 : H.card = ∑ z ∈ Z, (H.filter fun p => p last = z).card := by
        rw [← card_biUnion]
        · congr 1; ext p; simp only [Z, mem_biUnion, mem_image, mem_filter]
          exact ⟨fun hp => ⟨p last, ⟨p, hp, rfl⟩, hp, rfl⟩, fun ⟨_, _, hp, _⟩ => hp⟩
        · intro _ _ _ _ hne; exact disjoint_filter.mpr fun _ _ a b => hne (a.symm.trans b)
      have h2 : ∀ z ∈ Z, (slice z).card = (H.filter fun p => p last = z).card := fun z _ =>
        card_image_of_injOn fun p hp q hq h => by
          ext k; rcases Fin.eq_castSucc_or_eq_last k with ⟨j, rfl⟩ | rfl
          · simpa [proj, last, Fin.succAbove_last] using congrFun h j
          · rw [(mem_filter.mp hp).2, (mem_filter.mp hq).2]
      rw [h1, Nat.cast_sum]; exact sum_congr rfl fun z hz => by rw [h2 z hz]
    let P : Fin (d + 1) → ℝ := fun i => ((H.image (proj i)).card : ℝ)
    let f : ℤ → Fin d → ℝ := fun z j =>
      (((slice z).image fun (q : Cell d) (r : Fin m) => q (j.succAbove r)).card : ℝ)
    have hfiber : ∀ j : Fin d, ∑ z ∈ Z, f z j ≤ P j.castSucc := fun j => by
      let dropJ : Cell d → Cell m := fun q r => q (j.succAbove r)
      let glue : (Σ _ : ℤ, Cell m) → Cell d := fun ⟨z, u⟩ => Fin.snoc u z
      have hglue_inj : Function.Injective glue := fun ⟨z₁, u₁⟩ ⟨z₂, u₂⟩ h => by
        have hz : z₁ = z₂ := by simpa [glue, Fin.snoc_last] using congrFun h (Fin.last m)
        subst hz; congr 1; ext r; simpa [glue, Fin.snoc_castSucc] using congrFun h r.castSucc
      have hsub : (Z.sigma fun z => (slice z).image dropJ).image glue ⊆
          H.image (proj j.castSucc) := by
        intro _ hw; rcases mem_image.mp hw with ⟨⟨z, u⟩, hzu, rfl⟩
        rcases mem_sigma.mp hzu with ⟨_, hu⟩; rcases mem_image.mp hu with ⟨q, hq, rfl⟩
        rcases mem_image.mp hq with ⟨p, hp, rfl⟩; rcases mem_filter.mp hp with ⟨hpH, hpz⟩
        refine mem_image.mpr ⟨p, hpH, funext fun k => ?_⟩
        rcases Fin.eq_castSucc_or_eq_last k with ⟨r, rfl⟩ | rfl
        · simp only [proj, glue, dropJ, Fin.snoc_castSucc, last, Fin.succAbove_last]; congr 1
          by_cases hlt : r.val < j.val
          · have h1 : r.castSucc.castSucc < j.castSucc := hlt
            have h2 : r.castSucc < j := hlt
            rw [Fin.succAbove_of_castSucc_lt _ _ h1, Fin.succAbove_of_castSucc_lt _ _ h2]
          · have h1 : j.castSucc ≤ r.castSucc.castSucc := Nat.le_of_not_lt hlt
            have h2 : j ≤ r.castSucc := Nat.le_of_not_lt hlt
            rw [Fin.succAbove_of_le_castSucc _ _ h1, Fin.succAbove_of_le_castSucc _ _ h2]; rfl
        · simp only [proj, glue, Fin.snoc_last]
          have h1 : j.castSucc ≤ (Fin.last m).castSucc := Nat.le_of_lt_succ j.isLt
          have hlast : (Fin.last m).succ = last := rfl
          rw [Fin.succAbove_of_le_castSucc _ _ h1, hlast]; exact hpz
      have hle : ∑ z ∈ Z, ((slice z).image dropJ).card ≤ (H.image (proj j.castSucc)).card := by
        rw [← card_sigma, ← card_image_of_injective _ hglue_inj]; exact card_le_card hsub
      have hleR : ((∑ z ∈ Z, ((slice z).image dropJ).card : ℕ) : ℝ) ≤
          ((H.image (proj j.castSucc)).card : ℝ) := Nat.cast_le.mpr hle
      rwa [Nat.cast_sum] at hleR
    have holder : ∑ z ∈ Z, (∏ j : Fin d, f z j) ^ ((1 : ℝ) / (d : ℝ)) ≤
        (∏ j : Fin d, P j.castSucc) ^ ((1 : ℝ) / (d : ℝ)) := by
      have hP0 : ∀ j : Fin d, 0 ≤ P j.castSucc := fun _ => Nat.cast_nonneg _
      by_cases hzero : ∃ j : Fin d, P j.castSucc = 0
      · rcases hzero with ⟨j₀, hj₀⟩
        have hfz : ∀ z ∈ Z, f z j₀ = 0 := fun z hz =>
          le_antisymm ((single_le_sum (f := fun w => f w j₀) (fun _ _ => Nat.cast_nonneg _) hz
            ).trans ((hfiber j₀).trans_eq hj₀)) (Nat.cast_nonneg _)
        rw [sum_eq_zero fun z hz => by
          rw [prod_eq_zero (mem_univ j₀) (hfz z hz), Real.zero_rpow (by positivity)]]
        exact Real.rpow_nonneg (prod_nonneg fun j _ => hP0 j) _
      · have hPpos : ∀ j : Fin d, 0 < P j.castSucc := fun j =>
          lt_of_le_of_ne (hP0 j) fun e => hzero ⟨j, e.symm⟩
        set Q : ℝ := (∏ j : Fin d, P j.castSucc) ^ ((1 : ℝ) / (d : ℝ))
        have hQpos : 0 < Q := Real.rpow_pos_of_pos (prod_pos fun j _ => hPpos j) _
        rw [← div_le_one hQpos, sum_div]
        have hpt : ∀ z ∈ Z, (∏ j : Fin d, f z j) ^ ((1 : ℝ) / (d : ℝ)) / Q ≤
            ∑ j : Fin d, ((1 : ℝ) / (d : ℝ)) * (f z j / P j.castSucc) := fun z _ => by
          rw [← Real.div_rpow (prod_nonneg fun _ _ => Nat.cast_nonneg _)
            (prod_nonneg fun j _ => hP0 j), ← prod_div_distrib,
            ← Real.finsetProd_rpow _ _ fun j _ => div_nonneg (Nat.cast_nonneg _) (hP0 j)]
          exact Real.geom_mean_le_arith_mean_weighted univ (fun _ => (1 : ℝ) / (d : ℝ))
            (fun j => f z j / P j.castSucc) (fun _ _ => by positivity)
            (by simp [show (d : ℝ) ≠ 0 by positivity]) (fun _ _ => by positivity)
        refine (sum_le_sum hpt).trans ?_
        rw [sum_comm]
        have hsum1 : ∑ _j : Fin d, ((1 : ℝ) / (d : ℝ)) = 1 := by
          simp [show (d : ℝ) ≠ 0 by positivity]
        refine (sum_le_sum fun j _ => ?_).trans_eq hsum1
        rw [← mul_sum, ← sum_div]
        exact mul_le_of_le_one_right (by positivity) ((div_le_one (hPpos j)).mpr (hfiber j))
    have hslice_le : ∀ z ∈ Z, ((slice z).card : ℝ) ≤
        P last ^ ((1 : ℝ) / (d : ℝ)) * (∏ j : Fin d, f z j) ^ ((1 : ℝ) / (d : ℝ)) := fun z hz => by
      have hsub : slice z ⊆ H.image (proj last) := fun _ hq => by
        rcases mem_image.mp hq with ⟨p, hp, rfl⟩; exact mem_image_of_mem _ (mem_filter.mp hp).1
      have h1 : ((slice z).card : ℝ) ≤ P last := Nat.cast_le.mpr (card_le_card hsub)
      have hsne : (slice z).Nonempty := by
        rcases mem_image.mp hz with ⟨p, hp, hzp⟩
        exact ⟨proj last p, mem_image_of_mem _ (mem_filter.mpr ⟨hp, hzp⟩)⟩
      have h2 : ((slice z).card : ℝ) ^ m ≤ ∏ j : Fin d, f z j := ih (slice z) hsne
      have hnn : (0 : ℝ) ≤ (slice z).card := Nat.cast_nonneg _
      have hd' : (d : ℝ) ≠ 0 := by positivity
      have hsplit : ((slice z).card : ℝ) = ((slice z).card : ℝ) ^ ((1 : ℝ) / (d : ℝ)) *
          (((slice z).card : ℝ) ^ m) ^ ((1 : ℝ) / (d : ℝ)) := by
        rw [← Real.rpow_natCast _ m, ← Real.rpow_mul hnn, ← Real.rpow_add' hnn (by positivity),
          show (1 : ℝ) / (d : ℝ) + (m : ℝ) * (1 / (d : ℝ)) = 1 by
            have hd1 : (d : ℝ) = (m : ℝ) + 1 := by push_cast [d]; rfl
            field_simp; linarith, Real.rpow_one]
      have hdinv : (0 : ℝ) ≤ (1 : ℝ) / (d : ℝ) := by positivity
      rw [hsplit]; exact mul_le_mul (Real.rpow_le_rpow hnn h1 hdinv)
        (Real.rpow_le_rpow (pow_nonneg hnn m) h2 hdinv)
        (Real.rpow_nonneg (pow_nonneg hnn m) _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have htot : (H.card : ℝ) ≤
        P last ^ ((1 : ℝ) / (d : ℝ)) * (∏ j : Fin d, P j.castSucc) ^ ((1 : ℝ) / (d : ℝ)) := by
      rw [hH_sum]; refine (sum_le_sum hslice_le).trans ?_
      rw [← mul_sum]; exact mul_le_mul_of_nonneg_left holder (by positivity)
    have hPnn : ∀ i, 0 ≤ P i := fun _ => Nat.cast_nonneg _
    rw [← Real.mul_rpow (hPnn _) (prod_nonneg fun _ _ => hPnn _), mul_comm,
      show (∏ j : Fin d, P j.castSucc) * P last = ∏ i : Fin (d + 1), P i from
        (Fin.prod_univ_castSucc P).symm] at htot
    have hpow := pow_le_pow_left₀ (Nat.cast_nonneg H.card) htot d
    rw [← Real.rpow_natCast (_ ^ _) d, ← Real.rpow_mul (prod_nonneg fun _ _ => hPnn _),
      one_div_mul_cancel (by positivity : (d : ℝ) ≠ 0), Real.rpow_one] at hpow
    exact hpow

/-- **Main Theorem 5b (Universal Discrete Loomis-Whitney Lower Bound on `ℤ^d` Polycube Cavities)**:
for every dimension `d ≥ 2`, every `n ≥ 1`, and every `m ∈ polycubeCavitySizes d n`,
`2 ^ d * n ^ (d - 1) ≤ m ^ d` and consequently `2 * n ^ ((d - 1) / d) ≤ m`. -/
theorem polycube_cavity_loomis_whitney_lower {d n m : ℕ} (hd : 2 ≤ d) (hn : 1 ≤ n)
    (hm : m ∈ polycubeCavitySizes d n) :
    2 ^ d * n ^ (d - 1) ≤ m ^ d ∧
      2 * (n : ℝ) ^ (((d - 1 : ℕ) : ℝ) / (d : ℝ)) ≤ (m : ℝ) := by
  classical
  rcases hm with ⟨P, H, _, hCav, rfl, rfl⟩
  let proj : Fin d → Cell d → (Fin (d - 1) → ℤ) :=
    fun i p j => p (((i.cast (show d = d - 1 + 1 by omega)).succAbove j).cast (by omega))
  have hproj_le : ∀ i : Fin d, 2 * (H.image (proj i)).card ≤ P.card := by
    intro i
    let Pr := H.image (proj i)
    let mkExt : (Fin (d - 1) → ℤ) → ℤ → Cell d := fun w z k =>
      if hki : k = i then z
      else w ⟨if k.val < i.val then k.val else k.val - 1, by
        have := k.isLt; have := i.isLt
        have : k.val ≠ i.val := fun e => hki (Fin.ext e)
        split_ifs <;> omega⟩
    let fib : (Fin (d - 1) → ℤ) → Finset ℤ := fun w => (H.filter fun p => proj i p = w).image (· i)
    let extCell : Bool → (Fin (d - 1) → ℤ) → Cell d := fun b w =>
      if h : (fib w).Nonempty then mkExt w (if b then (fib w).max' h + 1 else (fib w).min' h - 1)
      else fun _ => 0
    have upd_eq : ∀ (p : Cell d) (z : ℤ), mkExt (proj i p) z = Function.update p i z := by
      intro p z; ext k
      by_cases hki : k = i
      · subst hki; simp [mkExt]
      · simp only [mkExt, dif_neg hki, Function.update_of_ne hki, proj]; congr 1
        have hne : k.val ≠ i.val := fun e => hki (Fin.ext e)
        by_cases hlt : k.val < i.val
        · simp only [if_pos hlt]; ext; simp [Fin.succAbove, Fin.lt_def, hlt]
        · simp only [if_neg hlt]; have hnot : ¬ k.val - 1 < i.val := by omega
          ext; simp [Fin.succAbove, Fin.lt_def, hnot]; omega
    have proj_upd : ∀ p z, proj i (Function.update p i z) = proj i p := fun p z => by
      ext j
      have hne' : ((i.cast (show d = d - 1 + 1 by omega)).succAbove j).cast (by omega) ≠ i :=
        fun e => Fin.succAbove_ne (i.cast (show d = d - 1 + 1 by omega)) j
          (Fin.ext (by simpa using congrArg Fin.val e))
      simp [proj, hne']
    have mem_sub : ∀ b w, w ∈ Pr → extCell b w ∈ P ∧ proj i (extCell b w) = w := by
      intro b w hw
      rcases mem_image.mp hw with ⟨p₀, hp₀, rfl⟩
      have hne : (fib (proj i p₀)).Nonempty :=
        ⟨p₀ i, mem_image.mpr ⟨p₀, mem_filter.mpr ⟨hp₀, rfl⟩, rfl⟩⟩
      cases b
      · obtain ⟨p, hp, hpi⟩ := mem_image.mp (min'_mem (fib (proj i p₀)) hne)
        rcases mem_filter.mp hp with ⟨hpH, hpw⟩
        have hEq : extCell false (proj i p₀) = Function.update p i (p i - 1) := by
          dsimp only [extCell]; rw [dif_pos hne, if_neg Bool.false_ne_true, ← hpi]
          exact hpw ▸ upd_eq p (p i - 1)
        rw [hEq]
        refine ⟨(hCav.2.2 p hpH _ (adjGrid_iff.mpr ⟨i, by simp,
          fun j hj => by simp [hj]⟩)).resolve_left fun hmem => ?_, (proj_upd p _).trans hpw⟩
        exact absurd (min'_le (fib (proj i p₀)) (p i - 1) (mem_image.mpr
          ⟨Function.update p i (p i - 1),
            mem_filter.mpr ⟨hmem, (proj_upd p _).trans hpw⟩, by simp⟩)) (by omega)
      · obtain ⟨p, hp, hpi⟩ := mem_image.mp (max'_mem (fib (proj i p₀)) hne)
        rcases mem_filter.mp hp with ⟨hpH, hpw⟩
        have hEq : extCell true (proj i p₀) = Function.update p i (p i + 1) := by
          dsimp only [extCell]; rw [dif_pos hne, if_pos rfl, ← hpi]
          exact hpw ▸ upd_eq p (p i + 1)
        rw [hEq]
        refine ⟨(hCav.2.2 p hpH _ (adjGrid_iff.mpr ⟨i, by simp,
          fun j hj => by simp [hj]⟩)).resolve_left fun hmem => ?_, (proj_upd p _).trans hpw⟩
        exact absurd (Finset.le_max' (fib (proj i p₀)) (p i + 1) (mem_image.mpr
          ⟨Function.update p i (p i + 1),
            mem_filter.mpr ⟨hmem, (proj_upd p _).trans hpw⟩, by simp⟩)) (by omega)
    have hdisj : Disjoint (Pr.image (extCell false)) (Pr.image (extCell true)) := by
      rw [disjoint_left]; intro q hf ht
      rcases mem_image.mp hf with ⟨w₁, hw₁, rfl⟩
      rcases mem_image.mp ht with ⟨w₂, hw₂, hEq⟩
      have hwEq : w₁ = w₂ := by rw [← (mem_sub false w₁ hw₁).2, ← hEq, (mem_sub true w₂ hw₂).2]
      subst hwEq; rcases mem_image.mp hw₁ with ⟨p₀, hp₀, rfl⟩
      have hne : (fib (proj i p₀)).Nonempty :=
        ⟨p₀ i, mem_image.mpr ⟨p₀, mem_filter.mpr ⟨hp₀, rfl⟩, rfl⟩⟩
      have hqi := congrFun hEq i
      simp only [extCell, hne, ↓reduceDIte, if_true, Bool.false_eq_true, if_false, mkExt] at hqi
      have := min'_le (fib (proj i p₀)) _ (max'_mem (fib (proj i p₀)) hne)
      omega
    have hsubU : Pr.image (extCell false) ∪ Pr.image (extCell true) ⊆ P :=
      union_subset
        (fun _ h => by rcases mem_image.mp h with ⟨w, hw, rfl⟩; exact (mem_sub false w hw).1)
        (fun _ h => by rcases mem_image.mp h with ⟨w, hw, rfl⟩; exact (mem_sub true w hw).1)
    have hle := card_le_card hsubU
    have cF : (Pr.image (extCell false)).card = Pr.card :=
      card_image_of_injOn fun a ha b hb h => by
        rw [← (mem_sub false a ha).2, h, (mem_sub false b hb).2]
    have cT : (Pr.image (extCell true)).card = Pr.card :=
      card_image_of_injOn fun a ha b hb h => by
        rw [← (mem_sub true a ha).2, h, (mem_sub true b hb).2]
    rw [card_union_of_disjoint hdisj, cF, cT] at hle
    change 2 * Pr.card ≤ P.card; omega
  have hlw : (H.card : ℝ) ^ (d - 1) ≤ ∏ i : Fin d, ((H.image (proj i)).card : ℝ) := by
    obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
    exact discrete_loomis_whitney m H hCav.2.1.1
  have h1 : 2 ^ d * H.card ^ (d - 1) ≤ P.card ^ d := by
    have hr : (2 : ℝ) ^ d * (H.card : ℝ) ^ (d - 1) ≤ (P.card : ℝ) ^ d := by
      calc (2 : ℝ) ^ d * (H.card : ℝ) ^ (d - 1)
          ≤ (2 : ℝ) ^ d * ∏ i : Fin d, ((H.image (proj i)).card : ℝ) :=
            mul_le_mul_of_nonneg_left hlw (by positivity)
        _ = ∏ i : Fin d, (2 * ((H.image (proj i)).card : ℝ)) := by
            rw [prod_mul_distrib]; simp
        _ ≤ ∏ _i : Fin d, (P.card : ℝ) :=
            by
              gcongr with i _; exact_mod_cast hproj_le i
        _ = (P.card : ℝ) ^ d := by simp
    exact_mod_cast hr
  refine ⟨h1, ?_⟩
  have hr : ((2 : ℝ) * (H.card : ℝ) ^ (((d - 1 : ℕ) : ℝ) / (d : ℝ))) ^ d ≤ (P.card : ℝ) ^ d := by
    rw [mul_pow, ← Real.rpow_natCast ((H.card : ℝ) ^ _) d, ← Real.rpow_mul (Nat.cast_nonneg _),
      div_mul_cancel₀ _ (by positivity : (d : ℝ) ≠ 0), Real.rpow_natCast]
    exact_mod_cast h1
  have := hn
  exact le_of_pow_le_pow_left₀ (by omega) (Nat.cast_nonneg _) hr

/-! #### Stitched discrete rhombic dodecahedra in `ℤ^3` and the `d ≥ 3` phase transition -/

private def rho3 (p : Cell 3) : ℕ :=
  max ((p 0).natAbs + (p 1).natAbs) (max ((p 0).natAbs + (p 2).natAbs) ((p 1).natAbs +
    (p 2).natAbs))

private noncomputable def rhombicBall (R : ℕ) : Finset (Cell 3) :=
  (Fintype.piFinset fun _ : Fin 3 => Icc (-(R : ℤ)) R).filter fun p => rho3 p ≤ R

private noncomputable def rhombicCorona (k : ℕ) : Finset (Cell 3) :=
  rhombicBall (2 * k + 1) \ rhombicBall (2 * k)

private noncomputable def rhombicBridge (k : ℕ) : Finset (Cell 3) :=
  (Fintype.piFinset fun _ : Fin 3 => Icc (-((2 * k + 2 : ℕ) : ℤ)) (2 * k + 2)).filter
    fun p => rho3 p = 2 * k + 2 ∧ ((univ : Finset (Fin 3)).filter fun i => p i = 0).card = 1

private lemma mem_rhombicBall {R : ℕ} {p : Cell 3} : p ∈ rhombicBall R ↔ rho3 p ≤ R := by
  unfold rhombicBall; rw [mem_filter, Fintype.mem_piFinset]
  refine ⟨fun h => h.2, fun h => ⟨fun i => mem_Icc.mpr ?_, h⟩⟩
  simp only [rho3, max_le_iff] at h; have h0 : (p 0).natAbs ≤ R := by omega
  have h1 : (p 1).natAbs ≤ R := by omega
  have h2 : (p 2).natAbs ≤ R := by omega
  fin_cases i <;> (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]; omega)

private lemma mem_rhombicCorona {k : ℕ} {p : Cell 3} :
    p ∈ rhombicCorona k ↔ rho3 p = 2 * k + 1 := by
  simp only [rhombicCorona, mem_sdiff, mem_rhombicBall]; omega

private lemma card_rhombicShell (R : ℕ) (hR : 1 ≤ R) :
    ((rhombicBall R).filter fun p => rho3 p = R).card =
      if R % 2 = 1 then 6 * R ^ 2 else 6 * R ^ 2 + 2 := by
  set S := (rhombicBall R).filter fun p => rho3 p = R; have memS : ∀ p : Cell 3, p ∈ S ↔
      (p 0).natAbs + (p 1).natAbs ≤ R ∧ (p 0).natAbs + (p 2).natAbs ≤ R ∧
      (p 1).natAbs + (p 2).natAbs ≤ R ∧ ((p 0).natAbs + (p 1).natAbs = R ∨
        (p 0).natAbs + (p 2).natAbs = R ∨ (p 1).natAbs + (p 2).natAbs = R) := fun p => by
    simp only [S, mem_filter, mem_rhombicBall]; unfold rho3; omega
  let mk3 : ℤ → ℤ → ℤ → Cell 3 := fun x y z i => match i with | 0 => x | 1 => y | 2 => z
  have mk3_inj : ∀ a b c u v w : ℤ, mk3 a b c = mk3 u v w → a = u ∧ b = v ∧ c = w :=
    fun a b c u v w h => ⟨congrFun h 0, congrFun h 1, congrFun h 2⟩
  let S1 := S.filter fun p => (p 0).natAbs + (p 1).natAbs = R
  let S2 := S.filter fun p => (p 0).natAbs + (p 1).natAbs < R ∧ (p 0).natAbs + (p 2).natAbs = R
  let S3 := S.filter fun p => (p 0).natAbs + (p 1).natAbs < R ∧ (p 0).natAbs + (p 2).natAbs < R
  have hpart : S = (S1 ∪ S2) ∪ S3 := by
    ext p; simp only [S1, S2, S3, mem_union, mem_filter]; rw [memS]; omega
  have d12 : Disjoint S1 S2 := disjoint_left.mpr fun _ a b => by
    simp only [S1, S2, mem_filter] at a b; omega
  have d123 : Disjoint (S1 ∪ S2) S3 := disjoint_left.mpr fun _ a b => by
    simp only [S1, S2, S3, mem_union, mem_filter] at a b; omega
  let diamond : ℕ → Finset (ℤ × ℤ) := fun r =>
    (aztecDiamond r).filter fun q => q.1.natAbs + q.2.natAbs = r
  have mD : ∀ q : ℤ × ℤ, q ∈ diamond R ↔ q.1.natAbs + q.2.natAbs = R := fun q => by
    simp only [diamond, mem_filter, mem_aztecDiamond]; omega
  let bnd : Fin 3 → ℤ × ℤ → ℤ := fun t q => match t with
    | 0 => min q.1.natAbs q.2.natAbs
    | 1 => min q.1.natAbs (q.2.natAbs - 1)
    | 2 => min q.1.natAbs q.2.natAbs - 1
  have cpiece : ∀ (T : Finset (Cell 3)) (t : Fin 3) (emb : (ℤ × ℤ) × ℤ → Cell 3),
      Function.Injective emb →
      (T = (diamond R).biUnion fun q => (Icc (-bnd t q) (bnd t q)).image fun z => emb (q, z)) →
      T.card = ∑ q ∈ diamond R, (2 * bnd t q + 1).toNat := fun T t emb hinj hEq => by
    rw [hEq, card_biUnion]
    · refine sum_congr rfl fun q _ => ?_
      rw [card_image_of_injective _ fun z₁ z₂ h => (Prod.mk.inj (hinj h)).2, Int.card_Icc]
      congr 1; omega
    · intro q₁ _ q₂ _ hne; refine disjoint_left.mpr fun _ h1 h2 => ?_
      rcases mem_image.mp h1 with ⟨_, _, rfl⟩
      rcases mem_image.mp h2 with ⟨_, _, he⟩
      exact hne (Prod.mk.inj (hinj he)).1.symm
  have c1 : S1.card = ∑ q ∈ diamond R, (2 * bnd 0 q + 1).toNat :=
    cpiece S1 0 (fun ⟨⟨x, y⟩, z⟩ => mk3 x y z)
      (fun ⟨⟨a, b⟩, c⟩ ⟨⟨u, v⟩, w⟩ h => by rcases mk3_inj a b c u v w h with ⟨rfl, rfl, rfl⟩; rfl)
      (by ext p; simp only [S1, mem_filter, memS, mem_biUnion, mD, mem_image,
            mem_Icc, bnd, Prod.exists]
          refine ⟨fun h => ⟨p 0, p 1, h.2, p 2, by omega, by ext i; fin_cases i <;> rfl⟩, ?_⟩
          rintro ⟨x, y, hxy, z, hz, rfl⟩; dsimp only [mk3]; omega)
  have c2 : S2.card = ∑ q ∈ diamond R, (2 * bnd 1 q + 1).toNat :=
    cpiece S2 1 (fun ⟨⟨x, z⟩, y⟩ => mk3 x y z)
      (fun ⟨⟨a, c⟩, b⟩ ⟨⟨u, w⟩, v⟩ h => by rcases mk3_inj a b c u v w h with ⟨rfl, rfl, rfl⟩; rfl)
      (by ext p; simp only [S2, mem_filter, memS, mem_biUnion, mD, mem_image,
            mem_Icc, bnd, Prod.exists]
          refine ⟨fun h => ⟨p 0, p 2, h.2.2, p 1, by omega, by ext i; fin_cases i <;> rfl⟩, ?_⟩
          rintro ⟨x, z, hxz, y, hy, rfl⟩; dsimp only [mk3]; omega)
  have c3 : S3.card = ∑ q ∈ diamond R, (2 * bnd 2 q + 1).toNat :=
    cpiece S3 2 (fun ⟨⟨y, z⟩, x⟩ => mk3 x y z)
      (fun ⟨⟨b, c⟩, a⟩ ⟨⟨v, w⟩, u⟩ h => by rcases mk3_inj a b c u v w h with ⟨rfl, rfl, rfl⟩; rfl)
      (by ext p; simp only [S3, mem_filter, memS, mem_biUnion, mD, mem_image,
            mem_Icc, bnd, Prod.exists]
          refine ⟨fun h => ⟨p 1, p 2, by omega, p 0, by omega, by ext i; fin_cases i <;> rfl⟩, ?_⟩
          rintro ⟨y, z, hyz, x, hx, rfl⟩; dsimp only [mk3]; omega)
  have hsumD : ∀ g : ℕ → ℕ, (∑ q ∈ diamond R, g q.1.natAbs) =
      g 0 + g 0 + g R + g R + 4 * ∑ a ∈ Ico 1 R, g a := fun g => by
    let Q := (Ico 1 R).biUnion fun a =>
      ({((a : ℤ), (R - a : ℤ)), ((a : ℤ), -((R : ℤ) - a)),
        (-(a : ℤ), (R - a : ℤ)), (-(a : ℤ), -((R : ℤ) - a))} : Finset (ℤ × ℤ))
    let Ax : Finset (ℤ × ℤ) := {(0, (R : ℤ)), (0, -(R : ℤ)), ((R : ℤ), 0), (-(R : ℤ), 0)}
    have hDeq : diamond R = Ax ∪ Q := by
      ext ⟨x, y⟩; simp only [mD, Ax, Q, mem_union, mem_insert, mem_singleton,
        mem_biUnion, mem_Ico, Prod.mk.injEq]
      refine ⟨fun h => ?_, fun h => by rcases h with (h | h | h | h) | ⟨a, ha,
        h | h | h | h⟩ <;> omega⟩
      by_cases hx : x = 0
      · exact Or.inl (by omega)
      · by_cases hy : y = 0
        · exact Or.inl (by omega)
        · exact Or.inr ⟨x.natAbs, ⟨by omega, by omega⟩, by omega⟩
    have hdAQ : Disjoint Ax Q := disjoint_left.mpr fun ⟨u, v⟩ a b => by
      simp only [Ax, Q, mem_insert, mem_singleton, mem_biUnion, mem_Ico] at a b
      rcases b with ⟨c, ⟨hc1, hc2⟩, h | h | h | h⟩ <;>
        rcases a with a | a | a | a <;> (simp only [Prod.mk.injEq] at a h; omega)
    have hAx : ∑ q ∈ Ax, g q.1.natAbs = g 0 + g 0 + g R + g R := by
      simp only [Ax]
      rw [sum_insert (by simp; omega), sum_insert (by simp; omega),
        sum_insert (by simp; omega), sum_singleton]; simp; ring1
    have hQ : ∑ q ∈ Q, g q.1.natAbs = 4 * ∑ a ∈ Ico 1 R, g a := by
      rw [sum_biUnion (fun a₁ _ a₂ _ hne => disjoint_left.mpr fun _ h1 h2 => by
        simp only [mem_insert, mem_singleton] at h1 h2
        rcases h1 with rfl | rfl | rfl | rfl <;> rcases h2 with h | h | h | h <;>
          (have := Prod.mk.inj h; omega)), mul_sum]
      refine sum_congr rfl fun a ha => ?_
      rw [mem_Ico] at ha
      rw [sum_insert (by simp; omega), sum_insert (by simp; omega),
        sum_insert (by simp; omega), sum_singleton]; simp; ring1
    rw [hDeq, sum_union hdAQ, hAx, hQ]
  let g : ℕ → ℕ := fun a =>
    (2 * (min (a : ℤ) ((R - a : ℕ) : ℤ)) + 1).toNat +
      (2 * (min (a : ℤ) (((R - a : ℕ) : ℤ) - 1)) + 1).toNat +
      (2 * (min (a : ℤ) ((R - a : ℕ) : ℤ) - 1) + 1).toNat
  have hSc : S.card = g 0 + g 0 + g R + g R + 4 * ∑ a ∈ Ico 1 R, g a := by
    rw [hpart, card_union_of_disjoint d123, card_union_of_disjoint d12,
      c1, c2, c3, ← sum_add_distrib, ← sum_add_distrib, ← hsumD g]
    refine sum_congr rfl fun q hq => ?_
    have h := (mD q).mp hq
    have hb : q.2.natAbs = R - q.1.natAbs := by omega
    dsimp only [g, bnd]; rw [hb]; omega
  have hg0R : g 0 + g 0 + g R + g R = 6 := by simp only [g]; omega
  have hg_val : ∀ a ∈ Ico 1 R,
      g a = if a ≤ R - 1 - a then 6 * a + 1 else 6 * (R - a) - 1 := fun a ha => by
    rw [mem_Ico] at ha; simp only [g]; split_ifs <;> omega
  have tri : ∀ m : ℕ, ∑ a ∈ Finset.range m, (6 * (a + 1)) = 3 * m * (m + 1) := fun m => by
    induction m with
    | zero => simp
    | succ m ih => rw [sum_range_succ, ih]; ring1
  rw [hSc, hg0R, sum_congr rfl hg_val]
  split_ifs with hodd
  · set k := R / 2
    have hRk : R = 2 * k + 1 := by omega
    have hpair : ∑ a ∈ Ico 1 R, (if a ≤ R - 1 - a then 6 * a + 1 else 6 * (R - a) - 1) =
        2 * ∑ j ∈ Finset.range k, (6 * (j + 1)) := by
      have hsp : Ico 1 R = (Finset.range k).image (· + 1) ∪
          (Finset.range k).image (fun j => R - (j + 1)) := by
        ext a; simp only [mem_Ico, mem_union, mem_image, mem_range]
        refine ⟨fun h => if hle : a ≤ k then Or.inl ⟨a - 1, by omega, by omega⟩
          else Or.inr ⟨R - a - 1, by omega, by omega⟩, fun h => by
            rcases h with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ <;> omega⟩
      have hdj : Disjoint ((Finset.range k).image (· + 1))
          ((Finset.range k).image fun j => R - (j + 1)) := disjoint_left.mpr fun _ a b => by
        simp only [mem_image, mem_range] at a b; omega
      rw [hsp, sum_union hdj, sum_image (by intro a _ b _ h; dsimp only at h; omega), sum_image (by
          intro a ha b hb h; simp only [mem_coe, mem_range] at ha hb; dsimp only at h; omega),
        ← sum_add_distrib, two_mul, ← sum_add_distrib]
      refine sum_congr rfl fun j hj => ?_
      rw [mem_range] at hj; rw [if_pos (by omega), if_neg (by omega)]; omega
    rw [hpair, tri k, hRk]; ring1
  · set k := R / 2
    have hRk : R = 2 * k := by omega
    have hk1 : 1 ≤ k := by omega
    have hpair : ∑ a ∈ Ico 1 R, (if a ≤ R - 1 - a then 6 * a + 1 else 6 * (R - a) - 1) =
        (6 * k - 1) + 2 * ∑ j ∈ Finset.range (k - 1), (6 * (j + 1)) := by
      let L1 := (Finset.range (k - 1)).image (· + 1)
      let L2 := (Finset.range (k - 1)).image fun j => R - (j + 1)
      have hsp : Ico 1 R = insert k (L1 ∪ L2) := by
        ext a; simp only [L1, L2, mem_Ico, mem_insert, mem_union, mem_image, mem_range]
        refine ⟨fun h => if he : a = k then Or.inl he else if hl : a < k then
          Or.inr (Or.inl ⟨a - 1, by omega, by omega⟩)
          else Or.inr (Or.inr ⟨R - a - 1, by omega, by omega⟩),
          fun h => by rcases h with rfl | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ <;> omega⟩
      have hkn : k ∉ L1 ∪ L2 := by
        simp only [L1, L2, mem_union, mem_image, mem_range]; omega
      have hdj : Disjoint L1 L2 := disjoint_left.mpr fun _ a b => by
        simp only [L1, L2, mem_image, mem_range] at a b; omega
      rw [hsp, sum_insert hkn, sum_union hdj, if_neg (by omega), show R - k = k by omega,
        sum_image (by intro a _ b _ h; dsimp only at h; omega),
        sum_image (by
          intro a ha b hb h; simp only [mem_coe, mem_range] at ha hb; dsimp only at h; omega),
        ← sum_add_distrib, two_mul, ← sum_add_distrib]
      refine congrArg (6 * k - 1 + ·) (sum_congr rfl fun j hj => ?_)
      rw [mem_range] at hj; rw [if_pos (by omega), if_neg (by omega)]; omega
    rw [hpair, tri (k - 1)]
    rcases Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega) with ⟨m, hm⟩
    rw [hm, show m.succ - 1 = m from rfl, Nat.succ_eq_add_one]
    rw [hm, Nat.succ_eq_add_one] at hRk; rw [hRk]
    have : 6 * (m + 1) - 1 + 2 * (3 * m * (m + 1)) = 6 * m ^ 2 + 12 * m + 5 := by
      have : 2 * (3 * m * (m + 1)) = 6 * m ^ 2 + 6 * m := by ring1
      omega
    rw [this]; ring1

private lemma card_rhombicBall_pair (k : ℕ) :
    (rhombicBall (2 * k)).card = 16 * k ^ 3 + 12 * k ^ 2 + 4 * k + 1 ∧
      (rhombicBall (2 * k + 1)).card = 16 * k ^ 3 + 36 * k ^ 2 + 28 * k + 7 := by
  have step : ∀ R : ℕ, (rhombicBall (R + 1)).card = (rhombicBall R).card +
      (if (R + 1) % 2 = 1 then 6 * (R + 1) ^ 2 else 6 * (R + 1) ^ 2 + 2) := fun R => by
    rw [← card_rhombicShell (R + 1) (by omega), ← card_union_of_disjoint
      (disjoint_left.mpr fun p h1 h2 => by
        simp only [mem_filter, mem_rhombicBall] at h1 h2; omega)]
    congr 1; ext p; simp only [mem_union, mem_filter, mem_rhombicBall]; omega
  induction k with
  | zero =>
    have h0 : rhombicBall 0 = {fun _ => 0} := by
      ext p; simp only [mem_rhombicBall, mem_singleton, rho3]
      exact ⟨fun h => funext fun i => by
        simp only [Nat.le_zero] at h
        fin_cases i <;>
          (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]; omega),
        fun h => by subst h; simp⟩
    have hc0 : (rhombicBall 0).card = 1 := by rw [h0, card_singleton]
    exact ⟨by simpa using hc0, by rw [step 0, hc0]; simp⟩
  | succ k ih =>
    have he : (rhombicBall (2 * (k + 1))).card =
        16 * (k + 1) ^ 3 + 12 * (k + 1) ^ 2 + 4 * (k + 1) + 1 := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, step (2 * k + 1), ih.2,
        if_neg (by omega)]; ring1
    refine ⟨he, ?_⟩
    rw [step (2 * (k + 1)), he, if_pos (by omega)]; ring1

private lemma mem_rhombicBridge {k : ℕ} {p : Cell 3} : p ∈ rhombicBridge k ↔
    (p 2 = 0 ∧ p 0 ≠ 0 ∧ p 1 ≠ 0 ∧ (p 0).natAbs + (p 1).natAbs = 2 * k + 2) ∨
    (p 1 = 0 ∧ p 0 ≠ 0 ∧ p 2 ≠ 0 ∧ (p 0).natAbs + (p 2).natAbs = 2 * k + 2) ∨
    (p 0 = 0 ∧ p 1 ≠ 0 ∧ p 2 ≠ 0 ∧ (p 1).natAbs + (p 2).natAbs = 2 * k + 2) := by
  unfold rhombicBridge; rw [mem_filter, Fintype.mem_piFinset]; simp only [mem_Icc, rho3]
  have hzero1 : ((univ : Finset (Fin 3)).filter fun i => p i = 0).card = 1 ↔
      (p 2 = 0 ∧ p 0 ≠ 0 ∧ p 1 ≠ 0) ∨ (p 1 = 0 ∧ p 0 ≠ 0 ∧ p 2 ≠ 0) ∨
      (p 0 = 0 ∧ p 1 ≠ 0 ∧ p 2 ≠ 0) := by
    have huniv : (univ : Finset (Fin 3)) = {0, 1, 2} := by ext i; fin_cases i <;> simp
    rw [huniv]
    by_cases h0 : p 0 = 0 <;> by_cases h1 : p 1 = 0 <;> by_cases h2 : p 2 = 0 <;>
      simp [filter_insert, filter_singleton, h0, h1, h2]
  refine ⟨fun ⟨_, hr, hz⟩ => ?_, fun h => ⟨fun i => by
      fin_cases i <;>
        (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]; omega),
    by omega, hzero1.mpr (h.imp (fun c => ⟨c.1, c.2.1, c.2.2.1⟩)
      (Or.imp (fun c => ⟨c.1, c.2.1, c.2.2.1⟩) (fun c => ⟨c.1, c.2.1, c.2.2.1⟩)))⟩⟩
  rcases hzero1.mp hz with c | c | c
  · exact Or.inl ⟨c.1, c.2.1, c.2.2, by omega⟩
  · exact Or.inr (Or.inl ⟨c.1, c.2.1, c.2.2, by omega⟩)
  · exact Or.inr (Or.inr ⟨c.1, c.2.1, c.2.2, by omega⟩)

private lemma card_rhombicBridge (k : ℕ) : (rhombicBridge k).card = 12 * (2 * k + 1) := by
  let mk3 : ℤ → ℤ → ℤ → Cell 3 := fun x y z i => match i with | 0 => x | 1 => y | 2 => z
  set R := 2 * k
  let pt : Fin 12 → ℕ → Cell 3 := fun s t =>
    let a : ℤ := t
    let b : ℤ := ((R + 2 : ℕ) : ℤ) - t
    match s with
    | 0 => mk3 a b 0 | 1 => mk3 a (-b) 0 | 2 => mk3 (-a) b 0 | 3 => mk3 (-a) (-b) 0
    | 4 => mk3 a 0 b | 5 => mk3 a 0 (-b) | 6 => mk3 (-a) 0 b | 7 => mk3 (-a) 0 (-b)
    | 8 => mk3 0 a b | 9 => mk3 0 a (-b) | 10 => mk3 0 (-a) b | 11 => mk3 0 (-a) (-b)
  let arc : Fin 12 → Finset (Cell 3) := fun s => (Icc 1 (R + 1)).image (pt s)
  have hEq : rhombicBridge k = (univ : Finset (Fin 12)).biUnion arc := by
    ext p
    rw [mem_rhombicBridge]; simp only [arc, mem_biUnion, mem_univ, true_and, mem_image, mem_Icc]
    constructor
    · have ext3 : ∀ x y z, p 0 = x → p 1 = y → p 2 = z → mk3 x y z = p := fun x y z a b c => by
        ext i; fin_cases i <;> simp [mk3, a, b, c]
      rintro (⟨hz, hx, hy, hs⟩ | ⟨hy, hx, hz, hs⟩ | ⟨hx, hy, hz, hs⟩)
      · by_cases gx : 0 < p 0 <;> by_cases gy : 0 < p 1
        · exact ⟨0, (p 0).natAbs, ⟨by omega, by omega⟩, ext3 _ _ _ (by omega) (by omega) hz⟩
        · exact ⟨1, (p 0).natAbs, ⟨by omega, by omega⟩, ext3 _ _ _ (by omega) (by omega) hz⟩
        · exact ⟨2, (p 0).natAbs, ⟨by omega, by omega⟩, ext3 _ _ _ (by omega) (by omega) hz⟩
        · exact ⟨3, (p 0).natAbs, ⟨by omega, by omega⟩, ext3 _ _ _ (by omega) (by omega) hz⟩
      · by_cases gx : 0 < p 0 <;> by_cases gz : 0 < p 2
        · exact ⟨4, (p 0).natAbs, ⟨by omega, by omega⟩, ext3 _ _ _ (by omega) hy (by omega)⟩
        · exact ⟨5, (p 0).natAbs, ⟨by omega, by omega⟩, ext3 _ _ _ (by omega) hy (by omega)⟩
        · exact ⟨6, (p 0).natAbs, ⟨by omega, by omega⟩, ext3 _ _ _ (by omega) hy (by omega)⟩
        · exact ⟨7, (p 0).natAbs, ⟨by omega, by omega⟩, ext3 _ _ _ (by omega) hy (by omega)⟩
      · by_cases gy : 0 < p 1 <;> by_cases gz : 0 < p 2
        · exact ⟨8, (p 1).natAbs, ⟨by omega, by omega⟩, ext3 _ _ _ hx (by omega) (by omega)⟩
        · exact ⟨9, (p 1).natAbs, ⟨by omega, by omega⟩, ext3 _ _ _ hx (by omega) (by omega)⟩
        · exact ⟨10, (p 1).natAbs, ⟨by omega, by omega⟩, ext3 _ _ _ hx (by omega) (by omega)⟩
        · exact ⟨11, (p 1).natAbs, ⟨by omega, by omega⟩, ext3 _ _ _ hx (by omega) (by omega)⟩
    · rintro ⟨s, t, ht, rfl⟩
      have h1 : (t : ℤ) ≠ 0 := by omega
      have h2 : ((R + 2 : ℕ) : ℤ) - t ≠ 0 := by omega
      have nh1 := neg_ne_zero.mpr h1; have nh2 := neg_ne_zero.mpr h2
      fin_cases s
      · exact Or.inl ⟨rfl, h1, h2, by dsimp [pt, mk3]; omega⟩
      · exact Or.inl ⟨rfl, h1, nh2, by dsimp [pt, mk3]; omega⟩
      · exact Or.inl ⟨rfl, nh1, h2, by dsimp [pt, mk3]; omega⟩
      · exact Or.inl ⟨rfl, nh1, nh2, by dsimp [pt, mk3]; omega⟩
      · exact Or.inr (Or.inl ⟨rfl, h1, h2, by dsimp [pt, mk3]; omega⟩)
      · exact Or.inr (Or.inl ⟨rfl, h1, nh2, by dsimp [pt, mk3]; omega⟩)
      · exact Or.inr (Or.inl ⟨rfl, nh1, h2, by dsimp [pt, mk3]; omega⟩)
      · exact Or.inr (Or.inl ⟨rfl, nh1, nh2, by dsimp [pt, mk3]; omega⟩)
      · exact Or.inr (Or.inr ⟨rfl, h1, h2, by dsimp [pt, mk3]; omega⟩)
      · exact Or.inr (Or.inr ⟨rfl, h1, nh2, by dsimp [pt, mk3]; omega⟩)
      · exact Or.inr (Or.inr ⟨rfl, nh1, h2, by dsimp [pt, mk3]; omega⟩)
      · exact Or.inr (Or.inr ⟨rfl, nh1, nh2, by dsimp [pt, mk3]; omega⟩)
  rw [hEq, card_biUnion]
  · have hc : ∀ s : Fin 12, (arc s).card = R + 1 := fun s => by
      rw [card_image_of_injOn]
      · simp
      · intro t₁ h1 t₂ h2 h
        have c0 := congrFun h 0; have c1 := congrFun h 1
        fin_cases s <;> (dsimp only [pt, mk3] at c0 c1; omega)
    simp only [hc, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  · intro s₁ _ s₂ _ hne
    refine disjoint_left.mpr fun _ a b => ?_
    rcases mem_image.mp a with ⟨t₁, h1, rfl⟩
    rcases mem_image.mp b with ⟨t₂, h2, h⟩
    rw [mem_Icc] at h1 h2
    let code : Cell 3 → ℕ := fun q =>
      if q 2 = 0 then (if 0 < q 0 then 0 else 2) + (if 0 < q 1 then 0 else 1)
      else if q 1 = 0 then 4 + (if 0 < q 0 then 0 else 2) + (if 0 < q 2 then 0 else 1)
      else 8 + (if 0 < q 1 then 0 else 2) + (if 0 < q 2 then 0 else 1)
    have sg : ∀ (s : Fin 12) (t : ℕ), 1 ≤ t ∧ t ≤ R + 1 → s.val = code (pt s t) := by
      intro s t ht
      have ha : 0 < (t : ℤ) := by omega
      have hb : 0 < ((R + 2 : ℕ) : ℤ) - t := by omega
      have hna : ¬ 0 < -(t : ℤ) := by omega
      have hnb : ¬ 0 < -(((R + 2 : ℕ) : ℤ) - t) := by omega
      have hza : (t : ℤ) ≠ 0 := by omega
      have hzb : ((R + 2 : ℕ) : ℤ) - t ≠ 0 := by omega
      have hnza : -(t : ℤ) ≠ 0 := by omega
      have hnzb : -(((R + 2 : ℕ) : ℤ) - t) ≠ 0 := by omega
      fin_cases s <;> (dsimp only [code, pt, mk3]; repeat first
        | rw [if_pos rfl] | rw [if_pos ha] | rw [if_pos hb]
        | rw [if_neg hna] | rw [if_neg hnb] | rw [if_neg hza]
        | rw [if_neg hzb] | rw [if_neg hnza] | rw [if_neg hnzb])
    exact hne (Fin.ext ((sg s₁ t₁ h1).trans (h ▸ (sg s₂ t₂ h2).symm)))

private lemma rhombic_dodecahedron_polycube (k : ℕ) (hk : 1 ≤ k) :
    IsPolycube (rhombicCorona k ∪ rhombicBridge k) := by
  let mk3 : ℤ → ℤ → ℤ → Cell 3 := fun x y z i => match i with | 0 => x | 1 => y | 2 => z
  let N := rhombicCorona k
  let B := rhombicBridge k
  let P := N ∪ B
  have inN : ∀ p, rho3 p = 2 * k + 1 → p ∈ P := fun p h =>
    mem_union_left B (mem_rhombicCorona.mpr h)
  have inB : ∀ p, p ∈ B → p ∈ P := fun p h => mem_union_right N h
  let apex : Cell 3 := mk3 (2 * (k : ℤ) + 1) 0 0
  have hapex : apex ∈ P := inN apex (by simp [apex, mk3, rho3]; omega)
  have mk3_adj : ∀ x₁ y₁ z₁ x₂ y₂ z₂ : ℤ,
      (x₁ - x₂).natAbs + (y₁ - y₂).natAbs + (z₁ - z₂).natAbs = 1 →
      AdjGrid (mk3 x₁ y₁ z₁) (mk3 x₂ y₂ z₂) := fun x₁ y₁ z₁ x₂ y₂ z₂ h => by
    simp only [AdjGrid, Fin.sum_univ_three, mk3]; omega
  have zigzag : ∀ (emb : ℤ → ℤ → Cell 3),
      (∀ a b, a.natAbs + b.natAbs = 2 * k + 1 → emb a b ∈ P) →
      (∀ a b, a ≠ 0 → b ≠ 0 → a.natAbs + b.natAbs = 2 * k + 2 → emb a b ∈ P) →
      (∀ a₁ b₁ a₂ b₂, (a₁ - a₂).natAbs + (b₁ - b₂).natAbs = 1 →
        AdjGrid (emb a₁ b₁) (emb a₂ b₂)) →
      ∀ sx sy : ℤ, sx.natAbs = 1 → sy.natAbs = 1 →
        (∀ t : ℕ, t ≤ 2 * k + 1 →
          WalkG P
            (emb 0 (sy * (2 * k + 1))) (emb (sx * t) (sy * ((2 * k + 1 : ℕ) - t)))) ∧
        (∀ t : ℕ, 1 ≤ t → t ≤ 2 * k + 1 →
          WalkG P
            (emb 0 (sy * (2 * k + 1))) (emb (sx * t) (sy * ((2 * k + 2 : ℕ) - t)))) := by
    intro emb hN' hB' hA sx sy hsx hsy
    have hmul : ∀ (s : ℤ) (z : ℤ), s.natAbs = 1 → (s * z).natAbs = z.natAbs := fun s z hs => by
      rw [Int.natAbs_mul, hs, one_mul]
    have h1 : ∀ t : ℕ, t ≤ 2 * k + 1 →
        WalkG P
          (emb 0 (sy * (2 * k + 1))) (emb (sx * t) (sy * ((2 * k + 1 : ℕ) - t))) := by
      intro t ht
      induction t with
      | zero => simp; rfl
      | succ t ih =>
        have pN1 : emb (sx * t) (sy * ((2 * k + 1 : ℕ) - t)) ∈ P :=
          hN' _ _ (by rw [hmul sx _ hsx, hmul sy _ hsy]; omega)
        have pB : emb (sx * ↑(t + 1)) (sy * ((2 * k + 1 : ℕ) - t)) ∈ P :=
          hB' _ _ (fun h => by
              have := congrArg Int.natAbs h; rw [hmul sx _ hsx] at this; simp at this; omega)
            (fun h => by
              have := congrArg Int.natAbs h; rw [hmul sy _ hsy] at this; simp at this; omega)
            (by rw [hmul sx _ hsx, hmul sy _ hsy]; omega)
        have pN2 : emb (sx * ↑(t + 1)) (sy * ((2 * k + 1 : ℕ) - ↑(t + 1))) ∈ P :=
          hN' _ _ (by rw [hmul sx _ hsx, hmul sy _ hsy]; omega)
        refine ((ih (by omega)).tail ⟨pN1, pB, hA _ _ _ _ ?_⟩).tail ⟨pB, pN2, hA _ _ _ _ ?_⟩
        · have : sx * (t : ℤ) - sx * ↑(t + 1) = sx * (-1) := by push_cast; ring1
          rw [this, sub_self, Int.natAbs_zero, add_zero, hmul sx _ hsx]; simp
        · have : sy * ((2 * k + 1 : ℕ) - ↑(t + 1)) = sy * ((2 * k + 1 : ℕ) - t) - sy := by
            push_cast; ring1
          rw [sub_self, Int.natAbs_zero, zero_add, this,
            show sy * (↑(2 * k + 1) - ↑t) - (sy * (↑(2 * k + 1) - ↑t) - sy) = sy by ring1, hsy]
    refine ⟨h1, fun t ht1 ht2 => ?_⟩
    have hprev := h1 (t - 1) (by omega)
    have hEq : ((2 * k + 1 : ℕ) : ℤ) - ↑(t - 1) = ((2 * k + 2 : ℕ) : ℤ) - t := by omega
    refine hprev.tail ⟨hN' _ _ (by rw [hmul sx _ hsx, hmul sy _ hsy]; omega), hB' _ _ (fun h => by
        have := congrArg Int.natAbs h; rw [hmul sx _ hsx] at this; simp at this; omega)
        (by intro h; have := congrArg Int.natAbs h; rw [hmul sy _ hsy] at this; simp at this; omega)
        (by rw [hmul sx _ hsx, hmul sy _ hsy]; omega), hA _ _ _ _ ?_⟩
    rw [hEq, sub_self, Int.natAbs_zero, add_zero,
      show sx * ↑(t - 1) - sx * ↑t = sx * (-1) by zify [ht1]; ring1, hmul sx _ hsx]; simp
  let embXY : ℤ → ℤ → Cell 3 := fun a b => mk3 a b 0
  let embXZ : ℤ → ℤ → Cell 3 := fun a b => mk3 a 0 b
  let embYZ : ℤ → ℤ → Cell 3 := fun a b => mk3 0 a b
  have zzXY := zigzag embXY
    (fun a b h => inN _ (by simp [embXY, mk3, rho3]; omega))
    (fun a b ha hb h => inB _ (mem_rhombicBridge.mpr (Or.inl ⟨rfl, ha, hb, h⟩)))
    (fun a₁ b₁ a₂ b₂ h => mk3_adj a₁ b₁ 0 a₂ b₂ 0 (by simpa using h))
  have zzXZ := zigzag embXZ
    (fun a b h => inN _ (by simp [embXZ, mk3, rho3]; omega))
    (fun a b ha hb h => inB _ (mem_rhombicBridge.mpr (Or.inr (Or.inl ⟨rfl, ha, hb, h⟩))))
    (fun a₁ b₁ a₂ b₂ h => mk3_adj a₁ 0 b₁ a₂ 0 b₂ (by simp; omega))
  have zzYZ := zigzag embYZ
    (fun a b h => inN _ (by simp [embYZ, mk3, rho3]; omega))
    (fun a b ha hb h => inB _ (mem_rhombicBridge.mpr (Or.inr (Or.inr ⟨rfl, ha, hb, h⟩))))
    (fun a₁ b₁ a₂ b₂ h => mk3_adj 0 a₁ b₁ 0 a₂ b₂ (by simpa using h))
  have symP : ∀ {u v}, WalkG P u v →
      WalkG P v u :=
    rtg_symm (fun _ _ h => ⟨h.2.1, h.1, adjGrid_symm h.2.2⟩)
  have apex_to_Y : ∀ sy : ℤ, sy.natAbs = 1 →
      WalkG P
        apex (embXY 0 (sy * (2 * k + 1))) := fun sy hsy => by
    have h := (zzXY 1 sy (by simp) hsy).1 (2 * k + 1) le_rfl
    have he : embXY (1 * ↑(2 * k + 1)) (sy * (↑(2 * k + 1) - ↑(2 * k + 1))) = apex := by
      ext i; fin_cases i <;> simp [embXY, apex, mk3]
    rw [he] at h; exact symP h
  have apex_to_Z : ∀ sz : ℤ, sz.natAbs = 1 →
      WalkG P
        apex (embXZ 0 (sz * (2 * k + 1))) := fun sz hsz => by
    have h := (zzXZ 1 sz (by simp) hsz).1 (2 * k + 1) le_rfl
    have he : embXZ (1 * ↑(2 * k + 1)) (sz * (↑(2 * k + 1) - ↑(2 * k + 1))) = apex := by
      ext i; fin_cases i <;> simp [embXZ, apex, mk3]
    rw [he] at h; exact symP h
  have sgn1 : ∀ z : ℤ, (if 0 ≤ z then (1 : ℤ) else -1).natAbs = 1 ∧
      (if 0 ≤ z then (1 : ℤ) else -1) * (z.natAbs : ℤ) = z := fun z =>
    ⟨by split_ifs <;> simp, by
      split_ifs with h
      · simp [Int.natAbs_of_nonneg h]
      · have := Int.ofNat_natAbs_of_nonpos (le_of_not_ge h); omega⟩
  have mk3_eq : ∀ p : Cell 3, mk3 (p 0) (p 1) (p 2) = p := fun p => by
    ext i; fin_cases i <;> rfl
  refine ⟨⟨apex, hapex⟩, isGridConnected_of_root hapex fun p hp => ?_⟩
  rcases mem_union.mp hp with hpN | hpB
  · have hr := mem_rhombicCorona.mp hpN
    simp only [rho3] at hr; have h3 : (p 0).natAbs + (p 1).natAbs = 2 * k + 1 ∨
        (p 0).natAbs + (p 2).natAbs = 2 * k + 1 ∨
        (p 1).natAbs + (p 2).natAbs = 2 * k + 1 := by omega
    rcases h3 with hxy | hxz | hyz
    · set sx : ℤ := if 0 ≤ p 0 then 1 else -1
      set sy : ℤ := if 0 ≤ p 1 then 1 else -1
      have w1 := (apex_to_Y sy (sgn1 (p 1)).1).trans
        ((zzXY sx sy (sgn1 (p 0)).1 (sgn1 (p 1)).1).1 (p 0).natAbs (by omega))
      have he1 : embXY (sx * (p 0).natAbs) (sy * (↑(2 * k + 1) - (p 0).natAbs)) =
          Function.update p 2 0 := by
        have : ((2 * k + 1 : ℕ) : ℤ) - (p 0).natAbs = (p 1).natAbs := by omega
        rw [this, (sgn1 (p 0)).2, (sgn1 (p 1)).2]; ext i; fin_cases i <;> simp [embXY, mk3]
      rw [he1] at w1
      exact w1.trans (by
        simpa using walkGrid_axis (S := P) p 2 0 (p 2) fun z g1 g2 =>
          inN _ (by simp [rho3]; omega))
    · set sx : ℤ := if 0 ≤ p 0 then 1 else -1
      set sz : ℤ := if 0 ≤ p 2 then 1 else -1
      have w1 := (apex_to_Z sz (sgn1 (p 2)).1).trans
        ((zzXZ sx sz (sgn1 (p 0)).1 (sgn1 (p 2)).1).1 (p 0).natAbs (by omega))
      have he1 : embXZ (sx * (p 0).natAbs) (sz * (↑(2 * k + 1) - (p 0).natAbs)) =
          Function.update p 1 0 := by
        have : ((2 * k + 1 : ℕ) : ℤ) - (p 0).natAbs = (p 2).natAbs := by omega
        rw [this, (sgn1 (p 0)).2, (sgn1 (p 2)).2]; ext i; fin_cases i <;> simp [embXZ, mk3]
      rw [he1] at w1
      exact w1.trans (by
        simpa using walkGrid_axis (S := P) p 1 0 (p 1) fun z g1 g2 =>
          inN _ (by simp [rho3]; omega))
    · set sy : ℤ := if 0 ≤ p 1 then 1 else -1
      set sz : ℤ := if 0 ≤ p 2 then 1 else -1
      have hbase : embXZ 0 (sz * (2 * k + 1)) = embYZ 0 (sz * (2 * k + 1)) := rfl
      have w1 := (apex_to_Z sz (sgn1 (p 2)).1).trans
        (hbase ▸ (zzYZ sy sz (sgn1 (p 1)).1 (sgn1 (p 2)).1).1 (p 1).natAbs (by omega))
      have he1 : embYZ (sy * (p 1).natAbs) (sz * (↑(2 * k + 1) - (p 1).natAbs)) =
          Function.update p 0 0 := by
        have : ((2 * k + 1 : ℕ) : ℤ) - (p 1).natAbs = (p 2).natAbs := by omega
        rw [this, (sgn1 (p 1)).2, (sgn1 (p 2)).2]; ext i; fin_cases i <;> simp [embYZ, mk3]
      rw [he1] at w1
      exact w1.trans (by
        simpa using walkGrid_axis (S := P) p 0 0 (p 0) fun z g1 g2 =>
          inN _ (by simp [rho3]; omega))
  · rcases mem_rhombicBridge.mp hpB with ⟨hz, hx, hy, hs⟩ | ⟨hy, hx, hz, hs⟩ | ⟨hx, hy, hz, hs⟩
    · set sx : ℤ := if 0 ≤ p 0 then 1 else -1
      set sy : ℤ := if 0 ≤ p 1 then 1 else -1
      refine (apex_to_Y sy (sgn1 (p 1)).1).trans ?_
      convert (zzXY sx sy (sgn1 (p 0)).1 (sgn1 (p 1)).1).2 (p 0).natAbs (by omega) (by omega)
        using 1
      have : ((2 * k + 2 : ℕ) : ℤ) - (p 0).natAbs = (p 1).natAbs := by omega
      dsimp only [embXY]; rw [this, (sgn1 (p 0)).2, (sgn1 (p 1)).2, ← hz]; exact (mk3_eq p).symm
    · set sx : ℤ := if 0 ≤ p 0 then 1 else -1
      set sz : ℤ := if 0 ≤ p 2 then 1 else -1
      refine (apex_to_Z sz (sgn1 (p 2)).1).trans ?_
      convert (zzXZ sx sz (sgn1 (p 0)).1 (sgn1 (p 2)).1).2 (p 0).natAbs (by omega) (by omega)
        using 1
      have : ((2 * k + 2 : ℕ) : ℤ) - (p 0).natAbs = (p 2).natAbs := by omega
      dsimp only [embXZ]; rw [this, (sgn1 (p 0)).2, (sgn1 (p 2)).2, ← hy]; exact (mk3_eq p).symm
    · set sy : ℤ := if 0 ≤ p 1 then 1 else -1
      set sz : ℤ := if 0 ≤ p 2 then 1 else -1
      refine (apex_to_Z sz (sgn1 (p 2)).1).trans ?_
      convert (zzYZ sy sz (sgn1 (p 1)).1 (sgn1 (p 2)).1).2 (p 1).natAbs (by omega) (by omega)
        using 1
      have : ((2 * k + 2 : ℕ) : ℤ) - (p 1).natAbs = (p 2).natAbs := by omega
      dsimp only [embYZ]; rw [this, (sgn1 (p 1)).2, (sgn1 (p 2)).2, ← hx]; exact (mk3_eq p).symm
private lemma rhombicCorona_touch (k : ℕ) :
    ∀ w ∈ rhombicCorona k, ∃ u ∈ rhombicBall (2 * k), AdjGrid u w := by
  intro w hw
  have hw0 : max ((w 0).natAbs + (w 1).natAbs) (max ((w 0).natAbs + (w 2).natAbs)
      ((w 1).natAbs + (w 2).natAbs)) = 2 * k + 1 := mem_rhombicCorona.mp hw
  set a := (w 0).natAbs; set b := (w 1).natAbs; set c := (w 2).natAbs
  have hle : a + b ≤ 2 * k + 1 ∧ a + c ≤ 2 * k + 1 ∧ b + c ≤ 2 * k + 1 ∧
      (a + b = 2 * k + 1 ∨ a + c = 2 * k + 1 ∨ b + c = 2 * k + 1) := by omega
  let mk3 : ℤ → ℤ → ℤ → Cell 3 := fun x y z i => match i with | 0 => x | 1 => y | 2 => z
  let sgn : ℤ → ℤ := fun z => if 0 < z then z - 1 else z + 1
  have dec : ∀ z : ℤ, z.natAbs ≠ 0 → (sgn z).natAbs + 1 = z.natAbs ∧ (sgn z - z).natAbs = 1 :=
    fun z hz => by dsimp only [sgn]; split_ifs <;> exact ⟨by omega, by omega⟩
  have rm : ∀ x y z : ℤ, x.natAbs + y.natAbs ≤ 2 * k → x.natAbs + z.natAbs ≤ 2 * k →
      y.natAbs + z.natAbs ≤ 2 * k → mk3 x y z ∈ rhombicBall (2 * k) := fun x y z g1 g2 g3 =>
    mem_rhombicBall.mpr (by dsimp only [rho3, mk3]; exact max_le g1 (max_le g2 g3))
  by_cases h0 : b ≤ a ∧ c ≤ a
  · rcases dec (w 0) (by change a ≠ 0; omega) with ⟨d1, d2⟩
    exact ⟨mk3 (sgn (w 0)) (w 1) (w 2), rm _ _ _ (by omega) (by omega) (by omega),
      adjGrid_iff.mpr ⟨0, d2, fun j hj => by fin_cases j <;> first | exact (hj rfl).elim | rfl⟩⟩
  · by_cases h1 : a ≤ b ∧ c ≤ b
    · rcases dec (w 1) (by change b ≠ 0; omega) with ⟨d1, d2⟩
      exact ⟨mk3 (w 0) (sgn (w 1)) (w 2), rm _ _ _ (by omega) (by omega) (by omega),
        adjGrid_iff.mpr ⟨1, d2, fun j hj => by fin_cases j <;> first | exact (hj rfl).elim | rfl⟩⟩
    · rcases dec (w 2) (by change c ≠ 0; omega) with ⟨d1, d2⟩
      exact ⟨mk3 (w 0) (w 1) (sgn (w 2)), rm _ _ _ (by omega) (by omega) (by omega),
        adjGrid_iff.mpr ⟨2, d2, fun j hj => by fin_cases j <;> first | exact (hj rfl).elim | rfl⟩⟩

private lemma rhombic_dodecahedron_spec (k : ℕ) (hk : 1 ≤ k) :
    let H := rhombicBall (2 * k)
    let N := rhombicCorona k
    let B := rhombicBridge k
    IsPolycube H ∧ IsPolycube (N ∪ B) ∧ IsCavity (N ∪ B) H ∧ Disjoint N B ∧
      (∀ u ∈ H, ∀ v : Cell 3, AdjGrid u v → v ∈ H ∨ v ∈ N) ∧
      (∀ w ∈ N, ∃ u ∈ H, AdjGrid u w) ∧
      H.card = 16 * k ^ 3 + 12 * k ^ 2 + 4 * k + 1 ∧
      N.card = 6 * (2 * k + 1) ^ 2 ∧
      B.card = 12 * (2 * k + 1) ∧
      (N ∪ B).card = 6 * (2 * k + 1) * (2 * k + 3) := by
  intro H N B
  rcases card_rhombicBall_pair k with ⟨hHc, hB1c⟩
  have hsub : H ⊆ rhombicBall (2 * k + 1) := fun p hp =>
    mem_rhombicBall.mpr ((mem_rhombicBall.mp hp).trans (by omega))
  have hNc : N.card = 6 * (2 * k + 1) ^ 2 := by
    change (rhombicBall (2 * k + 1) \ H).card = _
    have hle : H.card ≤ (rhombicBall (2 * k + 1)).card := card_le_card hsub
    rw [card_sdiff_of_subset hsub]; zify [hle]; rw [hB1c, hHc]; push_cast; ring1
  have hBc : B.card = 12 * (2 * k + 1) := card_rhombicBridge k
  have hdNB : Disjoint N B := disjoint_left.mpr fun p hN hB => by
    have h1 := mem_rhombicCorona.mp hN
    have h2 := (mem_filter.mp hB).2.1; omega
  have hdPH : Disjoint (N ∪ B) H := disjoint_right.mpr fun p hH hp => by
    have h0 := mem_rhombicBall.mp hH
    rcases mem_union.mp hp with hN | hB
    · have := mem_rhombicCorona.mp hN; omega
    · have := (mem_filter.mp hB).2.1; omega
  let mk3 : ℤ → ℤ → ℤ → Cell 3 := fun x y z i => match i with | 0 => x | 1 => y | 2 => z
  have hHpoly : IsPolycube H := by
    have h0 : mk3 0 0 0 ∈ H := mem_rhombicBall.mpr (by simp [rho3, mk3])
    refine ⟨⟨_, h0⟩, isGridConnected_of_root h0 fun p hp => ?_⟩
    have hr := mem_rhombicBall.mp hp
    let p1 := Function.update (mk3 0 0 0) 0 (p 0)
    let p2 := Function.update p1 1 (p 1)
    have hp_eq : Function.update p2 2 (p 2) = p := by ext i; fin_cases i <;> simp [p2, p1, mk3]
    have hr' : (p 0).natAbs + (p 1).natAbs ≤ 2 * k ∧ (p 0).natAbs + (p 2).natAbs ≤ 2 * k ∧
        (p 1).natAbs + (p 2).natAbs ≤ 2 * k := by
      simp only [rho3, max_le_iff] at hr; exact ⟨hr.1, hr.2.1, hr.2.2⟩
    have w1 := walkGrid_axis (S := H) (mk3 0 0 0) 0 0 (p 0) fun z g1 g2 =>
      mem_rhombicBall.mpr (by simp only [rho3, max_le_iff]; dsimp [mk3, Function.update]; omega)
    have w2 := walkGrid_axis (S := H) p1 1 0 (p 1) fun z g1 g2 =>
      mem_rhombicBall.mpr (by simp only [rho3, max_le_iff]; dsimp [p1, mk3, Function.update]; omega)
    have w3 := walkGrid_axis (S := H) p2 2 0 (p 2) fun z g1 g2 =>
      mem_rhombicBall.mpr (by
        simp only [rho3, max_le_iff]; dsimp [p2, p1, mk3, Function.update]; omega)
    have e0 : Function.update (mk3 0 0 0) 0 0 = mk3 0 0 0 := by ext i; fin_cases i <;> simp [mk3]
    have e1 : Function.update p1 1 0 = p1 := by ext i; fin_cases i <;> simp [p1, mk3]
    have e2 : Function.update p2 2 0 = p2 := by ext i; fin_cases i <;> simp [p2, p1, mk3]
    rw [e0] at w1; rw [e1] at w2; rw [e2, hp_eq] at w3; exact (w1.trans w2).trans w3
  have hH_step : ∀ u ∈ H, ∀ v : Cell 3, AdjGrid u v → v ∈ H ∨ v ∈ N := by
    intro u hu v huv
    by_cases hv : v ∈ H
    · exact Or.inl hv
    · right; rw [mem_rhombicCorona]
      have hu' := mem_rhombicBall.mp hu
      rcases adjGrid_iff.mp huv with ⟨i, hi, hrest⟩
      simp only [rho3, max_le_iff] at hu'
      have hle : rho3 v ≤ 2 * k + 1 := by
        simp only [rho3, max_le_iff]
        have dj : ∀ j : Fin 3, (v j).natAbs ≤ (u j).natAbs + if j = i then 1 else 0 := fun j => by
          by_cases e : j = i
          · subst e; rw [if_pos rfl]; omega
          · rw [if_neg e, hrest j e]; omega
        have d0 := dj 0; have d1 := dj 1; have d2 := dj 2
        fin_cases i <;> exact ⟨by dsimp at d0 d1; omega,
          by dsimp at d0 d2; omega, by dsimp at d1 d2; omega⟩
      have hgt : ¬ rho3 v ≤ 2 * k := fun h => hv (mem_rhombicBall.mpr h)
      exact le_antisymm hle (by omega)
  have hN_touch : ∀ w ∈ N, ∃ u ∈ H, AdjGrid u w := rhombicCorona_touch k
  let P := N ∪ B
  have hPpoly : IsPolycube P := rhombic_dodecahedron_polycube k hk
  have hCav : IsCavity P H := ⟨hdPH, hHpoly, fun u hu v huv =>
    (hH_step u hu v huv).imp_right fun h => mem_union_left B h⟩
  have hPc : P.card = 6 * (2 * k + 1) * (2 * k + 3) := by
    rw [card_union_of_disjoint hdNB, hNc, hBc]; ring1
  exact ⟨hHpoly, hPpoly, hCav, hdNB, hH_step, hN_touch, hHc, hNc, hBc, hPc⟩

/-- **Main Theorem 5c (Three-Dimensional Rhombic-Dodecahedron Sub-Surface-Area Theorem, cf. OEIS
A399136)**: for every `k ≥ 1`, there exists a `3`-dimensional polycube of size
`6 * (2 * k + 1) * (2 * k + 3)` enclosing a cavity of size `16 * k³ + 12 * k² + 4 * k + 1`. For
every `k ≥ 3` (starting at cavity size `553` enclosed by `378 < 6 * 553 ^ (2 / 3)` cells), this
lies strictly below the cubic isoperimetric surface-area barrier `6 * n ^ (2 / 3)`, and the
normalized ratio converges as `k → ∞` to `3 * 2 ^ (1 / 3) ≈ 3.7798 < 4 < 6`. -/
theorem polycube_dim3_rhombic_dodecahedron :
    (∀ k : ℕ, 1 ≤ k →
      6 * (2 * k + 1) * (2 * k + 3) ∈ polycubeCavitySizes 3 (16 * k ^ 3 + 12 * k ^ 2 + 4 * k + 1)) ∧
      (∀ k : ℕ, 3 ≤ k →
        ((6 * (2 * k + 1) * (2 * k + 3) : ℕ) : ℝ) <
          6 * ((16 * k ^ 3 + 12 * k ^ 2 + 4 * k + 1 : ℕ) : ℝ) ^ ((2 : ℝ) / 3)) ∧
      3 * (2 : ℝ) ^ ((1 : ℝ) / 3) < 4 ∧
      Filter.Tendsto
        (fun k : ℕ => ((6 * (2 * k + 1) * (2 * k + 3) : ℕ) : ℝ) /
          ((16 * k ^ 3 + 12 * k ^ 2 + 4 * k + 1 : ℕ) : ℝ) ^ ((2 : ℝ) / 3))
        Filter.atTop (nhds (3 * (2 : ℝ) ^ ((1 : ℝ) / 3))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k hk
    rcases rhombic_dodecahedron_spec k hk with ⟨_, hP, hC, _, _, _, hHc, _, _, hPc⟩
    exact ⟨_, _, hP, hC, hHc, hPc⟩
  · intro k hk
    set P : ℝ := ((6 * (2 * k + 1) * (2 * k + 3) : ℕ) : ℝ)
    set V : ℝ := ((16 * k ^ 3 + 12 * k ^ 2 + 4 * k + 1 : ℕ) : ℝ)
    have hVpos : 0 < V := by positivity
    suffices P ^ 3 < (6 * V ^ ((2 : ℝ) / 3)) ^ 3 from
      lt_of_pow_lt_pow_left₀ 3 (by positivity) this
    rw [mul_pow, ← Real.rpow_natCast (V ^ _) 3, ← Real.rpow_mul hVpos.le,
      show (2 : ℝ) / 3 * ((3 : ℕ) : ℝ) = 2 by norm_num, Real.rpow_two]
    have hpoly : (6 * (2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 3)) ^ 3 <
        6 ^ 3 * (16 * (k : ℝ) ^ 3 + 12 * (k : ℝ) ^ 2 + 4 * (k : ℝ) + 1) ^ 2 := by
      obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 3 := ⟨k - 3, by omega⟩
      have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      push_cast
      have hdiff : 6 ^ 3 * (16 * ((m : ℝ) + 3) ^ 3 + 12 * ((m : ℝ) + 3) ^ 2 +
            4 * ((m : ℝ) + 3) + 1) ^ 2 -
          (6 * (2 * ((m : ℝ) + 3) + 1) * (2 * ((m : ℝ) + 3) + 3)) ^ 3 =
          41472 * (m : ℝ) ^ 6 +
            746496 * (m : ℝ) ^ 5 +
            5460480 * (m : ℝ) ^ 4 +
            20528640 * (m : ℝ) ^ 3 +
            40918176 * (m : ℝ) ^ 2 +
            39057984 * (m : ℝ) ^ 1 +
            12044592 := by ring1
      have hpos : (0 : ℝ) < 41472 * (m : ℝ) ^ 6 +
            746496 * (m : ℝ) ^ 5 +
            5460480 * (m : ℝ) ^ 4 +
            20528640 * (m : ℝ) ^ 3 +
            40918176 * (m : ℝ) ^ 2 +
            39057984 * (m : ℝ) ^ 1 +
            12044592 := by positivity
      linarith
    simpa [P, V] using hpoly
  · have hcube : (3 * (2 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 < (4 : ℝ) ^ 3 := by
      rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ ((1 : ℝ) / 3)) 3,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        show (1 : ℝ) / 3 * ((3 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]; norm_num
    exact lt_of_pow_lt_pow_left₀ 3 (by norm_num) hcube
  · have inv_tend : Filter.Tendsto (fun k : ℕ => (k : ℝ)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    let num : ℕ → ℝ := fun k => 24 + 48 * (k : ℝ)⁻¹ + 18 * ((k : ℝ)⁻¹) ^ 2
    let den : ℕ → ℝ := fun k =>
      (16 + 12 * (k : ℝ)⁻¹ + 4 * ((k : ℝ)⁻¹) ^ 2 + ((k : ℝ)⁻¹) ^ 3) ^ ((2 : ℝ) / 3)
    have hnum : Filter.Tendsto num Filter.atTop (nhds 24) := by
      have : (24 : ℝ) = 24 + 48 * 0 + 18 * 0 ^ 2 := by norm_num
      rw [this]
      exact ((tendsto_const_nhds.add (inv_tend.const_mul 48)).add
        ((inv_tend.pow 2).const_mul 18))
    have hden_in : Filter.Tendsto
        (fun k : ℕ => 16 + 12 * (k : ℝ)⁻¹ + 4 * ((k : ℝ)⁻¹) ^ 2 + ((k : ℝ)⁻¹) ^ 3)
        Filter.atTop (nhds 16) := by
      simpa using (((tendsto_const_nhds.add (inv_tend.const_mul 12)).add
        ((inv_tend.pow 2).const_mul 4)).add (inv_tend.pow 3))
    have hden : Filter.Tendsto den Filter.atTop (nhds ((16 : ℝ) ^ ((2 : ℝ) / 3))) :=
      (Real.continuousAt_rpow_const _ _ (Or.inl (by norm_num))).tendsto.comp hden_in
    have hlim_eq : (24 : ℝ) / (16 : ℝ) ^ ((2 : ℝ) / 3) = 3 * (2 : ℝ) ^ ((1 : ℝ) / 3) := by
      have h16 : (16 : ℝ) ^ ((2 : ℝ) / 3) = 4 * (2 : ℝ) ^ ((2 : ℝ) / 3) := by
        rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num),
          show (4 : ℝ) * (2 / 3) = (2 : ℝ) + 2 / 3 by norm_num,
          Real.rpow_add (by norm_num)]; norm_num
      rw [h16, div_eq_iff (by positivity)]; symm
      calc 3 * (2 : ℝ) ^ ((1 : ℝ) / 3) * (4 * (2 : ℝ) ^ ((2 : ℝ) / 3))
          = 12 * ((2 : ℝ) ^ ((1 : ℝ) / 3) * (2 : ℝ) ^ ((2 : ℝ) / 3)) := by ring1
        _ = 12 * (2 : ℝ) ^ ((1 : ℝ) / 3 + 2 / 3) := by rw [← Real.rpow_add (by norm_num)]
        _ = 24 := by norm_num
    have hquot : Filter.Tendsto (fun k => num k / den k) Filter.atTop
        (nhds (3 * (2 : ℝ) ^ ((1 : ℝ) / 3))) := by
      rw [← hlim_eq]; exact hnum.div hden (by positivity)
    refine hquot.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    have hk0 : (0 : ℝ) < k := by positivity
    have hkn : (num k) * (k : ℝ) ^ 2 = ((6 * (2 * k + 1) * (2 * k + 3) : ℕ) : ℝ) := by
      dsimp [num]; push_cast; field_simp; ring1
    have hkd : (den k) * (k : ℝ) ^ 2 =
        ((16 * k ^ 3 + 12 * k ^ 2 + 4 * k + 1 : ℕ) : ℝ) ^ ((2 : ℝ) / 3) := by
      have hk2 : (k : ℝ) ^ 2 = ((k : ℝ) ^ 3) ^ ((2 : ℝ) / 3) := by
        rw [← Real.rpow_natCast (k : ℝ) 3, ← Real.rpow_mul hk0.le,
          show ((3 : ℕ) : ℝ) * ((2 : ℝ) / 3) = 2 by norm_num, Real.rpow_two]
      rw [hk2]; dsimp [den]; rw [← Real.mul_rpow (by positivity) (by positivity)]
      congr 1; push_cast; field_simp
    rw [← hkn, ← hkd, mul_div_mul_right _ _ (by positivity)]

private lemma polycubeCavitySizes_prism {d n m : ℕ} (hd : 1 ≤ d) {L : ℕ} (hL : 1 ≤ L)
    (hm : m ∈ polycubeCavitySizes d n) :
    m * L + 2 * n + 2 ∈ polycubeCavitySizes (d + 1) (n * L) := by
  rcases hm with ⟨P, H, hP, hCav, hcP, hcH⟩
  let i0 : Fin d := ⟨0, hd⟩
  let hmax := (H.image fun u => u i0).max' (hCav.2.1.1.image fun u => u i0)
  obtain ⟨h₁, hh₁, hh₁e⟩ := mem_image.mp
    (max'_mem (H.image fun u => u i0) (hCav.2.1.1.image fun u => u i0))
  let p₀ : Cell d := Function.update h₁ i0 (h₁ i0 + 1)
  have hp₀_notH : p₀ ∉ H := fun hp => by
    have := Finset.le_max' (H.image fun u => u i0) (p₀ i0) (mem_image_of_mem _ hp)
    have he : h₁ i0 = hmax := hh₁e; change p₀ i0 ≤ hmax at this; rw [← he] at this
    simp only [p₀, Function.update_self] at this; omega
  have hadj_hp : AdjGrid h₁ p₀ := adjGrid_iff.mpr
    ⟨i0, by simp [p₀], fun j hj => by simp [p₀, hj]⟩
  have hp₀ : p₀ ∈ P := (hCav.2.2 h₁ hh₁ p₀ hadj_hp).resolve_left hp₀_notH
  let join : Cell d × ℤ → Cell (d + 1) := fun uz => Fin.snoc uz.1 uz.2
  have hinj : Function.Injective join := fun ⟨u₁, z₁⟩ ⟨u₂, z₂⟩ h =>
    Prod.ext (funext fun j => by simpa [join, Fin.snoc_castSucc] using congrFun h j.castSucc)
      (by simpa [join, Fin.snoc_last] using congrFun h (Fin.last d))
  have adjL : ∀ {u v : Cell d} (z : ℤ), AdjGrid u v → AdjGrid (join (u, z)) (join (v, z)) := by
    intro u v z huv; rcases adjGrid_iff.mp huv with ⟨j, hj, hrest⟩
    exact adjGrid_iff.mpr ⟨j.castSucc, by simpa [join, Fin.snoc_castSucc] using hj, fun r hr => by
      refine Fin.lastCases (fun _ => by simp [join]) (fun t hrt => ?_) r hr
      simpa [join, Fin.snoc_castSucc] using hrest t fun e => hrt (e ▸ rfl)⟩
  have adjR : ∀ (u : Cell d) (z₁ z₂ : ℤ), (z₁ - z₂).natAbs = 1 →
      AdjGrid (join (u, z₁)) (join (u, z₂)) := fun u z₁ z₂ hz =>
    adjGrid_iff.mpr ⟨Fin.last d, by simpa [join, Fin.snoc_last] using hz, fun r hr => by
      rcases Fin.eq_castSucc_or_eq_last r with ⟨t, rfl⟩ | rfl
      · dsimp only [join]; rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
      · exact absurd rfl hr⟩
  let slab : Finset (Cell d) → Finset ℤ → Finset (Cell (d + 1)) := fun A I => (A ×ˢ I).image join
  have cslab : ∀ A I, (slab A I).card = A.card * I.card := fun A I => by
    rw [card_image_of_injective _ hinj, card_product]
  have mslab : ∀ A I q, q ∈ slab A I ↔ Fin.init q ∈ A ∧ q (Fin.last d) ∈ I := fun A I q => by
    simp only [slab, mem_image, mem_product, Prod.exists]
    exact ⟨fun ⟨u, z, ⟨hu, hz⟩, he⟩ => by rw [← he]; simp [join, hu, hz],
      fun ⟨hu, hz⟩ => ⟨_, _, ⟨hu, hz⟩, Fin.snoc_init_self q⟩⟩
  let I := Ico (0 : ℤ) L
  have h0I : (0 : ℤ) ∈ I := mem_Ico.mpr ⟨le_rfl, by omega⟩
  have hIc : I.card = L := by simp [I, Int.card_Ico]
  let H' := slab H I
  let Ps := slab P I
  let Pb := slab H {(-1 : ℤ)}
  let Pt := slab H {(L : ℤ)}
  let Pl : Finset (Cell (d + 1)) := {join (p₀, -1), join (p₀, L)}
  let P' := (Ps ∪ Pl) ∪ (Pb ∪ Pt)
  have hPH : ∀ u ∈ P, u ∉ H := fun u hu hh => disjoint_left.mp hCav.1 hu hh
  have d_sl : Disjoint Ps Pl := disjoint_right.mpr fun q hq hs => by
    have hI := ((mslab P I q).mp hs).2
    simp only [Pl, mem_insert, mem_singleton] at hq
    rcases hq with rfl | rfl <;> simp [join, I] at hI
  have d_bt : Disjoint Pb Pt := disjoint_left.mpr fun q h1 h2 => by
    have a := ((mslab _ _ q).mp h1).2; have b := ((mslab _ _ q).mp h2).2; simp at a b; omega
  have d_all : Disjoint (Ps ∪ Pl) (Pb ∪ Pt) := disjoint_left.mpr fun q h1 h2 => by
    have hH : Fin.init q ∈ H := by
      rcases mem_union.mp h2 with h | h <;> exact ((mslab _ _ q).mp h).1
    rcases mem_union.mp h1 with hs | hl
    · exact hPH _ ((mslab P I q).mp hs).1 hH
    · simp only [Pl, mem_insert, mem_singleton] at hl
      rcases hl with rfl | rfl <;> exact hp₀_notH (by simpa [join] using hH)
  have d_PH : Disjoint P' H' := disjoint_right.mpr fun q hq hp => by
    rcases (mslab H I q).mp hq with ⟨hqH, hqI⟩
    rcases mem_union.mp hp with h1 | h2
    · rcases mem_union.mp h1 with hs | hl
      · exact hPH _ ((mslab P I q).mp hs).1 hqH
      · simp only [Pl, mem_insert, mem_singleton] at hl
        rcases hl with rfl | rfl <;> exact hp₀_notH (by simpa [join] using hqH)
    · rcases mem_union.mp h2 with hb | ht
      · have := ((mslab _ _ q).mp hb).2; simp [I] at this hqI; omega
      · have := ((mslab _ _ q).mp ht).2; simp [I] at this hqI; omega
  have liftA : ∀ {A : Finset (Cell d)} {S : Finset (Cell (d + 1))} (z : ℤ),
      (∀ u ∈ A, join (u, z) ∈ S) → IsGridConnected A → ∀ u ∈ A, ∀ v ∈ A,
      WalkG S
        (join (u, z)) (join (v, z)) := fun z hsub hconn u hu v hv =>
    by have h := hconn u hu v hv; clear hu hv
       induction h with
       | refl => exact .refl
       | tail _ hs ih => exact ih.tail ⟨hsub _ hs.1, hsub _ hs.2.1, adjL z hs.2.2⟩
  have liftZ : ∀ {S : Finset (Cell (d + 1))} (u : Cell d) (k : ℕ),
      (∀ z : ℤ, 0 ≤ z → z ≤ k → join (u, z) ∈ S) →
      WalkG S
        (join (u, 0)) (join (u, k)) := by
    intro S u k; induction k with
    | zero => intro _; exact .refl
    | succ k ih =>
      intro hsub
      exact (ih fun z h1 h2 => hsub z h1 (by omega)).tail
        ⟨hsub k (by omega) (by omega), hsub ((k + 1 : ℕ) : ℤ) (by omega) (by omega),
          adjR u _ _ (by omega)⟩
  have slab_poly : ∀ {A : Finset (Cell d)} (a : Cell d), a ∈ A → IsGridConnected A →
      IsPolycube (slab A I) := fun {A} a ha hconn => by
    have hr : join (a, 0) ∈ slab A I :=
      mem_image_of_mem _ (mem_product.mpr ⟨ha, h0I⟩)
    have toR : ∀ q ∈ slab A I, Relation.ReflTransGen
        (fun u v => u ∈ slab A I ∧ v ∈ slab A I ∧ AdjGrid u v) (join (a, 0)) q := fun q hq => by
      rcases (mslab A I q).mp hq with ⟨hu, hz⟩; rw [mem_Ico] at hz
      have h1 := liftA (S := slab A I) 0
        (fun w hw => mem_image_of_mem _ (mem_product.mpr ⟨hw, h0I⟩)) hconn a ha _ hu
      have h2 := liftZ (S := slab A I) (Fin.init q) (q (Fin.last d)).toNat fun z hz1 hz2 =>
        mem_image_of_mem _ (mem_product.mpr ⟨hu, mem_Ico.mpr ⟨hz1, by omega⟩⟩)
      rw [Int.toNat_of_nonneg hz.1] at h2
      simpa [join, Fin.snoc_init_self] using h1.trans h2
    exact ⟨⟨_, hr⟩, fun x hx y hy =>
      (rtg_symm (fun _ _ h => ⟨h.2.1, h.1, adjGrid_symm h.2.2⟩) (toR x hx)).trans (toR y hy)⟩
  have hP'_poly : IsPolycube P' := by
    have inPs : ∀ q ∈ Ps, q ∈ P' := fun q h => mem_union_left _ (mem_union_left _ h)
    have hr0 : join (p₀, 0) ∈ Ps := mem_image_of_mem _ (mem_product.mpr ⟨hp₀, h0I⟩)
    have psConn := (slab_poly p₀ hp₀ hP.2).2
    have hbm : join (p₀, -1) ∈ P' :=
      mem_union_left _ (mem_union_right _ (by simp [Pl]))
    have htp : join (p₀, L) ∈ P' :=
      mem_union_left _ (mem_union_right _ (by simp [Pl]))
    have wbm : WalkG P'
        (join (p₀, 0)) (join (p₀, -1)) := .single ⟨inPs _ hr0, hbm, adjR p₀ _ _ (by simp)⟩
    have htopPs : join (p₀, (L : ℤ) - 1) ∈ Ps := mem_image_of_mem _
      (mem_product.mpr ⟨hp₀, mem_Ico.mpr ⟨by omega, by omega⟩⟩)
    have wtp : WalkG P'
        (join (p₀, 0)) (join (p₀, L)) :=
      (rtg_mono (fun _ _ h => ⟨inPs _ h.1, inPs _ h.2.1, h.2.2⟩) (psConn _ hr0 _ htopPs)).tail
        ⟨inPs _ htopPs, htp, adjR p₀ _ _ (by omega)⟩
    have inPb : ∀ u ∈ H, join (u, -1) ∈ P' := fun u hu => mem_union_right _
      (mem_union_left _ (mem_image_of_mem _ (by simp [hu])))
    have inPt : ∀ u ∈ H, join (u, L) ∈ P' := fun u hu => mem_union_right _
      (mem_union_right _ (mem_image_of_mem _ (by simp [hu])))
    have toR : ∀ q ∈ P', Relation.ReflTransGen
        (fun a b => a ∈ P' ∧ b ∈ P' ∧ AdjGrid a b) (join (p₀, 0)) q := fun q hq => by
      rcases mem_union.mp hq with h1 | h2
      · rcases mem_union.mp h1 with hs | hl
        · exact rtg_mono (fun _ _ h => ⟨inPs _ h.1, inPs _ h.2.1, h.2.2⟩) (psConn _ hr0 q hs)
        · simp only [Pl, mem_insert, mem_singleton] at hl
          rcases hl with rfl | rfl
          · exact wbm
          · exact wtp
      · rcases mem_union.mp h2 with hb | ht
        · rcases (mslab H {(-1 : ℤ)} q).mp hb with ⟨hu, hz⟩
          have hw := (wbm.tail ⟨hbm, inPb h₁ hh₁, adjL (-1) (adjGrid_symm hadj_hp)⟩).trans
            (liftA (-1) inPb hCav.2.1.2 h₁ hh₁ _ hu)
          have hqe : join (Fin.init q, -1) = q := by
            rw [← mem_singleton.mp hz]; exact Fin.snoc_init_self q
          rwa [hqe] at hw
        · rcases (mslab H {(L : ℤ)} q).mp ht with ⟨hu, hz⟩
          have hw := (wtp.tail ⟨htp, inPt h₁ hh₁, adjL L (adjGrid_symm hadj_hp)⟩).trans
            (liftA L inPt hCav.2.1.2 h₁ hh₁ _ hu)
          have hqe : join (Fin.init q, L) = q := by
            rw [← mem_singleton.mp hz]; exact Fin.snoc_init_self q
          rwa [hqe] at hw
    exact ⟨⟨_, inPs _ hr0⟩, fun x hx y hy =>
      (rtg_symm (fun _ _ h => ⟨h.2.1, h.1, adjGrid_symm h.2.2⟩) (toR x hx)).trans (toR y hy)⟩
  have hCav' : IsCavity P' H' := ⟨d_PH, slab_poly h₁ hh₁ hCav.2.1.2, fun u hu v huv => by
    rcases (mslab H I u).mp hu with ⟨huH, huI⟩
    rcases adjGrid_iff.mp huv with ⟨r, hr, hrest⟩
    rcases (Fin.eq_castSucc_or_eq_last r).symm with hrl | ⟨j, hrj⟩
    · subst hrl
      have hinit : Fin.init v = Fin.init u :=
        funext fun j => (hrest j.castSucc (Fin.castSucc_ne_last j)).symm
      rw [mem_Ico] at huI
      by_cases hvI : v (Fin.last d) ∈ I
      · exact Or.inl ((mslab H I v).mpr ⟨hinit ▸ huH, hvI⟩)
      · rcases (show v (Fin.last d) = -1 ∨ v (Fin.last d) = L by
          simp only [I, mem_Ico] at hvI; omega) with h1 | h2
        · exact Or.inr (mem_union_right _ (mem_union_left _
            ((mslab H {(-1 : ℤ)} v).mpr ⟨hinit ▸ huH, mem_singleton.mpr h1⟩)))
        · exact Or.inr (mem_union_right _ (mem_union_right _
            ((mslab H {(L : ℤ)} v).mpr ⟨hinit ▸ huH, mem_singleton.mpr h2⟩)))
    · subst hrj
      have hlast : v (Fin.last d) = u (Fin.last d) :=
        (hrest (Fin.last d) (Fin.castSucc_ne_last j).symm).symm
      have hadj_i : AdjGrid (Fin.init u) (Fin.init v) := adjGrid_iff.mpr
        ⟨j, hr, fun t ht => hrest t.castSucc fun e => ht (Fin.castSucc_inj.mp e)⟩
      rcases hCav.2.2 _ huH _ hadj_i with hvH | hvP
      · exact Or.inl ((mslab H I v).mpr ⟨hvH, hlast ▸ huI⟩)
      · exact Or.inr (mem_union_left _ (mem_union_left _
          ((mslab P I v).mpr ⟨hvP, hlast ▸ huI⟩)))⟩
  have hPlc : Pl.card = 2 := card_pair fun e => by have := (Prod.mk.inj (hinj e)).2; omega
  have hP'c : P'.card = m * L + 2 * n + 2 := by
    rw [card_union_of_disjoint d_all, card_union_of_disjoint d_sl,
      card_union_of_disjoint d_bt, cslab, cslab, cslab, hPlc, hIc, hcP, hcH,
      card_singleton, card_singleton]; ring1
  exact ⟨P', H', hP'_poly, hCav', by dsimp only [H']; rw [cslab, hcP, hIc], hP'c⟩

/-- **Main Theorem 5d (Sharp Dimensional Phase Transition Between `d = 2` and All `d ≥ 3`)**:
- In dimension `d = 2`, every polycube of size `m` admitting a cavity of size `n ≥ 1` obeys the
  strict super-surface lower bound `4 * n ^ (1 / 2) + 3 ≤ m` (matching `2 * d * n ^ ((d - 1) / d)`
  with `2 * d = 4`).
- In **every** dimension `d ≥ 3`, lifting the stitched `3`-dimensional rhombic dodecahedron to the
  prism `H_k × [0, L_k) ^ (d - 3)` (`L_k = ⌈|H_k| ^ (1 / 3)⌉₊`) produces a strictly increasing
  sequence of cavity sizes `N_k` and enclosing polycube sizes `M_k ∈ polycubeCavitySizes d (N_k)`
  whose normalized ratio `M_k / N_k ^ ((d - 1) / d)` converges to
  `2 * d - 6 + 3 * 2 ^ (1 / 3) < 2 * d - 2`, strictly breaking the hypercubic isoperimetric
  surface-area barrier `2 * d * n ^ ((d - 1) / d)` by more than `2` in every dimension `d ≥ 3`. -/
theorem polycube_dimensional_phase_transition :
    (∀ n m : ℕ, 1 ≤ n → m ∈ polycubeCavitySizes 2 n →
      4 * (n : ℝ) ^ ((1 : ℝ) / 2) + 3 ≤ (m : ℝ)) ∧
      ∀ d : ℕ, 3 ≤ d →
        2 * (d : ℝ) - 6 + 3 * (2 : ℝ) ^ ((1 : ℝ) / 3) < 2 * (d : ℝ) - 2 ∧
          ∃ N M : ℕ → ℕ, StrictMono N ∧
            (∀ k : ℕ, M (k + 1) ∈ polycubeCavitySizes d (N (k + 1))) ∧
            Filter.Tendsto
              (fun k : ℕ => (M k : ℝ) / (N k : ℝ) ^ (((d - 1 : ℕ) : ℝ) / (d : ℝ)))
              Filter.atTop (nhds (2 * (d : ℝ) - 6 + 3 * (2 : ℝ) ^ ((1 : ℝ) / 3))) := by
  refine ⟨?_, ?_⟩
  · intro n m hn hm
    rw [polycubeCavitySizes_two_eq] at hm; have hle := (oeis_a283056 n hn).2 hm
    have hr : (2 * (⌈2 * Real.sqrt (n : ℝ)⌉₊ : ℝ)) + 3 ≤ (m : ℝ) := by exact_mod_cast hle
    have hc : 2 * Real.sqrt (n : ℝ) ≤ (⌈2 * Real.sqrt (n : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
    rw [← Real.sqrt_eq_rpow]; linarith
  · have h3lt4 := polycube_dim3_rhombic_dodecahedron.2.2.1
    let V : ℕ → ℕ := fun k => 16 * k ^ 3 + 12 * k ^ 2 + 4 * k + 1
    let L : ℕ → ℕ := fun k => ⌈(V k : ℝ) ^ ((1 : ℝ) / 3)⌉₊
    have hV_pos : ∀ k, 1 ≤ V k := fun k => by dsimp only [V]; omega
    have hL_pos : ∀ k, 1 ≤ L k := fun k => Nat.one_le_iff_ne_zero.mpr fun h => by
      have : (0 : ℝ) < (V k : ℝ) ^ ((1 : ℝ) / 3) :=
        Real.rpow_pos_of_pos (by exact_mod_cast hV_pos k) _
      have := Nat.ceil_eq_zero.mp h; linarith
    have hV_mono : StrictMono V := fun a b hab => by
      dsimp only [V]; have := Nat.pow_lt_pow_left hab (n := 3) (by omega)
      have := Nat.pow_le_pow_left hab.le 2; omega
    have hL_mono : Monotone L := fun a b hab => Nat.ceil_mono
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hV_mono.monotone hab) (by positivity))
    have hV_inf : Filter.Tendsto (fun k : ℕ => (V k : ℝ)) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_mono (fun k => by exact_mod_cast (show k ≤ V k by dsimp [V]; omega))
        tendsto_natCast_atTop_atTop
    have hVL_lim : Filter.Tendsto (fun k : ℕ => (V k : ℝ) / (L k : ℝ) ^ 3)
        Filter.atTop (nhds 1) := by
      have hV13 : Filter.Tendsto (fun k : ℕ => (V k : ℝ) ^ ((1 : ℝ) / 3))
          Filter.atTop Filter.atTop := (tendsto_rpow_atTop (by norm_num)).comp hV_inf
      have hLV : Filter.Tendsto (fun k : ℕ => (L k : ℝ) / (V k : ℝ) ^ ((1 : ℝ) / 3))
          Filter.atTop (nhds 1) := by
        have hup : Filter.Tendsto (fun k : ℕ => 1 + ((V k : ℝ) ^ ((1 : ℝ) / 3))⁻¹)
            Filter.atTop (nhds 1) := by
          simpa using tendsto_const_nhds.add hV13.inv_tendsto_atTop
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
          (Filter.Eventually.of_forall fun k => ?_) (Filter.Eventually.of_forall fun k => ?_)
        · exact (one_le_div (Real.rpow_pos_of_pos (by exact_mod_cast hV_pos k) _)).mpr
            (Nat.le_ceil _)
        · have hp : (0 : ℝ) < (V k : ℝ) ^ ((1 : ℝ) / 3) :=
            Real.rpow_pos_of_pos (by exact_mod_cast hV_pos k) _
          rw [div_le_iff₀ hp, add_mul, one_mul, inv_mul_cancel₀ hp.ne']
          exact (Nat.ceil_lt_add_one hp.le).le
      have hpow : Filter.Tendsto (fun k : ℕ => (((L k : ℝ) / (V k : ℝ) ^ ((1 : ℝ) / 3)) ^ 3)⁻¹)
          Filter.atTop (nhds 1) := by simpa using (hLV.pow 3).inv₀ (by norm_num)
      refine hpow.congr fun k => ?_
      have hVp : (0 : ℝ) ≤ V k := by positivity
      rw [div_pow, inv_div, ← Real.rpow_natCast ((V k : ℝ) ^ ((1 : ℝ) / 3)) 3, ← Real.rpow_mul hVp]
      norm_num
    have main_ind : ∀ t : ℕ,
        ∃ N M : ℕ → ℕ, StrictMono N ∧ (∀ k, 1 ≤ N k) ∧
          (∀ k : ℕ, M (k + 1) ∈ polycubeCavitySizes (t + 3) (N (k + 1))) ∧
          Filter.Tendsto (fun k : ℕ => (N k : ℝ) / (L k : ℝ) ^ (t + 3)) Filter.atTop (nhds 1) ∧
          Filter.Tendsto (fun k : ℕ =>
            (M k : ℝ) / (N k : ℝ) ^ (((t + 3 - 1 : ℕ) : ℝ) / ((t + 3 : ℕ) : ℝ)))
            Filter.atTop (nhds (2 * ((t + 3 : ℕ) : ℝ) - 6 + 3 * (2 : ℝ) ^ ((1 : ℝ) / 3))) := by
      intro t; induction t with
      | zero =>
        refine ⟨V, fun k => 6 * (2 * k + 1) * (2 * k + 3), hV_mono, hV_pos,
          fun k => polycube_dim3_rhombic_dodecahedron.1 (k + 1) (by omega), hVL_lim, ?_⟩
        rw [show 2 * ((0 + 3 : ℕ) : ℝ) - 6 + 3 * (2 : ℝ) ^ ((1 : ℝ) / 3) =
            3 * (2 : ℝ) ^ ((1 : ℝ) / 3) by norm_num]
        exact polycube_dim3_rhombic_dodecahedron.2.2.2.congr fun k => by dsimp only [V]; norm_num
      | succ t ih =>
        set d := t + 3; have hd3 : 3 ≤ d := by omega
        rcases ih with ⟨N, M, hNm, hNp, hmem, hNL, hML⟩
        refine ⟨fun k => N k * L k, fun k => M k * L k + 2 * N k + 2,
          fun a b hab => Nat.mul_lt_mul_of_lt_of_le (hNm hab) (hL_mono hab.le) (hL_pos b),
          fun k => Nat.mul_pos (hNp k) (hL_pos k),
          fun k => polycubeCavitySizes_prism (d := d) (by omega) (hL_pos (k + 1)) (hmem k),
          hNL.congr (fun k => by
            have hLp : (L k : ℝ) ≠ 0 := by exact_mod_cast (show L k ≠ 0 by have := hL_pos k; omega)
            change (N k : ℝ) / (L k : ℝ) ^ d = ((N k * L k : ℕ) : ℝ) / (L k : ℝ) ^ (t + 1 + 3)
            rw [show t + 1 + 3 = d + 1 by omega]
            rw [Nat.cast_mul, pow_succ (L k : ℝ) d,
              mul_div_mul_right (N k : ℝ) ((L k : ℝ) ^ d) hLp]),
          ?_⟩
        set c := 2 * ((d : ℕ) : ℝ) - 6 + 3 * (2 : ℝ) ^ ((1 : ℝ) / 3)
        set β₁ : ℝ := 1 / ((d : ℝ) * ((d : ℝ) + 1))
        set β₂ : ℝ := 1 / ((d : ℝ) + 1)
        set α' : ℝ := (d : ℝ) / ((d : ℝ) + 1)
        have hni : Filter.Tendsto (fun k : ℕ => ((N k : ℝ) / (L k : ℝ) ^ d)⁻¹)
            Filter.atTop (nhds 1) := by simpa using hNL.inv₀ one_ne_zero
        have ht1 : Filter.Tendsto (fun k : ℕ =>
            ((M k : ℝ) / (N k : ℝ) ^ (((d - 1 : ℕ) : ℝ) / (d : ℝ))) *
              (((N k : ℝ) / (L k : ℝ) ^ d)⁻¹) ^ β₁) Filter.atTop (nhds (c * 1)) :=
          hML.mul (by simpa [Function.comp_def] using ((Real.continuousAt_rpow_const _ _ (Or.inl
            one_ne_zero)).tendsto.comp hni))
        have ht2 : Filter.Tendsto (fun k : ℕ => 2 * ((N k : ℝ) / (L k : ℝ) ^ d) ^ β₂)
            Filter.atTop (nhds (2 * 1)) :=
          tendsto_const_nhds.mul (by simpa [Function.comp_def] using
            ((Real.continuousAt_rpow_const _ _ (Or.inl
            one_ne_zero)).tendsto.comp hNL))
        have hNL_inf : Filter.Tendsto (fun k : ℕ => ((N k * L k : ℕ) : ℝ))
            Filter.atTop Filter.atTop :=
          Filter.tendsto_atTop_mono (fun k => by
            exact_mod_cast le_trans (hNm.id_le k) (Nat.le_mul_of_pos_right _ (hL_pos k)))
            tendsto_natCast_atTop_atTop
        have ht3 : Filter.Tendsto (fun k : ℕ => 2 * (((N k * L k : ℕ) : ℝ) ^ α')⁻¹)
            Filter.atTop (nhds (2 * 0)) := tendsto_const_nhds.mul
          (((tendsto_rpow_atTop (show 0 < α' by positivity)).comp hNL_inf).inv_tendsto_atTop)
        have hsum := (ht1.add ht2).add ht3
        have hgv : c * 1 + 2 * 1 + 2 * 0 =
            2 * ((t + 1 + 3 : ℕ) : ℝ) - 6 + 3 * (2 : ℝ) ^ ((1 : ℝ) / 3) := by
          have : t + 1 + 3 = d + 1 := by omega
          rw [this]; simp only [c]; push_cast; ring1
        rw [hgv] at hsum; refine hsum.congr fun k => ?_
        have hNr : (0 : ℝ) < N k := by exact_mod_cast hNp k
        have hLr : (0 : ℝ) < L k := by exact_mod_cast hL_pos k
        have hdr : (0 : ℝ) < d := by positivity
        have hd1r : (0 : ℝ) < (d : ℝ) + 1 := by positivity
        have hdeq : t + 1 + 3 = d + 1 := by omega
        have hαeq : (((d + 1 - 1 : ℕ) : ℝ) / ((d + 1 : ℕ) : ℝ)) = α' := by
          simp only [add_tsub_cancel_right, α']; push_cast; rfl
        have hdsub : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
        rw [hdeq, hαeq]; push_cast
        rw [add_div, add_div, inv_div, Real.div_rpow (by positivity) hNr.le,
          Real.div_rpow hNr.le (by positivity), ← Real.rpow_natCast (L k : ℝ) d,
          ← Real.rpow_mul hLr.le, ← Real.rpow_mul hLr.le, Real.mul_rpow hNr.le hLr.le]
        have e1 : ((M k : ℝ) / (N k : ℝ) ^ (((d - 1 : ℕ) : ℝ) / d)) *
            ((L k : ℝ) ^ ((d : ℝ) * β₁) / (N k : ℝ) ^ β₁) =
            (M k : ℝ) * (L k : ℝ) / ((N k : ℝ) ^ α' * (L k : ℝ) ^ α') := by
          rw [hdsub, div_mul_div_comm, ← Real.rpow_add hNr,
            show ((d : ℝ) - 1) / d + β₁ = α' by simp only [β₁, α']; field_simp; ring1,
            show (d : ℝ) * β₁ = 1 - α' by simp only [β₁, α']; field_simp; ring1,
            Real.rpow_sub hLr, Real.rpow_one]; field_simp
        have e2 : 2 * ((N k : ℝ) ^ β₂ / (L k : ℝ) ^ ((d : ℝ) * β₂)) =
            2 * (N k : ℝ) / ((N k : ℝ) ^ α' * (L k : ℝ) ^ α') := by
          have h1 : β₂ = 1 - α' := by simp only [β₂, α']; field_simp; ring1
          have h2 : (d : ℝ) * β₂ = α' := by simp only [β₂, α']; field_simp
          rw [h2, h1, Real.rpow_sub hNr, Real.rpow_one]; field_simp
        rw [e1, e2, div_eq_mul_inv (2 : ℝ), ← Real.mul_rpow hNr.le hLr.le]
    intro d hd
    refine ⟨by linarith, ?_⟩
    rcases main_ind (d - 3) with ⟨N, M, hNm, _, hmem, _, hML⟩
    rw [show d - 3 + 3 = d by omega] at hmem hML
    exact ⟨N, M, hNm, hmem, hML⟩
end

end OeisA283056

end
