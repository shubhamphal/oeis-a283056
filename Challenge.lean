module

public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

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

theorem isHole_iff_complement_component (P H : Finset (ℤ × ℤ)) :
    IsHole P H ↔ ∃ p ∉ P, (H : Set (ℤ × ℤ)) = complementComponent4 P p := by
  sorry

theorem ceil_two_sqrt_eq_nat_sqrt (n : ℕ) (hn : 1 ≤ n) :
    ⌈2 * Real.sqrt (n : ℝ)⌉₊ = Nat.sqrt (4 * n - 1) + 1 := by
  sorry

theorem min_polyomino_perimeter (n : ℕ) (hn : 1 ≤ n) :
    IsLeast {p : ℕ | ∃ H : Finset (ℤ × ℤ), IsPolyomino H ∧ H.card = n ∧ edgePerimeter H = p}
      (2 * ⌈2 * Real.sqrt (n : ℝ)⌉₊) := by
  sorry

theorem oeis_a283056 (n : ℕ) (hn : 1 ≤ n) :
    IsLeast (enclosingSizes n) (2 * ⌈2 * Real.sqrt (n : ℝ)⌉₊ + 3) := by
  sorry

theorem minEnclosingSize_eq_and_odd (n : ℕ) (hn : 1 ≤ n) :
    minEnclosingSize n = 2 * ⌈2 * Real.sqrt (n : ℝ)⌉₊ + 3 ∧
      minEnclosingSize n = 2 * Nat.sqrt (4 * n - 1) + 5 ∧
      Odd (minEnclosingSize n) := by
  sorry

theorem minEnclosingSize_initial_fifty :
    (List.range 50).map minEnclosingSize =
      [0, 7, 9, 11, 11, 13, 13, 15, 15, 15, 17, 17, 17, 19, 19, 19, 19,
       21, 21, 21, 21, 23, 23, 23, 23, 23, 25, 25, 25, 25, 25, 27, 27, 27, 27, 27, 27,
       29, 29, 29, 29, 29, 29, 31, 31, 31, 31, 31, 31, 31] := by
  sorry

theorem dual_max_enclosed_hole :
    (∀ P H : Finset (ℤ × ℤ), IsPolyomino P → IsHole P H → 7 ≤ P.card) ∧
      ∀ m : ℕ, 7 ≤ m →
        IsGreatest
          {n : ℕ | ∃ P H : Finset (ℤ × ℤ),
            IsPolyomino P ∧ IsHole P H ∧ P.card = m ∧ H.card = n}
          (((m - 3) / 2) ^ 2 / 4) := by
  sorry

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
  sorry

theorem orthogonallyConvex_corona8_structure {H : Finset (ℤ × ℤ)}
    (hpoly : IsPolyomino H) (hoc : IsOrthogonallyConvex H) :
    (corona8 H).card = 2 * (xSpan H + ySpan H) + 4 ∧
      (corona8 H \ corona4 H).card = 4 + concaveCount H ∧
      (∀ v ∈ corona8 H, deg4In (corona8 H) v = 2) ∧
      (∀ u ∈ corona8 H \ corona4 H, ∀ v ∈ corona8 H \ corona4 H, ¬ Adj4 u v) := by
  sorry

theorem extremal_corona_bridge_law {P H : Finset (ℤ × ℤ)} {n : ℕ}
    (hn : 1 ≤ n) (hP : IsPolyomino P) (hH : IsHole P H) (hcard : H.card = n)
    (hext : P.card = minEnclosingSize n) :
    corona4 H ⊆ P ∧
      (∀ v ∈ corona4 H, deg4In H v = 1 ∨ deg4In H v = 2) ∧
      (corona4 H).card + concaveCount H = 2 * ⌈2 * Real.sqrt (n : ℝ)⌉₊ ∧
      (P \ corona4 H).card = 3 + concaveCount H ∧
      numComponents4 (corona4 H) = 4 + concaveCount H ∧
      (concaveCount H = 0 ↔ H.card = xSpan H * ySpan H) := by
  sorry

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
  sorry

theorem min_multi_hole_size (n : ℕ) (hn : 2 ≤ n) :
    IsLeast (multiHoleSizes n) (multiHoleFormula n) := by
  sorry

theorem multiHole_fragmentation_gap :
    (∀ n : ℕ, 2 ≤ n →
      multiHoleFormula n = minEnclosingSize n + 2 ∨
        multiHoleFormula n = minEnclosingSize n + 3) ∧
      (∀ m : ℕ, 1 ≤ m → multiHoleFormula (m ^ 2 + 1) = minEnclosingSize (m ^ 2 + 1) + 2) ∧
      (∀ m : ℕ, 2 ≤ m → multiHoleFormula (m ^ 2) = minEnclosingSize (m ^ 2) + 3) := by
  sorry

theorem two_hole_subadditivity_and_lpocket :
    (∀ n₁ n₂ : ℕ, 1 ≤ n₁ → 1 ≤ n₂ →
      ∃ k ∈ twoHoleSizes n₁ n₂, k + 3 ≤ minEnclosingSize n₁ + minEnclosingSize n₂) ∧
      (∀ m : ℕ, 4 ≤ m →
        IsLeast (twoHoleSizes (m ^ 2 - 3) 1) (4 * m + 5) ∧
          IsLeast (sideBySideRectSizes (m ^ 2 - 3) 1) (4 * m + 7)) := by
  sorry

theorem min_cyclic_enclosing_size (n : ℕ) (hn : 1 ≤ n) :
    IsLeast (cyclicEnclosingSizes n) (2 * ⌈2 * Real.sqrt (n : ℝ)⌉₊ + 4) := by
  sorry

theorem min_strong_enclosing_size (n : ℕ) (hn : 1 ≤ n) :
    IsLeast (strongEnclosingSizes n) (2 * ⌈2 * Real.sqrt (n : ℝ)⌉₊ + 4) := by
  sorry

theorem min_king_enclosing_size (n : ℕ) (hn : 1 ≤ n) :
    IsLeast (kingEnclosingSizes n) (kingEnclosingFormula n) ∧
      kingEnclosingFormula n = ⌈Real.sqrt (8 * (n : ℝ) - 4)⌉₊ + 2 := by
  sorry

theorem polycubeCavitySizes_two_eq (n : ℕ) :
    polycubeCavitySizes 2 n = enclosingSizes n := by
  sorry

theorem min_polycube_orthotope_cavity {d : ℕ} (hd : 2 ≤ d) (L : Fin d → ℕ)
    (hL : ∀ i : Fin d, 1 ≤ L i) :
    IsLeast
      {m : ℕ | ∃ P : Finset (Cell d), IsPolycube P ∧ IsCavity P (orthotope L) ∧ P.card = m}
      (orthotopeSurface L + (2 * d - 1)) := by
  sorry

theorem min_polycube_unit_and_domino_cavity {d : ℕ} (hd : 2 ≤ d) :
    IsLeast (polycubeCavitySizes d 1) (4 * d - 1) ∧
      IsLeast (polycubeCavitySizes d 2) (6 * d - 3) := by
  sorry

theorem polycube_cavity_loomis_whitney_lower {d n m : ℕ} (hd : 2 ≤ d) (hn : 1 ≤ n)
    (hm : m ∈ polycubeCavitySizes d n) :
    2 ^ d * n ^ (d - 1) ≤ m ^ d ∧
      2 * (n : ℝ) ^ (((d - 1 : ℕ) : ℝ) / (d : ℝ)) ≤ (m : ℝ) := by
  sorry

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
  sorry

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
  sorry

end OeisA283056

end
