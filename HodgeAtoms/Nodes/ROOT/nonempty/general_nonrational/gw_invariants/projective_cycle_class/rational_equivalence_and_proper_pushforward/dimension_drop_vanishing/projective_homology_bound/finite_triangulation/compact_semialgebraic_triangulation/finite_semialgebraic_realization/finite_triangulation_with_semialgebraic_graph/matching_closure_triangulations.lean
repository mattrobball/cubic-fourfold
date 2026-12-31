module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.dimension_drop_vanishing.projective_homology_bound.finite_triangulation.compact_semialgebraic_triangulation.finite_semialgebraic_realization.finite_triangulation_with_semialgebraic_graph.compatible_semialgebraic_triangulation

public section

open Set Topology

namespace HodgeAtoms

/-- Simultaneous geometric realizations of the closed pieces. Cross-complex faces
meet along common faces, and the local charts identify precisely the same points. -/
@[blueprint "matching_closure_triangulations"]
structure MatchingClosureTriangulations {M : ℕ} {ι : Type*}
    (Pieces : ι → Set (EuclideanSpace ℝ (Fin M)))
    (𝒜 : Set (Set (EuclideanSpace ℝ (Fin M)))) where
  N : ℕ
  K : ι → Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N))
  finite (i : ι) : (K i).faces.Finite
  chart (i : ι) : (K i).space ≃ₜ closure (Pieces i)
  semialgebraic (i : ι) :
    let graph := Set.range fun x : (K i).space =>
      WithLp.toLp 2 (Fin.append (fun r => x.val r) (fun j => (chart i x).val j))
    TauCeti.IsSemialgebraic (WithLp.toLp 2 ⁻¹' graph)
  adapted (i : ι) : ∀ B ∈ 𝒜 ∪ Set.range Pieces, ∀ s ∈ (K i).faces,
    let openSimplex := intrinsicInterior ℝ (convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin N))))
    let image := (fun x : (K i).space => (chart i x).val) '' {x | x.val ∈ openSimplex}
    image ⊆ B ∨ Disjoint image B
  commonFace (i j : ι) : ∀ s ∈ (K i).faces, ∀ t ∈ (K j).faces,
    convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin N))) ∩
      convexHull ℝ (t : Set (EuclideanSpace ℝ (Fin N))) ⊆
    convexHull ℝ ((s : Set (EuclideanSpace ℝ (Fin N))) ∩ (t : Set (EuclideanSpace ℝ (Fin N))))
  matching (i j : ι) (x : (K i).space) (y : (K j).space) :
    (chart i x).val = (chart j y).val ↔ x.val = y.val

end HodgeAtoms
