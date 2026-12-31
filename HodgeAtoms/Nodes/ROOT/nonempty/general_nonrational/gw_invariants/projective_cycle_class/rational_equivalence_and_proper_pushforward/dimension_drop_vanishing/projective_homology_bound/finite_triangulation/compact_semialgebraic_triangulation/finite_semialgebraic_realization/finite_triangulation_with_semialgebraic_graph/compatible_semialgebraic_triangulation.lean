module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.Convex.SimplicialComplex.Basic
public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Basic

@[expose] public section

open Set Topology

namespace HodgeAtoms

/-- The realization of a finite geometric simplicial complex is homeomorphic to `A`
by a map with semialgebraic graph. For every member `B` of `𝒜`, the image of each open
simplex lies in `B` or is disjoint from it. -/
@[blueprint "compatible_semialgebraic_triangulation"]
def HasCompatibleSemialgebraicTriangulation {M : ℕ}
    (A : Set (EuclideanSpace ℝ (Fin M))) (𝒜 : Set (Set (EuclideanSpace ℝ (Fin M)))) : Prop :=
  ∃ (N : ℕ) (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin N))),
    K.faces.Finite ∧ ∃ e : K.space ≃ₜ A,
      let graph := Set.range fun x : K.space =>
        WithLp.toLp 2 (Fin.append (fun i => x.val i) (fun j => (e x).val j))
      TauCeti.IsSemialgebraic (WithLp.toLp 2 ⁻¹' graph) ∧
      ∀ B ∈ 𝒜, ∀ s ∈ K.faces,
        let openSimplex := intrinsicInterior ℝ (convexHull ℝ (s : Set (EuclideanSpace ℝ (Fin N))))
        let image := (fun x : K.space => (e x).val) '' {x | x.val ∈ openSimplex}
        image ⊆ B ∨ Disjoint image B

end HodgeAtoms
