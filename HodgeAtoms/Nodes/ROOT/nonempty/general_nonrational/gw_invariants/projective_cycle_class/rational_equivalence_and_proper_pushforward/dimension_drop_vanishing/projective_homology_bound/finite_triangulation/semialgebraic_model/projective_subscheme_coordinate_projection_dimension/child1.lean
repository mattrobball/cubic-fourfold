module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.dimension_drop_vanishing.projective_homology_bound.finite_triangulation.semialgebraic_dim_le
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Dimension.Basic
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Dimension.Projection

@[expose] public section

namespace HodgeAtoms

/-- A bound on TauCeti's dimension of a semialgebraic set gives the corresponding
coordinate-projection bound `SemialgebraicDimLE`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.dimension_drop_vanishing.projective_homology_bound.finite_triangulation.semialgebraic_model.projective_subscheme_coordinate_projection_dimension.child1"]
theorem semialgebraicDimLE_of_semialgebraicDim_le (M : ℕ) (k : ℕ)
    (A : Set (EuclideanSpace ℝ (Fin M)))
    (hA : TauCeti.IsSemialgebraic (WithLp.toLp 2 ⁻¹' A))
    (h : TauCeti.semialgebraicDim (WithLp.toLp 2 ⁻¹' A) ≤ (k : WithBot ℕ∞)) :
    SemialgebraicDimLE k A := by
  intro r hr I hI
  -- The Euclidean projection and the TauCeti projection `x ↦ x ∘ I` are the same set.
  have hcoords :
      (fun x : Fin M → ℝ => x ∘ I) '' (WithLp.toLp 2 ⁻¹' A) =
        (fun x : EuclideanSpace ℝ (Fin M) => fun j => x (I j)) '' A := by
    ext y
    exact ⟨fun ⟨x, hx, hxy⟩ => ⟨WithLp.toLp 2 x, hx, hxy⟩,
      fun ⟨x, hx, hxy⟩ => ⟨WithLp.ofLp x, hx, hxy⟩⟩
  rw [← Set.not_nonempty_iff_eq_empty]
  intro hne
  have hinterior :
      (interior ((fun x : Fin M → ℝ => x ∘ I) '' (WithLp.toLp 2 ⁻¹' A))).Nonempty := by
    rwa [hcoords]
  have hrle :
      (r : WithBot ℕ∞) ≤ TauCeti.semialgebraicDim (WithLp.toLp 2 ⁻¹' A) :=
    hA.natCast_le_semialgebraicDim_iff.mpr ⟨I, hI, hinterior⟩
  have hle : (r : WithBot ℕ∞) ≤ k := hrle.trans h
  exact (by exact_mod_cast hr : (k : WithBot ℕ∞) < r).not_ge hle

end HodgeAtoms
