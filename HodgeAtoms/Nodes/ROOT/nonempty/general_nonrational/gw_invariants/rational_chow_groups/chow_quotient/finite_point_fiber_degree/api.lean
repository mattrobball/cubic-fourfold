module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Nonzero finite fibre degree supplies a nonempty scheme presenting the fibre, finite
over the spectrum of the base field. -/
theorem exists_nonempty_finite_fiber_of_ne_zero {F : Type u} [Field F]
    {S X : StackInGroupoids.{u}} (p : StackInGroupoids.Hom S X)
    (t : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F))) X)
    (hdegree : finitePointFiberDegree p t ≠ 0) :
    ∃ (R : SpaceRep p t) (T : Scheme.{u}) (e : yoneda.obj T ≅ R.space),
      IsFinite (yoneda.preimage (e.hom ≫ R.toBase)) ∧ Nonempty T := by
  classical
  by_cases hrep : ∃ (R : SpaceRep p t) (T : Scheme.{u}) (e : yoneda.obj T ≅ R.space),
      IsFinite (yoneda.preimage (e.hom ≫ R.toBase))
  · let R := hrep.choose
    let T := hrep.choose_spec.choose
    let e := hrep.choose_spec.choose_spec.choose
    let g : T ⟶ Spec (CommRingCat.of F) := yoneda.preimage (e.hom ≫ R.toBase)
    have hg : IsFinite g := hrep.choose_spec.choose_spec.choose_spec
    refine ⟨R, T, e, hg, ?_⟩
    by_contra hempty
    have : IsEmpty T := not_nonempty_iff.mp hempty
    apply hdegree
    unfold finitePointFiberDegree
    rw [dif_pos hrep]
    exact (Scheme.Hom.finrank_eq_finsum_residueDegree_mul_length (K := F) g
      (IsLocalRing.closedPoint F)).trans (finsum_of_isEmpty _)
  · exact (hdegree (by unfold finitePointFiberDegree; rw [dif_neg hrep])).elim

end HodgeAtoms.Stack
