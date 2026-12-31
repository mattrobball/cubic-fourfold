module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smallest_rational_subgroup

import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Basic

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry WithConv
open TauCeti.GeneralLinear
open scoped CategoryTheory MonObj

universe u

namespace HodgeAtoms.Offline

/-- If every coordinate point of the real Hodge circle kills a Hopf ideal,
the circle image factors through its quotient subgroup. -/
@[blueprint "hopf_quotient_circle_containment"]
theorem circleImageContainedHopfQuotient
    {H : Type u} [AddCommGroup H] [Module ℚ H] [FiniteDimensional ℚ H]
    (n : ℕ) (b : Module.Basis (Fin n) ℚ H) (D : RationalHodgeStructure H)
    (J : TauCeti.HopfIdeal ℚ (coordinateHopfAlgebra ℚ n))
    (hCircle : ∀ z : Circle, J.toIdeal ≤ RingHom.ker
      ((groupSchemePointMulEquiv n ℝ).symm (circleActionRealSchemePoint H n b D z)).ofConv) :
    circleImageContained H n b D
      (TauCeti.ClosedSubgroupScheme.mk (hopfIdealInclusion ℚ n J)) := by
  classical
  let A := coordinateHopfAlgebra ℚ n
  let inc := hopfIdealInclusion ℚ n J
  let S : TauCeti.ClosedSubgroupScheme (groupScheme ℚ n) := ⟨Subobject.mk inc, by
    rw [← TauCeti.ClosedSubgroupScheme.coe_mk inc]
    exact (TauCeti.ClosedSubgroupScheme.mk inc).2⟩
  let A' := CommHopfAlgCat.quotient A J
  have hS : circleImageContained H n b D S := by
    rintro q ⟨z, rfl⟩
    let iso := Subobject.underlyingIso inc
    let e := groupSchemePointMulEquiv (R := ℚ) n ℝ
    let e' := TauCeti.CommHopfAlgCat.mapMulEquivOfPresentation A' ℝ
      (G := TauCeti.CommHopfAlgCat.quotientSpec A J) rfl
    have hmap (f : WithConv (A' →ₐ[ℚ] ℝ)) :
        e' f ≫ inc.hom.hom =
          e (TauCeti.CommHopfAlgCat.quotientPointsHom A J (CommAlgCat.of ℚ ℝ) f) := by
      have h := TauCeti.CommHopfAlgCat.pointMulEquivOfPresentation_mapDomain ℝ
        (groupScheme_def ℚ n) rfl e e' (groupSchemePointMulEquiv_apply_left n ℝ)
        (TauCeti.CommHopfAlgCat.mapMulEquivOfPresentation_apply_left A' ℝ rfl rfl)
        (CommHopfAlgCat.mkQuotient A J) f
      have hInc : (eqToHom rfl ≫
          (AlgebraicGeometry.hopfSpec (CommRingCat.of ℚ)).map
            (CommHopfAlgCat.mkQuotient A J).op ≫
          eqToHom (groupScheme_def ℚ n).symm) = inc := by
        rw [show inc = hopfIdealInclusion ℚ n J from rfl,
          hopfIdealInclusion_def, TauCeti.CommHopfAlgCat.quotientSpecι_def]
        simp [A]
      rw [hInc] at h
      exact h
    let f := TauCeti.CommHopfAlgCat.liftQuotientPoint A J (CommAlgCat.of ℚ ℝ)
      (e.symm (circleActionRealSchemePoint H n b D z))
      (fun x hx => RingHom.mem_ker.mp (hCircle z (TauCeti.HopfIdeal.mem_toIdeal.mpr hx)))
    refine ⟨e' f ≫ iso.inv.hom.hom, ?_⟩
    have hInv : iso.inv.hom.hom ≫ (Subobject.mk inc).arrow.hom.hom = inc.hom.hom := by
      exact congrArg (fun g => (Grp.forget _).map g) (Subobject.underlyingIso_arrow inc)
    change (e' f ≫ iso.inv.hom.hom) ≫ (Subobject.mk inc).arrow.hom.hom = _
    rw [Category.assoc, hInv, hmap, TauCeti.CommHopfAlgCat.quotientPointsHom_liftQuotientPoint,
      MulEquiv.apply_symm_apply]
  have heq : TauCeti.ClosedSubgroupScheme.mk (hopfIdealInclusion ℚ n J) = S :=
    Subtype.ext (TauCeti.ClosedSubgroupScheme.coe_mk _)
  exact heq ▸ hS

end HodgeAtoms.Offline

end
