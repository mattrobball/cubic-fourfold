module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.diagonal_center_block.hodge_group_containment.minimality_containment

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group

@[expose] public section

open CategoryTheory AlgebraicGeometry WithConv
open TauCeti.GeneralLinear
open scoped CategoryTheory MonObj

universe u

namespace HodgeAtoms

/-- A Hopf ideal annihilated by the real Hodge circle is annihilated by all algebra-valued
points of the Hodge group. -/
@[blueprint "hodge_group_kills_hopf_ideal"]
theorem hodgeGroupKillsHopfIdeal
    (H : Type u) [AddCommGroup H] [Module ℚ H] [FiniteDimensional ℚ H]
    (D : RationalHodgeStructure H)
    (J : TauCeti.HopfIdeal ℚ (coordinateHopfAlgebra ℚ (Module.finrank ℚ H)))
    (hCircle : ∀ z : Circle, J.toIdeal ≤ RingHom.ker
      ((groupSchemePointMulEquiv (Module.finrank ℚ H) ℝ).symm
        (Offline.circleActionRealSchemePoint H (Module.finrank ℚ H) (Module.finBasis ℚ H) D z)).ofConv)
    (K : Type) [CommRing K] [Algebra ℚ K]
    (p : (Spec (CommRingCat.of K)).asOver (Spec (CommRingCat.of ℚ)) ⟶
      (Subobject.underlying.obj (Offline.hodgeGroup H D).1).X) :
    J.toIdeal ≤ RingHom.ker ((groupSchemePointMulEquiv (Module.finrank ℚ H) K).symm
      (p ≫ (Offline.hodgeGroup H D).1.arrow.hom.hom)).ofConv := by
  classical
  let d := Module.finrank ℚ H
  let A := coordinateHopfAlgebra ℚ d
  let inc := hopfIdealInclusion ℚ d J
  let S : TauCeti.ClosedSubgroupScheme (groupScheme ℚ d) := ⟨Subobject.mk inc, by
    rw [← TauCeti.ClosedSubgroupScheme.coe_mk inc]
    exact (TauCeti.ClosedSubgroupScheme.mk inc).2⟩
  let A' := CommHopfAlgCat.quotient A J
  have hfactor (L : Type) [CommRing L] [Algebra ℚ L]
      (q : (Spec (CommRingCat.of L)).asOver (Spec (CommRingCat.of ℚ)) ⟶ (groupScheme ℚ d).X) :
      (∃ r : (Spec (CommRingCat.of L)).asOver (Spec (CommRingCat.of ℚ)) ⟶
        (Subobject.underlying.obj (Subobject.mk inc)).X,
        r ≫ (Subobject.mk inc).arrow.hom.hom = q) ↔
      J.toIdeal ≤ RingHom.ker ((groupSchemePointMulEquiv d L).symm q).ofConv := by
    let iso := Subobject.underlyingIso inc
    have hIso : iso.hom.hom.hom ≫ inc.hom.hom = (Subobject.mk inc).arrow.hom.hom := by
      exact congrArg (fun f => (Grp.forget _).map f) (Subobject.underlyingIso_hom_comp_eq_mk inc)
    let e := groupSchemePointMulEquiv (R := ℚ) d L
    let e' := TauCeti.CommHopfAlgCat.mapMulEquivOfPresentation A' L
      (G := TauCeti.CommHopfAlgCat.quotientSpec A J) rfl
    have hmap (f : WithConv (A' →ₐ[ℚ] L)) :
        e' f ≫ inc.hom.hom =
          e (TauCeti.CommHopfAlgCat.quotientPointsHom A J (CommAlgCat.of ℚ L) f) := by
      have h := TauCeti.CommHopfAlgCat.pointMulEquivOfPresentation_mapDomain L
        (groupScheme_def ℚ d) rfl e e' (groupSchemePointMulEquiv_apply_left d L)
        (TauCeti.CommHopfAlgCat.mapMulEquivOfPresentation_apply_left A' L rfl rfl)
        (CommHopfAlgCat.mkQuotient A J) f
      have hInc : (eqToHom rfl ≫
          (AlgebraicGeometry.hopfSpec (CommRingCat.of ℚ)).map
            (CommHopfAlgCat.mkQuotient A J).op ≫
          eqToHom (groupScheme_def ℚ d).symm) = inc := by
        rw [show inc = hopfIdealInclusion ℚ d J from rfl,
          hopfIdealInclusion_def, TauCeti.CommHopfAlgCat.quotientSpecι_def]
        simp [A]
      rw [hInc] at h
      exact h
    constructor
    · rintro ⟨r, hr⟩
      let f := e'.symm (r ≫ iso.hom.hom.hom)
      have hf : e' f ≫ inc.hom.hom = q := by
        rw [show e' f = r ≫ iso.hom.hom.hom from e'.apply_symm_apply _,
          Category.assoc, hIso, hr]
      rw [hmap] at hf
      change J.toIdeal ≤ RingHom.ker (e.symm q).ofConv
      rw [← hf, MulEquiv.symm_apply_apply]
      intro x hx
      rw [RingHom.mem_ker, TauCeti.CommHopfAlgCat.quotientPointsHom_apply_apply,
        Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem.mpr hx, map_zero]
    · intro h
      let f := TauCeti.CommHopfAlgCat.liftQuotientPoint A J (CommAlgCat.of ℚ L)
        (e.symm q) (fun x hx => RingHom.mem_ker.mp (h (TauCeti.HopfIdeal.mem_toIdeal.mpr hx)))
      refine ⟨e' f ≫ iso.inv.hom.hom, ?_⟩
      have hInv : iso.inv.hom.hom ≫ (Subobject.mk inc).arrow.hom.hom = inc.hom.hom := by
        exact congrArg (fun g => (Grp.forget _).map g) (Subobject.underlyingIso_arrow inc)
      rw [Category.assoc, hInv, hmap, TauCeti.CommHopfAlgCat.quotientPointsHom_liftQuotientPoint,
        MulEquiv.apply_symm_apply]
  have hS : Offline.circleImageContained H d (Module.finBasis ℚ H) D S := by
    rintro q ⟨z, rfl⟩
    exact (hfactor ℝ _).mpr (hCircle z)
  let incl := Subobject.ofLE _ _ (Offline.minimality_containment H D S hS)
  apply (hfactor K _).mp
  have hInc : ∃ r : (Spec (CommRingCat.of K)).asOver (Spec (CommRingCat.of ℚ)) ⟶
      (Subobject.underlying.obj S.1).X,
      r ≫ S.1.arrow.hom.hom = p ≫ (Offline.hodgeGroup H D).1.arrow.hom.hom := by
    refine ⟨p ≫ incl.hom.hom, ?_⟩
    rw [Category.assoc]
    exact congrArg (fun f => p ≫ (Grp.forget _).map f) (Subobject.ofLE_arrow
      (Offline.minimality_containment H D S hS))
  exact hInc

end HodgeAtoms
