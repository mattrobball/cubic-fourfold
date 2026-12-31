module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.FunctionField
public import TauCeti.AlgebraicGeometry.Morphisms.Dominant
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.generic_fiber_coarse_tower

public section

open CategoryTheory Opposite AlgebraicGeometry _root_.AlgebraicGeometry
namespace HodgeAtoms.Stack

universe u

/-- Tower algebra for generic fibre finranks: given the two generic-rank
stabilizer identities `R1 * stabZ = m * t` and `R2 * stabT = t` and the
fibre finrank `S` over the target chart, multiplicativity of generic
fibre finranks through the coarse opens gives `S * stabZ = m * d * stabT`,
where `d` is the function field degree of the source coarse open over the
target coarse open. Step of
`stack_flat_proper_atlas_zpart_hchart_pullback_mul`. -/
@[blueprint "atlas_zpart_tower_algebra"]
theorem atlasZPartTowerAlgebra
    (U_W U_V AZ BT : Scheme.{u})
    (fU : U_W ⟶ U_V) (sW : U_W ⟶ AZ) (sV : U_V ⟶ BT) (g : AZ ⟶ BT)
    (hUV : AlgebraicGeometry.IsIntegral U_V) (hAZ : AlgebraicGeometry.IsIntegral AZ) (hBT : AlgebraicGeometry.IsIntegral BT)
    (hfdom : IsDominant fU) (hsWdom : IsDominant sW) (hsVdom : IsDominant sV)
    (hgdom : IsDominant g)
    (hfinAZ : (letI : Algebra BT.functionField AZ.functionField :=
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap g).hom.toAlgebra;
      Module.Finite BT.functionField AZ.functionField))
    (hfinUV : (letI : Algebra BT.functionField U_V.functionField :=
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap sV).hom.toAlgebra;
      Module.Finite BT.functionField U_V.functionField))
    (hcompat : sW ≫ g = fU ≫ sV)
    (stabZ stabT m t S d : ℕ) (hm : 0 < m) (ht : 0 < t)
    (hR1 : (letI : Algebra AZ.functionField ((Limits.pullback (sW) (AZ.fromSpecStalk (genericPoint AZ))).presheaf.obj (op ⊤)) :=
            ((Scheme.ΓSpecIso AZ.functionField).inv ≫
              (Limits.pullback.snd (sW) (AZ.fromSpecStalk (genericPoint AZ))).appTop).hom.toAlgebra;
          Module.finrank AZ.functionField ((Limits.pullback (sW) (AZ.fromSpecStalk (genericPoint AZ))).presheaf.obj (op ⊤))) *
        stabZ = m * t)
    (hR2 : (letI : Algebra BT.functionField ((Limits.pullback (sV) (BT.fromSpecStalk (genericPoint BT))).presheaf.obj (op ⊤)) :=
            ((Scheme.ΓSpecIso BT.functionField).inv ≫
              (Limits.pullback.snd (sV) (BT.fromSpecStalk (genericPoint BT))).appTop).hom.toAlgebra;
          Module.finrank BT.functionField ((Limits.pullback (sV) (BT.fromSpecStalk (genericPoint BT))).presheaf.obj (op ⊤))) *
        stabT = t)
    (hSeq : (letI : Algebra U_V.functionField ((Limits.pullback (fU) (U_V.fromSpecStalk (genericPoint U_V))).presheaf.obj (op ⊤)) :=
            ((Scheme.ΓSpecIso U_V.functionField).inv ≫
              (Limits.pullback.snd (fU) (U_V.fromSpecStalk (genericPoint U_V))).appTop).hom.toAlgebra;
          Module.finrank U_V.functionField ((Limits.pullback (fU) (U_V.fromSpecStalk (genericPoint U_V))).presheaf.obj (op ⊤))) =
      S)
    (hd_eq : (letI : Algebra BT.functionField AZ.functionField :=
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap g).hom.toAlgebra;
      Module.finrank BT.functionField AZ.functionField) = d) :
    S * stabZ = m * d * stabT := by
  classical
  haveI : AlgebraicGeometry.IsIntegral U_V := hUV
  haveI : AlgebraicGeometry.IsIntegral AZ := hAZ
  haveI : AlgebraicGeometry.IsIntegral BT := hBT
  -- The generic fibre finrank along the identity of `U_V` is `1`.
  have hid1 : (letI : Algebra U_V.functionField ((Limits.pullback (𝟙 U_V) (U_V.fromSpecStalk (genericPoint U_V))).presheaf.obj (op ⊤)) :=
        ((Scheme.ΓSpecIso U_V.functionField).inv ≫
          (Limits.pullback.snd (𝟙 U_V) (U_V.fromSpecStalk (genericPoint U_V))).appTop).hom.toAlgebra;
      Module.finrank U_V.functionField ((Limits.pullback (𝟙 U_V) (U_V.fromSpecStalk (genericPoint U_V))).presheaf.obj (op ⊤))) = 1 := by
    haveI : IsIso (Limits.pullback.snd (𝟙 U_V) (U_V.fromSpecStalk (genericPoint U_V))) :=
      inferInstance
    let e1 : ↥U_V.functionField ≃+*
        ((Spec U_V.functionField).presheaf.obj (op ⊤)) :=
      RingEquiv.ofBijective (Scheme.ΓSpecIso U_V.functionField).inv.hom
        (Function.bijective_iff_has_inverse.mpr ⟨(Scheme.ΓSpecIso U_V.functionField).hom,
          fun z => by
            have h := ConcreteCategory.congr_hom
              (Scheme.ΓSpecIso U_V.functionField).inv_hom_id z
            simpa using h,
          fun z => by
            have h := ConcreteCategory.congr_hom
              (Scheme.ΓSpecIso U_V.functionField).hom_inv_id z
            simpa using h⟩)
    haveI : IsIso (Limits.pullback.snd (𝟙 U_V)
        (U_V.fromSpecStalk (genericPoint U_V))).appTop :=
      ⟨(asIso (Limits.pullback.snd (𝟙 U_V)
          (U_V.fromSpecStalk (genericPoint U_V)))).inv.appTop,
        by
          show ((asIso (Limits.pullback.snd (𝟙 U_V)
            (U_V.fromSpecStalk (genericPoint U_V)))).inv ≫
            (asIso (Limits.pullback.snd (𝟙 U_V)
              (U_V.fromSpecStalk (genericPoint U_V)))).hom).appTop = 𝟙 _
          rw [(asIso (Limits.pullback.snd (𝟙 U_V)
            (U_V.fromSpecStalk (genericPoint U_V)))).inv_hom_id,
            Scheme.Hom.id_appTop],
        by
          show ((asIso (Limits.pullback.snd (𝟙 U_V)
              (U_V.fromSpecStalk (genericPoint U_V)))).hom ≫
            (asIso (Limits.pullback.snd (𝟙 U_V)
              (U_V.fromSpecStalk (genericPoint U_V)))).inv).appTop = 𝟙 _
          rw [(asIso (Limits.pullback.snd (𝟙 U_V)
            (U_V.fromSpecStalk (genericPoint U_V)))).hom_inv_id,
            Scheme.Hom.id_appTop]⟩
    let e2 : (Spec U_V.functionField).presheaf.obj (op ⊤) ≃+*
        (Limits.pullback (𝟙 U_V) (U_V.fromSpecStalk (genericPoint U_V))).presheaf.obj (op ⊤) :=
      RingEquiv.ofBijective
        (Limits.pullback.snd (𝟙 U_V) (U_V.fromSpecStalk (genericPoint U_V))).appTop.hom
        (ConcreteCategory.bijective_of_isIso _)
    letI : Algebra ↥U_V.functionField
        ((Limits.pullback (𝟙 U_V) (U_V.fromSpecStalk (genericPoint U_V))).presheaf.obj (op ⊤)) :=
      ((Scheme.ΓSpecIso U_V.functionField).inv ≫
        (Limits.pullback.snd (𝟙 U_V) (U_V.fromSpecStalk (genericPoint U_V))).appTop).hom.toAlgebra
    let eAlg : ↥U_V.functionField ≃ₐ[↥U_V.functionField]
        ((Limits.pullback (𝟙 U_V) (U_V.fromSpecStalk (genericPoint U_V))).presheaf.obj (op ⊤)) :=
      AlgEquiv.ofCommutes (e1.trans e2) (fun r => rfl)
    calc (letI : Algebra U_V.functionField ((Limits.pullback (𝟙 U_V) (U_V.fromSpecStalk (genericPoint U_V))).presheaf.obj (op ⊤)) :=
          ((Scheme.ΓSpecIso U_V.functionField).inv ≫
            (Limits.pullback.snd (𝟙 U_V) (U_V.fromSpecStalk (genericPoint U_V))).appTop).hom.toAlgebra;
        Module.finrank U_V.functionField ((Limits.pullback (𝟙 U_V) (U_V.fromSpecStalk (genericPoint U_V))).presheaf.obj (op ⊤)))
        = Module.finrank ↥U_V.functionField ↥U_V.functionField :=
          (LinearEquiv.finrank_eq eAlg.toLinearEquiv).symm
      _ = 1 := Module.finrank_self _
  have htow1 := genericFibreCoarseTower U_W AZ BT sW g hAZ hBT hsWdom hgdom hfinAZ
  rw [hd_eq, hcompat] at htow1
  have htow2 := genericFibreCoarseTower U_W U_V BT fU sV hUV hBT hfdom hsVdom hfinUV
  rw [hSeq] at htow2
  have htowid := genericFibreCoarseTower U_V U_V BT (𝟙 U_V) sV hUV hBT inferInstance hsVdom hfinUV
  rw [hid1, one_mul] at htowid
  rw [← Category.id_comp sV] at hR2
  rw [htowid] at hR2
  have hR2fin_pos : 0 < (letI : Algebra BT.functionField U_V.functionField :=
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap sV).hom.toAlgebra;
      Module.finrank BT.functionField U_V.functionField) := by
    rcases Nat.eq_zero_or_pos (letI : Algebra BT.functionField U_V.functionField :=
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap sV).hom.toAlgebra;
      Module.finrank BT.functionField U_V.functionField) with h0 | hpos
    · exfalso
      rw [h0] at hR2
      simp at hR2
      omega
    · exact hpos
  have htow : S * (letI : Algebra BT.functionField U_V.functionField :=
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap sV).hom.toAlgebra;
      Module.finrank BT.functionField U_V.functionField) =
      (letI : Algebra AZ.functionField ((Limits.pullback (sW) (AZ.fromSpecStalk (genericPoint AZ))).presheaf.obj (op ⊤)) :=
            ((Scheme.ΓSpecIso AZ.functionField).inv ≫
              (Limits.pullback.snd (sW) (AZ.fromSpecStalk (genericPoint AZ))).appTop).hom.toAlgebra;
          Module.finrank AZ.functionField ((Limits.pullback (sW) (AZ.fromSpecStalk (genericPoint AZ))).presheaf.obj (op ⊤))) * d :=
    htow2.symm.trans htow1
  have key : (S * stabZ) * (letI : Algebra BT.functionField U_V.functionField :=
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap sV).hom.toAlgebra;
      Module.finrank BT.functionField U_V.functionField) =
      (m * d * stabT) * (letI : Algebra BT.functionField U_V.functionField :=
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap sV).hom.toAlgebra;
      Module.finrank BT.functionField U_V.functionField) := by
    calc (S * stabZ) * (letI : Algebra BT.functionField U_V.functionField :=
          (AlgebraicGeometry.Scheme.Hom.functionFieldMap sV).hom.toAlgebra;
        Module.finrank BT.functionField U_V.functionField)
        = (S * (letI : Algebra BT.functionField U_V.functionField :=
          (AlgebraicGeometry.Scheme.Hom.functionFieldMap sV).hom.toAlgebra;
        Module.finrank BT.functionField U_V.functionField)) * stabZ := by ring
      _ = ((letI : Algebra AZ.functionField ((Limits.pullback (sW) (AZ.fromSpecStalk (genericPoint AZ))).presheaf.obj (op ⊤)) :=
            ((Scheme.ΓSpecIso AZ.functionField).inv ≫
              (Limits.pullback.snd (sW) (AZ.fromSpecStalk (genericPoint AZ))).appTop).hom.toAlgebra;
          Module.finrank AZ.functionField ((Limits.pullback (sW) (AZ.fromSpecStalk (genericPoint AZ))).presheaf.obj (op ⊤))) * d) *
          stabZ := by rw [htow]
      _ = d * ((letI : Algebra AZ.functionField ((Limits.pullback (sW) (AZ.fromSpecStalk (genericPoint AZ))).presheaf.obj (op ⊤)) :=
            ((Scheme.ΓSpecIso AZ.functionField).inv ≫
              (Limits.pullback.snd (sW) (AZ.fromSpecStalk (genericPoint AZ))).appTop).hom.toAlgebra;
          Module.finrank AZ.functionField ((Limits.pullback (sW) (AZ.fromSpecStalk (genericPoint AZ))).presheaf.obj (op ⊤))) *
          stabZ) := by ring
      _ = d * (m * t) := by rw [hR1]
      _ = (m * d * stabT) * (letI : Algebra BT.functionField U_V.functionField :=
          (AlgebraicGeometry.Scheme.Hom.functionFieldMap sV).hom.toAlgebra;
        Module.finrank BT.functionField U_V.functionField) := by
          rw [← hR2]; ring
  exact Nat.eq_of_mul_eq_mul_right hR2fin_pos key

end HodgeAtoms.Stack
