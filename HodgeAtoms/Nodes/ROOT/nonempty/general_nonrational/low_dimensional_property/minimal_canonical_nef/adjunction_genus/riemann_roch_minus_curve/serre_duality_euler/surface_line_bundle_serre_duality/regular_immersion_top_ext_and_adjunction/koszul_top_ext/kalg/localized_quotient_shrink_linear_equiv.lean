module

public meta import HodgeAtoms.Blueprint.Attr

public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import Mathlib.Algebra.Module.Shrink
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Localization.Basic

import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.Module.LocalizedModule.IsLocalization
import Mathlib.RingTheory.Ideal.Over
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.TensorProduct.Quotient

public section

namespace HodgeAtoms

universe u

/-- The shrink of the localization of `A ⧸ I` is killed by the extended ideal and is
linearly equivalent, over the quotient by that ideal, to the localized quotient. -/
@[blueprint "localized_quotient_shrink_linear_equiv"]
theorem localizedQuotientShrinkLinearEquiv
    {A : Type u} [CommRing A] (S : Submonoid A) (I : Ideal A) :
    ∃ hPB : Module.IsTorsionBySet (Localization S)
        (Shrink.{u} (LocalizedModule S (A ⧸ I)))
        (I.map (algebraMap A (Localization S))),
      letI : Module (Localization S ⧸ I.map (algebraMap A (Localization S)))
          (Shrink.{u} (LocalizedModule S (A ⧸ I))) :=
        Module.IsTorsionBySet.module hPB
      ∃ eB :
          Shrink.{u} (LocalizedModule S (A ⧸ I)) ≃ₗ[
            Localization S ⧸ I.map (algebraMap A (Localization S))]
            (Localization S ⧸ I.map (algebraMap A (Localization S))),
        ∀ a : A,
          eB ((Shrink.linearEquiv (Localization S) (LocalizedModule S (A ⧸ I))).symm
              (LocalizedModule.mk (Ideal.Quotient.mk I a) (1 : S))) =
            Ideal.Quotient.mk (I.map (algebraMap A (Localization S)))
              (algebraMap A (Localization S) a) := by
  let B := A ⧸ I
  let Ag := Localization S
  let Ig : Ideal Ag := I.map (algebraMap A Ag)
  let Bg := Ag ⧸ Ig
  let loc := LocalizedModule S B
  let PgB := Shrink.{u} loc
  let eTensor : loc ≃ₗ[Ag] Bg :=
    (LocalizedModule.equivTensorProduct S B).trans
      (Algebra.TensorProduct.quotIdealMapEquivTensorQuot Ag I).symm.toLinearEquiv
  let fLin : B →ₗ[A] Bg := (IsScalarTower.toAlgHom A B Bg).toLinearMap
  have hgen (x : B) : eTensor (LocalizedModule.mk x (1 : S)) = fLin x := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [LinearEquiv.trans_apply, LocalizedModule.equivTensorProduct_apply_mk,
      Localization.mk_one_eq_algebraMap, RingHom.map_one]
    change (Algebra.TensorProduct.quotIdealMapEquivTensorQuot Ag I).symm
        ((1 : Ag) ⊗ₜ[A] (Ideal.Quotient.mk I a)) = fLin (Ideal.Quotient.mk I a)
    have h1 :=
      Algebra.TensorProduct.quotIdealMapEquivTensorQuot_symm_tmul (B := Ag) I (1 : Ag) a
    rw [h1, Algebra.smul_def, mul_one, Ideal.Quotient.mk_eq_mk]
    simp only [fLin, AlgHom.toLinearMap_apply, IsScalarTower.toAlgHom_apply]
    rw [← Ideal.Quotient.algebraMap_quotient_map_quotient]
  have huniq (x : B) :
      eTensor (LocalizedModule.mk x (1 : S)) =
        IsLocalizedModule.iso S fLin (LocalizedModule.mk x (1 : S)) := by
    rw [hgen, IsLocalizedModule.iso_mk_one]
  have hkill (a : A) (ha : a ∈ I) (m : loc) : algebraMap A Ag a • m = 0 := by
    refine LocalizedModule.induction_on (fun x s => ?_) m
    rw [← Localization.mk_one_eq_algebraMap, LocalizedModule.mk_smul_mk, one_mul]
    have hx : a • x = 0 := by
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
      rw [← Ideal.Quotient.mk_eq_mk, ← Submodule.Quotient.mk_smul, smul_eq_mul,
        Ideal.Quotient.mk_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
      exact I.mul_mem_right b ha
    rw [hx, LocalizedModule.zero_mk]
  have htorLoc : Module.IsTorsionBySet Ag loc Ig := by
    rw [Module.isTorsionBySet_iff_subset_annihilator, SetLike.coe_subset_coe,
      Ideal.map_le_iff_le_comap]
    intro a ha
    rw [Ideal.mem_comap, Module.mem_annihilator]
    intro m
    exact hkill a ha m
  have hPB : Module.IsTorsionBySet Ag PgB Ig := by
    intro m a
    apply (Shrink.linearEquiv Ag loc).injective
    rw [LinearEquiv.map_smul, map_zero]
    exact htorLoc (x := (Shrink.linearEquiv Ag loc) m) (a := a)
  refine ⟨hPB, ?_⟩
  let : Module Bg PgB := Module.IsTorsionBySet.module hPB
  let eAg : PgB ≃ₗ[Ag] Bg := (Shrink.linearEquiv Ag loc).trans eTensor
  have hscalar (z : Ag) (y : Bg) : Ideal.Quotient.mk Ig z • y = z • y := by
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective y
    conv_rhs =>
      rw [← Ideal.Quotient.mk_eq_mk w, ← Submodule.Quotient.mk_smul, smul_eq_mul]
    rw [smul_eq_mul, Ideal.Quotient.mk_eq_mk, ← map_mul (Ideal.Quotient.mk Ig)]
  let eB : PgB ≃ₗ[Bg] Bg :=
    { toFun := fun x => eAg x
      invFun := fun y => eAg.symm y
      left_inv := fun x => eAg.symm_apply_apply x
      right_inv := fun y => eAg.apply_symm_apply y
      map_add' := fun x y => eAg.map_add x y
      map_smul' := fun c x => by
        obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective c
        rw [Module.IsTorsionBySet.mk_smul hPB, eAg.map_smul]
        exact (hscalar z (eAg x)).symm }
  refine ⟨eB, ?_⟩
  intro a
  have happly :
      eB ((Shrink.linearEquiv Ag loc).symm
          (LocalizedModule.mk (Ideal.Quotient.mk I a) (1 : S))) =
        eTensor (LocalizedModule.mk (Ideal.Quotient.mk I a) (1 : S)) := by
    change eAg _ = _
    rw [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  rw [happly, huniq, IsLocalizedModule.iso_mk_one]
  simp only [fLin, AlgHom.toLinearMap_apply, IsScalarTower.toAlgHom_apply]
  rw [Ideal.Quotient.algebraMap_quotient_map_quotient]

end HodgeAtoms
