module

public meta import HodgeAtoms.Blueprint.Attr

public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import Mathlib.Algebra.Module.Shrink
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Localization.Basic
public import Mathlib.RingTheory.PicardGroup

import Mathlib.Algebra.Algebra.Tower
import Mathlib.Algebra.Module.LocalizedModule.IsLocalization
import Mathlib.RingTheory.Ideal.Over
import Mathlib.RingTheory.Localization.Ideal

public section

namespace HodgeAtoms

universe u

/-- The shrink of the localization of an invertible `A ⧸ I`-module is killed by the extended
ideal and is invertible over the localized quotient. -/
@[blueprint "localized_invertible_module_shrink_invertible"]
theorem localizedInvertibleModuleShrinkInvertible
    {A : Type u} [CommRing A] (S : Submonoid A) (I : Ideal A)
    {P : Type u} [AddCommGroup P] [Module (A ⧸ I) P] [Module A P]
    [IsScalarTower A (A ⧸ I) P] [Module.Invertible (A ⧸ I) P] :
    ∃ hP : Module.IsTorsionBySet (Localization S)
        (Shrink.{u} (LocalizedModule S P))
        (I.map (algebraMap A (Localization S))),
      letI : Module (Localization S ⧸ I.map (algebraMap A (Localization S)))
          (Shrink.{u} (LocalizedModule S P)) :=
        Module.IsTorsionBySet.module hP
      Module.Invertible (Localization S ⧸ I.map (algebraMap A (Localization S)))
        (Shrink.{u} (LocalizedModule S P)) := by
  let B := A ⧸ I
  let Ag := Localization S
  let Ig : Ideal Ag := I.map (algebraMap A Ag)
  let Bg := Ag ⧸ Ig
  let loc := LocalizedModule S P
  let Pg := Shrink.{u} loc
  let SB : Submonoid B := Algebra.algebraMapSubmonoid B S
  have hkill (a : A) (ha : a ∈ I) (m : loc) : algebraMap A Ag a • m = 0 := by
    refine LocalizedModule.induction_on (fun x s => ?_) m
    rw [← Localization.mk_one_eq_algebraMap, LocalizedModule.mk_smul_mk, one_mul]
    have hx : a • x = 0 := by
      rw [← IsScalarTower.algebraMap_smul B a x, Ideal.Quotient.algebraMap_eq,
        Ideal.Quotient.eq_zero_iff_mem.mpr ha, zero_smul]
    rw [hx, LocalizedModule.zero_mk]
  have htorLoc : Module.IsTorsionBySet Ag loc Ig := by
    rw [Module.isTorsionBySet_iff_subset_annihilator, SetLike.coe_subset_coe,
      Ideal.map_le_iff_le_comap]
    intro a ha
    rw [Ideal.mem_comap, Module.mem_annihilator]
    intro m
    exact hkill a ha m
  have hP : Module.IsTorsionBySet Ag Pg Ig := by
    intro m a
    apply (Shrink.linearEquiv Ag loc).injective
    rw [LinearEquiv.map_smul, map_zero]
    exact htorLoc (x := (Shrink.linearEquiv Ag loc) m) (a := a)
  refine ⟨hP, ?_⟩
  let : Module Bg Pg := Module.IsTorsionBySet.module hP
  let eShrinkAg : Pg ≃ₗ[Ag] loc := Shrink.linearEquiv Ag loc
  let eShrinkA : Pg ≃ₗ[A] loc := Shrink.linearEquiv A loc
  have : IsLocalization SB Bg := inferInstance
  let : Module B Pg := Module.compHom Pg (algebraMap B Bg)
  let : IsScalarTower B Bg Pg :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  -- Relate A-smul and Ag-smul on Pg via the two Shrink equivalences.
  have hA_eq_Ag (a : A) (x : Pg) : a • x = algebraMap A Ag a • x := by
    apply eShrinkAg.injective
    have h1 : eShrinkAg (a • x) = a • eShrinkAg x := by
      -- both Shrink equivs agree as functions
      change eShrinkA (a • x) = a • eShrinkA x
      exact eShrinkA.map_smul a x
    have h2 : eShrinkAg (algebraMap A Ag a • x) = algebraMap A Ag a • eShrinkAg x :=
      eShrinkAg.map_smul (algebraMap A Ag a) x
    have h3 : a • eShrinkAg x = algebraMap A Ag a • eShrinkAg x :=
      (IsScalarTower.algebraMap_smul Ag a (eShrinkAg x)).symm
    rw [h1, h2, h3]
  have : IsScalarTower A Ag Pg :=
    IsScalarTower.of_algebraMap_smul fun a x => (hA_eq_Ag a x).symm
  have : IsScalarTower A B Pg := by
    refine IsScalarTower.of_algebraMap_smul fun a x => ?_
    -- Goal: algebraMap A B a • x = a • x
    have hcomp : algebraMap A B a • x = algebraMap B Bg (algebraMap A B a) • x := rfl
    rw [hcomp, Ideal.Quotient.algebraMap_eq, Ideal.Quotient.algebraMap_quotient_map_quotient,
      Module.IsTorsionBySet.mk_smul hP, hA_eq_Ag]
  let mkA : P →ₗ[A] loc := LocalizedModule.mkLinearMap S P
  let f : P →ₗ[B] Pg :=
    { toFun := fun p => eShrinkAg.symm (LocalizedModule.mk p (1 : S))
      map_add' := fun p q => by
        have h := LocalizedModule.mk_add_mk (m1 := p) (m2 := q) (s1 := (1 : S)) (s2 := (1 : S))
        simp only [one_smul, mul_one] at h
        rw [← map_add eShrinkAg.symm, ← h]
      map_smul' := fun b p => by
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
        simp only [RingHom.id_apply]
        have hdom : (Ideal.Quotient.mk I a : B) • p = a • p := by
          rw [← Ideal.Quotient.algebraMap_eq, IsScalarTower.algebraMap_smul B a p]
        rw [hdom]
        have hmk : LocalizedModule.mk (a • p) (1 : S) =
            algebraMap A Ag a • LocalizedModule.mk p (1 : S) := by
          rw [← Localization.mk_one_eq_algebraMap, LocalizedModule.mk_smul_mk, one_mul]
        rw [hmk, eShrinkAg.symm.map_smul]
        set y := eShrinkAg.symm (LocalizedModule.mk p (1 : S))
        have hBg : (Ideal.Quotient.mk I a : B) • y =
            Ideal.Quotient.mk Ig (algebraMap A Ag a) • y := by
          have hcomp : (Ideal.Quotient.mk I a : B) • y =
              algebraMap B Bg (Ideal.Quotient.mk I a) • y := rfl
          rw [hcomp, Ideal.Quotient.algebraMap_quotient_map_quotient]
        have hAg : Ideal.Quotient.mk Ig (algebraMap A Ag a) • y =
            algebraMap A Ag a • y := Module.IsTorsionBySet.mk_smul hP _ _
        rw [hBg, hAg] }
  have hfA : f.restrictScalars A = eShrinkA.symm.toLinearMap ∘ₗ mkA := by
    ext p
    simp only [LinearMap.restrictScalars_apply, LinearMap.coe_comp,
      LinearEquiv.coe_toLinearMap, Function.comp_apply]
    rfl
  have : IsLocalizedModule S (eShrinkA.symm.toLinearMap ∘ₗ mkA) :=
    IsLocalizedModule.of_linearEquiv S mkA eShrinkA.symm
  have : IsLocalizedModule S (f.restrictScalars A) := by
    rw [hfA]
    infer_instance
  have : IsLocalizedModule SB f :=
    IsLocalizedModule.of_restrictScalars (A := B) (R := A) S f
  exact Module.Invertible.of_isLocalization (R := B) (M := P) (N := Pg) (A := Bg) SB f

end HodgeAtoms
