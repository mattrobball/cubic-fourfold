module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings

public section

namespace HodgeAtoms

universe u

open scoped ChangeOfRings
open CategoryTheory

/-- Extension of scalars along a faithfully flat ring map is faithful. -/
@[blueprint "extend_scalars_faithful_of_faithfully_flat"]
theorem extendScalars_faithful_of_faithfullyFlat
    {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    (hf : Module.FaithfullyFlat R S) :
    (ModuleCat.extendScalars (algebraMap R S)).Faithful where
  map_injective {M N} g₁ g₂ h := by
    apply ModuleCat.hom_bijective.injective
    -- Under the identification `extendScalars ≅ S ⊗[R] -`, `map g` corresponds to
    -- `ofHom (baseChange g)`.
    have hbc : g₁.hom.baseChange S = g₂.hom.baseChange S := by
      have e₁ := ModuleCat.extendScalarsAlgebraMapIso_hom_naturality (R := R) (S := S) g₁
      have e₂ := ModuleCat.extendScalarsAlgebraMapIso_hom_naturality (R := R) (S := S) g₂
      have key : (ModuleCat.extendScalarsAlgebraMapIso M).hom ≫ ModuleCat.ofHom (g₁.hom.baseChange S) =
          (ModuleCat.extendScalarsAlgebraMapIso M).hom ≫ ModuleCat.ofHom (g₂.hom.baseChange S) := by
        have hAB : ((ModuleCat.extendScalars (algebraMap R S)).map g₁ ≫
            (ModuleCat.extendScalarsAlgebraMapIso N).hom) =
            ((ModuleCat.extendScalars (algebraMap R S)).map g₂ ≫
              (ModuleCat.extendScalarsAlgebraMapIso N).hom) := by rw [h]
        rw [← e₁, ← e₂]
        exact hAB
      have this2 := congrArg (fun k => (ModuleCat.extendScalarsAlgebraMapIso M).inv ≫ k) key
      simp only [Iso.inv_hom_id_assoc] at this2
      exact congrArg ModuleCat.Hom.hom this2
    -- `baseChange = lTensor`, and `lTensor` is faithful since `S` is faithfully flat over `R`.
    have hvanish : LinearMap.lTensor S (g₁.hom - g₂.hom) = 0 := by
      have heq : g₁.hom.lTensor S = g₂.hom.lTensor S := by
        apply LinearMap.ext
        intro x
        have hbcx := congr_arg (fun f => f x) hbc
        rw [show ∀ f, LinearMap.baseChange S f x = f.lTensor S x from
          fun f => congr_fun (LinearMap.baseChange_eq_lTensor (A := S) (f := f)) x] at hbcx
        exact hbcx
      rw [LinearMap.lTensor_sub, heq]
      exact sub_self (LinearMap.lTensor S g₂.hom)
    have hsub := (Module.FaithfullyFlat.zero_iff_lTensor_zero (R := R) (M := S)
      (g₁.hom - g₂.hom)).mpr hvanish
    exact sub_eq_zero.mp hsub

end HodgeAtoms
