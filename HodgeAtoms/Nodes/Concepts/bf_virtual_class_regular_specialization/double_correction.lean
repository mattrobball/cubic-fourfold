module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Homology.HomologicalComplex.Double
public import StacksFrontier.Algebra.Homology.DoubleProjectionSign
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import StacksFrontier.Deformation.AlgebraExtension.NaiveCotangentExt

public section

open CategoryTheory HomologicalComplex CategoryTheory.Pretriangulated
open Stacks.CochainComplex

namespace HodgeAtoms.Stack

universe u v w
variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
  {A B M N : C}
local notation "hrel" => Stacks.ComplexShape.upIntRelNegOneZero

/-- The ambiguity in lifting a map with prescribed projection is realized
by a map of complexes which vanishes in degree minus one. -/
theorem regularSpecialization_doubleCorrection (δ : A ⟶ B) (d : M ⟶ N)
    (k : DerivedCategory.Q.obj (double δ hrel) ⟶ (DerivedCategory.singleFunctor C 0).obj N) :
    ∃ (v : B ⟶ N) (h : (0 : A ⟶ M) ≫ d = δ ≫ v),
      DerivedCategory.Q.map (doubleMap hrel (by decide) 0 v h) = k ≫ doubleInclQ d hrel := by
  let S := DerivedCategory.singleFunctor C 0
  -- Step 1: `doubleInclQ f` is induced by the complex-level inclusion `doubleι₁ f`.
  have hI : ∀ {X₀ X₁ : C} (f : X₀ ⟶ X₁),
      doubleInclQ f hrel = DerivedCategory.Q.map (doubleι₁ f hrel (by decide)) := by
    intro X₀ X₁ f
    have hcomp : doubleι₁ f hrel (by decide) ≫ doubleToMappingCone f hrel =
        CochainComplex.mappingCone.inr ((single C (ComplexShape.up ℤ) 0).map f) := by
      apply from_single_hom_ext
      simp [doubleToMappingCone, doubleι₁_f₁]
    have hhom : (doubleIsoMappingCone f hrel).hom = doubleToMappingCone f hrel := rfl
    refine (cancel_mono (DerivedCategory.Q.mapIso (doubleIsoMappingCone f hrel)).hom).mp ?_
    rw [doubleInclQ, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      Functor.mapIso_hom, hhom, ← Functor.map_comp, hcomp]
  -- Step 2: choose `v` lifting `doubleInclQ δ ≫ k`; then `δ ≫ v = 0`.
  obtain ⟨v, hv⟩ := S.map_surjective (doubleInclQ δ hrel ≫ k)
  have hδv : δ ≫ v = 0 := by
    have h0 : S.map δ ≫ doubleInclQ δ hrel = 0 :=
      comp_distTriang_mor_zero₁₂ _ (doubleTriangleQ_distinguished δ hrel)
    apply S.map_injective
    rw [Functor.map_comp, hv, ← Category.assoc, h0, Limits.zero_comp]
    simp
  have h : (0 : A ⟶ M) ≫ d = δ ≫ v := by simp [hδv]
  -- Step 3: the complex-level map `β` with components `0` in degree `-1` and `v` in degree `0`.
  let β : double δ hrel ⟶ (single C (ComplexShape.up ℤ) 0).obj N :=
    mkHomFromDouble hrel (by decide) 0
      (v ≫ (singleObjXSelf (ComplexShape.up ℤ) 0 N).inv)
      (by rw [← Category.assoc, hδv]; simp) (fun j _ => by simp [single_obj_d])
  have hβS : doubleInclQ δ hrel ≫ DerivedCategory.Q.map β = S.map v := by
    have hιβ : doubleι₁ δ hrel (by decide) ≫ β =
        (single C (ComplexShape.up ℤ) 0).map v := by
      apply from_single_hom_ext
      simp [β, doubleι₁_f₁, single_map_f_self]
    rw [hI δ, ← Functor.map_comp, hιβ]
    exact DerivedCategory.Q_map_single_map C 0 v
  -- Step 4: `Q.map β = k`, by exactness of the `δ` triangle and vanishing of the shifted term.
  have hβk : DerivedCategory.Q.map β = k := by
    set hk : DerivedCategory.Q.obj (double δ hrel) ⟶
      DerivedCategory.Q.obj ((single C (ComplexShape.up ℤ) 0).obj N) := k with hkdef
    have hzero : doubleInclQ δ hrel ≫ (DerivedCategory.Q.map β - hk) = 0 := by
      rw [Preadditive.comp_sub, hβS, hkdef, ← hv, sub_self]
    obtain ⟨g, hg⟩ := Triangle.yoneda_exact₃ _ (doubleTriangleQ_distinguished δ hrel) _ hzero
    rw [Stacks.Deformation.AlgebraExtension.singleFunctor_shift_hom_eq_zero A N g,
      Limits.comp_zero] at hg
    have hbk : DerivedCategory.Q.map β = hk := sub_eq_zero.mp hg
    rwa [hkdef] at hbk
  -- Step 5: `β ≫ doubleι₁ d = doubleMap 0 v h` at the complex level; apply `Q.map`.
  have hβd : β ≫ doubleι₁ d hrel (by decide) = doubleMap hrel (by decide) 0 v h := by
    apply from_double_hom_ext <;> simp [β, doubleι₁_f₁]
  refine ⟨v, h, ?_⟩
  rw [← hβd, Functor.map_comp, hI d, hβk]

end HodgeAtoms.Stack
