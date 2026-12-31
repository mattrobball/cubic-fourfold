module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.truncated_equivariant_obstruction_theory
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_biprod_fst
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_biprod_snd
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.obstruction_bundle_summand.dual_biprod_iso
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map.additive.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chern_operations_compatible.split_modules

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Limits
open scoped Bicategory Pseudofunctor.StrongTrans MonoidalCategory

namespace HodgeAtoms

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- An object which is a sum of two duals is the dual of the sum, compatibly with the restrictions of
functionals to the summands, and maps to that dual are determined by those restrictions. -/
theorem exists_dual_biprod_iso {C : Type*} [Category C] [MonoidalCategory C] [MonoidalClosed C]
    [Preadditive C] [MonoidalPreadditive C] [HasBinaryBiproducts C] {A P X M N : C}
    (f : X ⟶ M) (g : X ⟶ N) [IsIso (biprod.lift f g)]
    (e : M ≅ (ihom A).obj (𝟙_ C)) (c : N ≅ (ihom P).obj (𝟙_ C)) :
    ∃ u : X ≅ (ihom (A ⊞ P)).obj (𝟙_ C),
      f ≫ e.hom = u.hom ≫ (MonoidalClosed.pre (biprod.inl : A ⟶ A ⊞ P)).app (𝟙_ C) ∧
      g ≫ c.hom = u.hom ≫ (MonoidalClosed.pre (biprod.inr : P ⟶ A ⊞ P)).app (𝟙_ C) ∧
      ∀ {T : C} (a b : T ⟶ (ihom (A ⊞ P)).obj (𝟙_ C)),
        a ≫ (MonoidalClosed.pre (biprod.inl : A ⟶ A ⊞ P)).app (𝟙_ C) =
          b ≫ (MonoidalClosed.pre (biprod.inl : A ⟶ A ⊞ P)).app (𝟙_ C) →
        a ≫ (MonoidalClosed.pre (biprod.inr : P ⟶ A ⊞ P)).app (𝟙_ C) =
          b ≫ (MonoidalClosed.pre (biprod.inr : P ⟶ A ⊞ P)).app (𝟙_ C) → a = b := by
  obtain ⟨D, h1, h2, -, -⟩ := ihomBiprodDualIso A P
  refine ⟨asIso (biprod.lift f g) ≪≫ biprod.mapIso e c ≪≫ D.symm, ?_, ?_, ?_⟩
  · rw [← h1]; simp
  · rw [← h2]; simp
  · intro T a b ha hb
    rw [← h1, ← Category.assoc, ← Category.assoc] at ha
    rw [← h2, ← Category.assoc, ← Category.assoc] at hb
    exact (cancel_mono D.hom).mp (biprod.hom_ext _ _ ha hb)

/-- The etale restriction of a sum of bundles is the sum of the restrictions, by the two projections. -/
theorem isIso_lift_toEtale_biprod {X : StackInGroupoids.{0}} (M N : StackFiniteLocallyFreeModule X) :
    IsIso (biprod.lift
      ((SheafOfModules.restrictScalars (structureSheafComparison X).hom).map
        (stackFiniteLocallyFree_toEtaleMap (stackFiniteLocallyFree_biprod_fst M N)))
      ((SheafOfModules.restrictScalars (structureSheafComparison X).hom).map
        (stackFiniteLocallyFree_toEtaleMap (stackFiniteLocallyFree_biprod_snd M N)))) := by
  obtain ⟨i, s, h1, h2, h3, h4⟩ := stackFiniteLocallyFree_biprod_splitting M N
  have hs0 : s ≫ stackFiniteLocallyFree_biprod_snd M N = 0 := by
    have h0 : (s ≫ stackFiniteLocallyFree_biprod_snd M N) ≫ i = 0 := by
      have h4' := congrArg (fun φ => s ≫ φ) h4
      simpa [← Category.assoc, h2] using h4'
    calc s ≫ stackFiniteLocallyFree_biprod_snd M N
        = (s ≫ stackFiniteLocallyFree_biprod_snd M N) ≫ i ≫
            stackFiniteLocallyFree_biprod_snd M N := by simp [h1]
      _ = 0 := by rw [← Category.assoc, h0]; simp
  have hid : stackFiniteLocallyFree_biprod_fst M N ≫ s + stackFiniteLocallyFree_biprod_snd M N ≫ i =
      𝟙 (stackFiniteLocallyFree_biprod M N).carrier := by
    rw [add_comm]; exact h4
  refine ⟨biprod.desc
    ((SheafOfModules.restrictScalars (structureSheafComparison X).hom).map (stackFiniteLocallyFree_toEtaleMap s))
    ((SheafOfModules.restrictScalars (structureSheafComparison X).hom).map (stackFiniteLocallyFree_toEtaleMap i)),
    ?_, ?_⟩
  · rw [biprod.lift_desc, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_add,
      ← stackFiniteLocallyFree_toEtaleMap_comp, ← stackFiniteLocallyFree_toEtaleMap_comp,
      ← stackFiniteLocallyFree_toEtaleMap_add, hid, stackFiniteLocallyFree_toEtaleMap_id,
      CategoryTheory.Functor.map_id]
  · apply biprod.hom_ext' <;> apply biprod.hom_ext <;>
      simp [← Functor.map_comp, ← stackFiniteLocallyFree_toEtaleMap_comp, h1, h2, h3, hs0,
        stackFiniteLocallyFree_toEtaleMap_id, stackFiniteLocallyFree_toEtaleMap_zero]

/-- Identify two bundles on the etale site with the duals of `A` and `P`. Then their sum is identified
with the dual of `A ⊞ P`, compatibly with the projections. If a map to the first bundle is dual to `d`,
its lift with zero second component is dual to `d` extended by zero. -/
theorem exists_toEtale_biprod_dual {X : StackInGroupoids.{0}} {M N M₀ : StackFiniteLocallyFreeModule X}
    {A P B : DifferentialStackModules X} (d : A ⟶ B)
    (e : (SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj
      (stackFiniteLocallyFree_toEtale M) ≅ A.dual)
    (c : (SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj
      (stackFiniteLocallyFree_toEtale N) ≅ P.dual)
    (b : (SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj
      (stackFiniteLocallyFree_toEtale M₀) ≅ B.dual)
    (δ : M₀.carrier ⟶ M.carrier) (δ' : M₀.carrier ⟶ (stackFiniteLocallyFree_biprod M N).carrier)
    (h1 : δ' ≫ stackFiniteLocallyFree_biprod_fst M N = δ)
    (h2 : δ' ≫ stackFiniteLocallyFree_biprod_snd M N = 0)
    (hd : (SheafOfModules.restrictScalars (structureSheafComparison X).hom).map
        (stackFiniteLocallyFree_toEtaleMap δ) ≫ e.hom =
      b.hom ≫ (MonoidalClosed.pre d).app (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing X.toSchPseudofunctor)))) :
    ∃ u : (SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj
        (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_biprod M N)) ≅ (A ⊞ P).dual,
      (SheafOfModules.restrictScalars (structureSheafComparison X).hom).map
          (stackFiniteLocallyFree_toEtaleMap (stackFiniteLocallyFree_biprod_fst M N)) ≫ e.hom =
        u.hom ≫ (MonoidalClosed.pre (biprod.inl : A ⟶ A ⊞ P)).app
          (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf
            (structureSheafCommRing X.toSchPseudofunctor))) ∧
      (SheafOfModules.restrictScalars (structureSheafComparison X).hom).map
          (stackFiniteLocallyFree_toEtaleMap (stackFiniteLocallyFree_biprod_snd M N)) ≫ c.hom =
        u.hom ≫ (MonoidalClosed.pre (biprod.inr : P ⟶ A ⊞ P)).app
          (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf
            (structureSheafCommRing X.toSchPseudofunctor))) ∧
      (SheafOfModules.restrictScalars (structureSheafComparison X).hom).map
          (stackFiniteLocallyFree_toEtaleMap δ') ≫ u.hom =
        b.hom ≫ (MonoidalClosed.pre (biprod.desc d 0 : A ⊞ P ⟶ B)).app
          (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf
            (structureSheafCommRing X.toSchPseudofunctor))) := by
  have := isIso_lift_toEtale_biprod M N
  have hpre0 : ∀ {Y Z : DifferentialStackModules X},
      (MonoidalClosed.pre (0 : Y ⟶ Z)).app
        (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf
          (structureSheafCommRing X.toSchPseudofunctor))) = 0 := by
    intro Y Z
    apply MonoidalClosed.uncurry_injective
    simp [MonoidalClosed.uncurry_pre, MonoidalClosed.uncurry_eq]
  have hpc : ∀ {Y Z T : DifferentialStackModules X} (f : Y ⟶ Z) (g : Z ⟶ T),
      (MonoidalClosed.pre g).app
        (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf
          (structureSheafCommRing X.toSchPseudofunctor))) ≫
        (MonoidalClosed.pre f).app
        (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf
          (structureSheafCommRing X.toSchPseudofunctor))) =
      (MonoidalClosed.pre (f ≫ g)).app
        (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf
          (structureSheafCommRing X.toSchPseudofunctor))) := by
    intro Y Z T f g
    rw [MonoidalClosed.pre_map]
    rfl
  obtain ⟨u, hu1, hu2, huniq⟩ := exists_dual_biprod_iso
    ((SheafOfModules.restrictScalars (structureSheafComparison X).hom).map
      (stackFiniteLocallyFree_toEtaleMap (stackFiniteLocallyFree_biprod_fst M N)))
    ((SheafOfModules.restrictScalars (structureSheafComparison X).hom).map
      (stackFiniteLocallyFree_toEtaleMap (stackFiniteLocallyFree_biprod_snd M N))) e c
  refine ⟨u, hu1, hu2, huniq _ _ ?_ ?_⟩
  · refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (_ ≫ ·) hu1.symm).trans ?_
    rw [← Functor.map_comp_assoc, ← stackFiniteLocallyFree_toEtaleMap_comp, h1, hd]
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    exact congrArg (b.hom ≫ ·) ((hpc _ _).trans (by rw [biprod.inl_desc])).symm
  · refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (_ ≫ ·) hu2.symm).trans ?_
    rw [← Functor.map_comp_assoc, ← stackFiniteLocallyFree_toEtaleMap_comp, h2,
      stackFiniteLocallyFree_toEtaleMap_zero, Functor.map_zero, zero_comp]
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine Eq.trans ?_ (congrArg (b.hom ≫ ·) ((hpc _ _).trans (by rw [biprod.inr_desc]))).symm
    rw [hpre0, comp_zero]

end HodgeAtoms
