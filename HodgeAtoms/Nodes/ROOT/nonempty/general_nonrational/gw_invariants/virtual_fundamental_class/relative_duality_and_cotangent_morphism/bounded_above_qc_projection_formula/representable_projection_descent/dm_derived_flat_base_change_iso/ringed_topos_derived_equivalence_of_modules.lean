module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.CategoryTheory.Functor.Derived.LeftDerived
public import Mathlib.CategoryTheory.Functor.Derived.RightDerived
public import Mathlib.CategoryTheory.Functor.Derived.PointwiseLeftDerived
public import Mathlib.CategoryTheory.Functor.Derived.PointwiseRightDerived
public import TauCeti.Algebra.Homology.DerivedCategory.Equivalence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback_public.ringedToposTotalLeftPullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

@[expose] public section

open CategoryTheory Limits
open TauCeti.SheafOfModules (ringCatSheaf)

universe w u v w₁ w₂

namespace HodgeAtoms.Stack

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

/-- An equivalence of abelian categories is additive and preserves finite limits and finite
colimits. -/
theorem functor_additive_preservesFiniteLimits_preservesFiniteColimits_of_isEquivalence
    {A B : Type u} [Category.{v} A] [Category.{v} B] [Abelian A] [Abelian B]
    (F : A ⥤ B) [F.IsEquivalence] :
    F.Additive ∧ PreservesFiniteLimits F ∧ PreservesFiniteColimits F :=
  ⟨Functor.additive_of_preserves_binary_products _,
    @PreservesLimitsOfSize.preservesFiniteLimits.{0, 0} _ _ _ _ _
      F.asEquivalence.symm.toAdjunction.rightAdjoint_preservesLimits,
    @PreservesColimitsOfSize.preservesFiniteColimits.{0, 0} _ _ _ _ _
      F.asEquivalence.toAdjunction.leftAdjoint_preservesColimits⟩

/-- The termwise derived action of an equivalence of abelian categories on unbounded derived
categories is an equivalence. -/
theorem isEquivalence_mapDerivedCategory_of_isEquivalence
    {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w₁} A]
    {B : Type u} [Category.{v} B] [Abelian B] [HasDerivedCategory.{w₂} B]
    (F : A ⥤ B) [F.IsEquivalence] [F.Additive] :
    F.mapDerivedCategory.IsEquivalence := by
  haveI hAddInv : F.asEquivalence.inverse.Additive :=
    (functor_additive_preservesFiniteLimits_preservesFiniteColimits_of_isEquivalence
      F.asEquivalence.inverse).1
  let e : A ≌ B := F.asEquivalence
  haveI he : e.functor.Additive := ‹F.Additive›
  have h : e.mapDerivedCategory.functor.IsEquivalence := inferInstance
  rwa [Equivalence.mapDerivedCategory_functor] at h

variable {C D : Type w} [Category.{w} C] [Category.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify K AddCommGrpCat.{w}]
  [K.WEqualsLocallyBijective AddCommGrpCat.{w}]

/-- The total left derived functor of the degreewise module pullback of a ringed-topos
morphism whose module pullback is an equivalence of module categories is an equivalence of
derived categories. This is the left-derived mate of the exact-functor model, which is an
equivalence because it is the termwise derived action of the equivalence. -/
theorem ringedToposTotalLeftPullback_isEquivalence_of_modulePullback_isEquivalence
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    (φ : CategoryTheory.Sheaf.RingedToposMorphism R S)
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
    [(CategoryTheory.Sheaf.modulePullback R S φ).IsEquivalence] :
    (CategoryTheory.Sheaf.ringedToposTotalLeftPullback R S φ).IsEquivalence := by
  let F := CategoryTheory.Sheaf.modulePullback R S φ
  obtain ⟨hAdd, hLim, hCol⟩ :=
    functor_additive_preservesFiniteLimits_preservesFiniteColimits_of_isEquivalence F
  letI := hAdd
  letI := hLim
  letI := hCol
  let F₁ := F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh
  have hSpec := CategoryTheory.Sheaf.modulePullback_preserves_kflat_and_quasi_iso R S φ
  obtain ⟨hKAdd, hKFlat, hKLeft⟩ := hSpec
  letI : F₁.HasLeftDerivedFunctor
      (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ)) := hKLeft
  haveI hF : F.mapDerivedCategory.IsEquivalence :=
    isEquivalence_mapDerivedCategory_of_isEquivalence F
  haveI hLRF : F.mapDerivedCategory.IsLeftDerivedFunctor F.mapDerivedCategoryFactorsh.hom
      (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ)) :=
    Functor.isLeftDerivedFunctor_of_inverts
      (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ))
      F.mapDerivedCategory F.mapDerivedCategoryFactorsh
  have e := Functor.leftDerivedUnique
    (F₁.totalLeftDerived DerivedCategory.Qh
      (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ)))
    F.mapDerivedCategory
    F.mapDerivedCategoryFactorsh.hom
    (F₁.totalLeftDerivedCounit DerivedCategory.Qh
      (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ)))
    (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ))
  have hDef : CategoryTheory.Sheaf.ringedToposTotalLeftPullback R S φ
      = F₁.totalLeftDerived DerivedCategory.Qh
        (HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf R)) (ComplexShape.up ℤ)) := rfl
  rw [hDef]
  exact Functor.isEquivalence_of_iso e

/-- The total right derived functor of the degreewise module direct image of a ringed-topos
morphism whose module direct image is an equivalence of module categories is an equivalence of
derived categories. This is the right-derived mate of the exact-functor model, which is an
equivalence because it is the termwise derived action of the equivalence. -/
theorem unboundedTotalDirectImage_isEquivalence_of_moduleDirectImage_isEquivalence
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    (φ : CategoryTheory.Sheaf.RingedToposMorphism R S)
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
    [_hAdd : (CategoryTheory.Sheaf.moduleDirectImage φ).Additive]
    [(CategoryTheory.Sheaf.moduleDirectImage φ).IsEquivalence] :
    (unboundedTotalDirectImage φ).IsEquivalence := by
  let F := CategoryTheory.Sheaf.moduleDirectImage φ
  obtain ⟨hAdd, hLim, hCol⟩ :=
    functor_additive_preservesFiniteLimits_preservesFiniteColimits_of_isEquivalence F
  letI := hAdd
  letI := hLim
  letI := hCol
  let F₀ := F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q
  have hDerivedExists := hasRightDerived_of_kInjectiveReplacement φ
    (fun X => unbounded_k_injective_replacement D K (ringCatSheaf S) X)
  obtain ⟨hDAdd, hD⟩ := hDerivedExists
  letI : F₀.HasRightDerivedFunctor
      (HomologicalComplex.quasiIso (SheafOfModules.{w} (ringCatSheaf S)) (ComplexShape.up ℤ)) := hD
  haveI hF : F.mapDerivedCategory.IsEquivalence :=
    isEquivalence_mapDerivedCategory_of_isEquivalence F
  haveI hRRF : F.mapDerivedCategory.IsRightDerivedFunctor F.mapDerivedCategoryFactors.inv
      (HomologicalComplex.quasiIso (SheafOfModules.{w} (ringCatSheaf S)) (ComplexShape.up ℤ)) :=
    Functor.isRightDerivedFunctor_of_inverts
      (HomologicalComplex.quasiIso (SheafOfModules.{w} (ringCatSheaf S)) (ComplexShape.up ℤ))
      F.mapDerivedCategory F.mapDerivedCategoryFactors
  have e := Functor.rightDerivedUnique F.mapDerivedCategory
    (F₀.totalRightDerived DerivedCategory.Q
      (HomologicalComplex.quasiIso (SheafOfModules.{w} (ringCatSheaf S)) (ComplexShape.up ℤ)))
    F.mapDerivedCategoryFactors.inv
    (F₀.totalRightDerivedUnit DerivedCategory.Q
      (HomologicalComplex.quasiIso (SheafOfModules.{w} (ringCatSheaf S)) (ComplexShape.up ℤ)))
    (HomologicalComplex.quasiIso (SheafOfModules.{w} (ringCatSheaf S)) (ComplexShape.up ℤ))
  have hDef : unboundedTotalDirectImage φ
      = F₀.totalRightDerived DerivedCategory.Q
        (HomologicalComplex.quasiIso (SheafOfModules.{w} (ringCatSheaf S)) (ComplexShape.up ℤ)) := rfl
  rw [hDef]
  exact Functor.isEquivalence_of_iso e

end HodgeAtoms.Stack
