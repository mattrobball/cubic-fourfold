module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_descended_map_comp_public.ringedToposPastedPullbackComp
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.relative_dm_cotangent_descended_map_comp_public.ringedToposPastedPullbackComp

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

/-- Unfolding equation for the inverse of `ringedToposPastedPullbackComp`. -/
theorem ringedToposPastedPullbackComp_inv
    {D₁ D₂ D₃ : Type w} [SmallCategory D₁] [SmallCategory D₂] [SmallCategory D₃]
    {K₁ : GrothendieckTopology D₁} {K₂ : GrothendieckTopology D₂} {K₃ : GrothendieckTopology D₃}
    {B₁ : Sheaf K₁ CommRingCat.{w}} {B₂ : Sheaf K₂ CommRingCat.{w}} {B₃ : Sheaf K₃ CommRingCat.{w}}
    (p₁ : RingedToposMorphism B₁ B₂) (p₂ : RingedToposMorphism B₂ B₃)
    (pPa : RingedToposMorphism B₁ B₃)
    (σP : RingedToposMorphism.Iso pPa (p₁.comp p₂))
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B₁))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B₂))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B₃))]
    [(modulePullback B₁ B₂ p₁).Additive]
    [Functor.HasLeftDerivedFunctor
      ((modulePullback B₁ B₂ p₁).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
    [(modulePullback B₂ B₃ p₂).Additive]
    [Functor.HasLeftDerivedFunctor
      ((modulePullback B₂ B₃ p₂).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
    [(modulePullback B₁ B₃ (p₁.comp p₂)).Additive]
    [Functor.HasLeftDerivedFunctor
      ((modulePullback B₁ B₃ (p₁.comp p₂)).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
    [(modulePullback B₁ B₃ pPa).Additive]
    [Functor.HasLeftDerivedFunctor
      ((modulePullback B₁ B₃ pPa).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))] :
    (ringedToposPastedPullbackComp p₁ p₂ pPa σP).inv =
      (CategoryTheory.Sheaf.totalPullbackTwoMorphismComparison.{w} σP).hom ≫
        (CategoryTheory.Sheaf.totalPullbackCompositionComparison.{w} p₁ p₂).hom := by
  rfl

end HodgeAtoms.Stack
