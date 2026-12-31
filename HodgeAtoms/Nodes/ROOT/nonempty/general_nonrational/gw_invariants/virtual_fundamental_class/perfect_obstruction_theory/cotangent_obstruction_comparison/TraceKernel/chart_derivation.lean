module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.tensor_evaluation.api

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf CategoryTheory.Limits AlgebraicGeometry Opposite
open MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

local notation "Et" X => schemeObjectSite (ofAlgSpace X).toSchPseudofunctor

/-- The coefficient section corresponding to a map from differentials into
the ideal on the chart site, via the ordinary evaluation pairing. -/
def dmTraceKernel_chart_derivation
    {Y T P : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
    (hT : IsDeligneMumford T) (hP : IsDeligneMumford P)
    (fP : StackInGroupoids.Hom P Y) (πP : StackInGroupoids.Hom P T)
    (X : AlgSpace.{u}) (r : StackInGroupoids.Hom (ofAlgSpace X) P)
    (Ω : DifferentialStackModules Y) (J : DifferentialStackModules T)
    (hΩ : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)) Ω) :
    let hX := algebraicSpace_isDeligneMumford X
    let TY := (ihom Ω).obj (𝟙_ (DifferentialStackModules Y))
    let RC : Sheaf (Et X) CommRingCat.{u + 1} :=
      ⟨chartRealizationStructureRingPresheaf (ofAlgSpace X).toSchPseudofunctor,
        (Presheaf.isSheaf_iff_isSheaf_comp _ _ (forget₂ CommRingCat RingCat.{u + 1})).2
          (chartRealizationStructureRingPresheaf_isSheaf X)⟩
    let ΩX : SheafOfModules.{u + 1} (ringCatSheaf RC) :=
      (restrictModuleToSchemeCharts X).obj
        (dmModulePullbackObj hP hX r (dmModulePullbackObj hY hP fP Ω))
    let LX : SheafOfModules.{u + 1} (ringCatSheaf RC) :=
      dmTensorCoefficientOnSchemeCharts hY hT hP fP πP X r TY J
    let JX : SheafOfModules.{u + 1} (ringCatSheaf RC) :=
      (restrictModuleToSchemeCharts X).obj
        (dmModulePullbackObj hP hX r (dmModulePullbackObj hT hP πP J))
    (ΩX ⟶ JX) → (𝟙_ (SheafOfModules.{u + 1} (ringCatSheaf RC)) ⟶ LX) := by
  intro hX TY RC ΩX LX JX φ
  let ev : ΩX ⊗ LX ⟶ JX := dmTensorCoefficientEvaluation hY hT hP fP πP X r Ω J
  have : IsIso (MonoidalClosed.curry ev) :=
    isIso_curry_dmTensorCoefficientEvaluation hY hT hP fP πP X r Ω J hΩ
  exact MonoidalClosed.curry ((ρ_ ΩX).hom ≫ φ) ≫ inv (MonoidalClosed.curry ev)

/-- The evaluation equation characterizes this section. -/
theorem dmTraceKernel_chart_derivation_spec
    {Y T P : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
    (hT : IsDeligneMumford T) (hP : IsDeligneMumford P)
    (fP : StackInGroupoids.Hom P Y) (πP : StackInGroupoids.Hom P T)
    (X : AlgSpace.{u}) (r : StackInGroupoids.Hom (ofAlgSpace X) P)
    (Ω : DifferentialStackModules Y) (J : DifferentialStackModules T)
    (hΩ : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)) Ω) :
    let hX := algebraicSpace_isDeligneMumford X
    let TY := (ihom Ω).obj (𝟙_ (DifferentialStackModules Y))
    let RC : Sheaf (Et X) CommRingCat.{u + 1} :=
      ⟨chartRealizationStructureRingPresheaf (ofAlgSpace X).toSchPseudofunctor,
        (Presheaf.isSheaf_iff_isSheaf_comp _ _ (forget₂ CommRingCat RingCat.{u + 1})).2
          (chartRealizationStructureRingPresheaf_isSheaf X)⟩
    let ΩX : SheafOfModules.{u + 1} (ringCatSheaf RC) :=
      (restrictModuleToSchemeCharts X).obj
        (dmModulePullbackObj hP hX r (dmModulePullbackObj hY hP fP Ω))
    let LX : SheafOfModules.{u + 1} (ringCatSheaf RC) :=
      dmTensorCoefficientOnSchemeCharts hY hT hP fP πP X r TY J
    let JX : SheafOfModules.{u + 1} (ringCatSheaf RC) :=
      (restrictModuleToSchemeCharts X).obj
        (dmModulePullbackObj hP hX r (dmModulePullbackObj hT hP πP J))
    ∀ (φ : ΩX ⟶ JX) (σ : 𝟙_ (SheafOfModules.{u + 1} (ringCatSheaf RC)) ⟶ LX),
      σ = dmTraceKernel_chart_derivation hY hT hP fP πP X r Ω J hΩ φ ↔
        ΩX ◁ σ ≫ dmTensorCoefficientEvaluation hY hT hP fP πP X r Ω J =
          (ρ_ ΩX).hom ≫ φ := by
  intro hX TY RC ΩX LX JX φ σ
  let ev : ΩX ⊗ LX ⟶ JX := dmTensorCoefficientEvaluation hY hT hP fP πP X r Ω J
  have : IsIso (MonoidalClosed.curry ev) :=
    isIso_curry_dmTensorCoefficientEvaluation hY hT hP fP πP X r Ω J hΩ
  change σ = MonoidalClosed.curry ((ρ_ ΩX).hom ≫ φ) ≫ inv (MonoidalClosed.curry ev) ↔
    ΩX ◁ σ ≫ ev = (ρ_ ΩX).hom ≫ φ
  rw [← cancel_mono (MonoidalClosed.curry ev), Category.assoc, IsIso.inv_hom_id,
    Category.comp_id, ← MonoidalClosed.curry_natural_left]
  exact MonoidalClosed.curry_injective.eq_iff

end HodgeAtoms.Stack
