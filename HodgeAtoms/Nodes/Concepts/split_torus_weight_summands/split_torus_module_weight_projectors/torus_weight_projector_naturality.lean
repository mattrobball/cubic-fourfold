module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight

public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors_public.moduleWeightProjector
public import Mathlib.Algebra.Homology.ShortComplex.Linear
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors_public.moduleWeightProjector.api

public noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

set_option warn.classDefReducibility false in
attribute [local instance] HodgeAtoms.Stack.smallEtaleHasDerivedCategory _root_.Child1

private theorem dmModuleWeightProjectorOfProjFormula_natural {Z X : StackInGroupoids.{u}}
    (r : ℕ) (p : StackInGroupoids.Hom Z X) (hX : IsDeligneMumford X) (hZ : IsDeligneMumford Z)
    (pf : StackProjectionFormulaData p hX hZ (groupAlgebraSheaf X r))
    {M₁ M₂ : DifferentialStackModules X}
    (hm₁ : (SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))) M₁)
    (hm₂ : (SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))) M₂)
    (α₁ : (dmModulePullback p hX hZ).obj M₁ ⟶ (dmModulePullback p hX hZ).obj M₁)
    (α₂ : (dmModulePullback p hX hZ).obj M₂ ⟶ (dmModulePullback p hX hZ).obj M₂)
    (g : M₁ ⟶ M₂)
    (hα : (dmModulePullback p hX hZ).map g ≫ α₂ = α₁ ≫ (dmModulePullback p hX hZ).map g)
    (χ : TauCeti.SplitTorus.characterGroup (Fin r)) :
    g ≫ dmModuleWeightProjectorOfProjFormula r p hX hZ pf M₂ hm₂ α₂ χ =
      dmModuleWeightProjectorOfProjFormula r p hX hZ pf M₁ hm₁ α₁ χ ≫ g := by
  have hcoact :
      g ≫ dmModuleCoaction p hX hZ M₂ α₂ =
        dmModuleCoaction p hX hZ M₁ α₁ ≫
          (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism p hX hZ)).map
            ((dmModulePullback p hX hZ).map g) := by
    rw [dmModuleCoaction_def, dmModuleCoaction_def]
    exact (dmModulePullbackAdj p hX hZ).homEquiv_naturality_left_square
      g α₂ α₁ ((dmModulePullback p hX hZ).map g) hα
  have hproj :
      g ≫ dmModuleCoactionOfProjFormula r p hX hZ pf M₂ hm₂ α₂ =
        dmModuleCoactionOfProjFormula r p hX hZ pf M₁ hm₁ α₁ ≫
          (𝟙 (groupAlgebraSheaf X r) ⊗ₘ g) := by
    rw [dmModuleCoactionOfProjFormula_def, dmModuleCoactionOfProjFormula_def]
    calc
      g ≫ dmModuleCoaction p hX hZ M₂ α₂ ≫ (pf.moduleProjectionIso M₂ hm₂).hom
          = (g ≫ dmModuleCoaction p hX hZ M₂ α₂) ≫ (pf.moduleProjectionIso M₂ hm₂).hom := by
              rw [Category.assoc]
      _ = (dmModuleCoaction p hX hZ M₁ α₁ ≫
            (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism p hX hZ)).map
              ((dmModulePullback p hX hZ).map g)) ≫
            (pf.moduleProjectionIso M₂ hm₂).hom := by
              rw [hcoact]
      _ = dmModuleCoaction p hX hZ M₁ α₁ ≫
            ((Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism p hX hZ)).map
              ((dmModulePullback p hX hZ).map g) ≫
            (pf.moduleProjectionIso M₂ hm₂).hom) := by
              rw [Category.assoc]
      _ = dmModuleCoaction p hX hZ M₁ α₁ ≫
            ((pf.moduleProjectionIso M₁ hm₁).hom ≫
              (𝟙 (groupAlgebraSheaf X r) ⊗ₘ g)) := by
              rw [pf.moduleProjectionIso_natural hm₁ hm₂ g]
      _ = (dmModuleCoaction p hX hZ M₁ α₁ ≫ (pf.moduleProjectionIso M₁ hm₁).hom) ≫
            (𝟙 (groupAlgebraSheaf X r) ⊗ₘ g) := by
              rw [Category.assoc]
  have hcoord :
      (𝟙 (groupAlgebraSheaf X r) ⊗ₘ g) ≫ groupAlgebraCoordApply r M₂ χ =
        groupAlgebraCoordApply r M₁ χ ≫ g := by
    rw [groupAlgebraCoordApply_def, groupAlgebraCoordApply_def]
    calc
      (𝟙 (groupAlgebraSheaf X r) ⊗ₘ g) ≫
            ((groupAlgebraCoordProj X r χ ▷ M₂) ≫ (λ_ M₂).hom)
          = ((groupAlgebraSheaf X r ◁ g) ≫
              (groupAlgebraCoordProj X r χ ▷ M₂)) ≫ (λ_ M₂).hom := by
              rw [MonoidalCategory.id_tensorHom, Category.assoc]
      _ = ((groupAlgebraCoordProj X r χ ▷ M₁) ≫
              (𝟙_ (DifferentialStackModules X) ◁ g)) ≫ (λ_ M₂).hom := by
              exact congrArg (· ≫ (λ_ M₂).hom)
                (MonoidalCategory.whisker_exchange (groupAlgebraCoordProj X r χ) g)
      _ = (groupAlgebraCoordProj X r χ ▷ M₁) ≫
              ((𝟙_ (DifferentialStackModules X) ◁ g) ≫ (λ_ M₂).hom) := by
              rw [Category.assoc]
      _ = (groupAlgebraCoordProj X r χ ▷ M₁) ≫ ((λ_ M₁).hom ≫ g) := by
              rw [MonoidalCategory.leftUnitor_naturality]
      _ = ((groupAlgebraCoordProj X r χ ▷ M₁) ≫ (λ_ M₁).hom) ≫ g := by
              rw [Category.assoc]
  rw [dmModuleWeightProjectorOfProjFormula_def, dmModuleWeightProjectorOfProjFormula_def]
  calc
    g ≫ (dmModuleCoactionOfProjFormula r p hX hZ pf M₂ hm₂ α₂ ≫
          groupAlgebraCoordApply r M₂ χ)
        = (g ≫ dmModuleCoactionOfProjFormula r p hX hZ pf M₂ hm₂ α₂) ≫
            groupAlgebraCoordApply r M₂ χ := by
            rw [Category.assoc]
    _ = (dmModuleCoactionOfProjFormula r p hX hZ pf M₁ hm₁ α₁ ≫
          (𝟙 (groupAlgebraSheaf X r) ⊗ₘ g)) ≫
          groupAlgebraCoordApply r M₂ χ := by
            rw [hproj]
    _ = dmModuleCoactionOfProjFormula r p hX hZ pf M₁ hm₁ α₁ ≫
          ((𝟙 (groupAlgebraSheaf X r) ⊗ₘ g) ≫
            groupAlgebraCoordApply r M₂ χ) := by
            rw [Category.assoc]
    _ = dmModuleCoactionOfProjFormula r p hX hZ pf M₁ hm₁ α₁ ≫
          (groupAlgebraCoordApply r M₁ χ ≫ g) := by
            rw [hcoord]
    _ = (dmModuleCoactionOfProjFormula r p hX hZ pf M₁ hm₁ α₁ ≫
          groupAlgebraCoordApply r M₁ χ) ≫ g := by
            rw [Category.assoc]

private theorem torusWeight_projectorNaturality_step {Z X : StackInGroupoids.{u}} (r : ℕ)
    (p a : StackInGroupoids.Hom Z X) (hX : IsDeligneMumford X) (hZ : IsDeligneMumford Z)
    (hpa : a = p)
    (pf : StackProjectionFormulaData p hX hZ (groupAlgebraSheaf X r))
    {M₁ M₂ : DifferentialStackModules X}
    (hm₁ : (SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))) M₁)
    (hm₂ : (SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))) M₂)
    (φ₁ : (dmModulePullback p hX hZ).obj M₁ ⟶ (dmModulePullback a hX hZ).obj M₁)
    (φ₂ : (dmModulePullback p hX hZ).obj M₂ ⟶ (dmModulePullback a hX hZ).obj M₂)
    (g : M₁ ⟶ M₂)
    (hlin : (dmModulePullback p hX hZ).map g ≫ φ₂ =
      φ₁ ≫ (dmModulePullback a hX hZ).map g)
    (χ : TauCeti.SplitTorus.characterGroup (Fin r)) :
    let c := dmModulePullbackCongr hX hZ hpa
    g ≫ dmModuleWeightProjectorOfProjFormula r p hX hZ pf M₂ hm₂
        (φ₂ ≫ c.hom.app M₂) χ =
      dmModuleWeightProjectorOfProjFormula r p hX hZ pf M₁ hm₁
        (φ₁ ≫ c.hom.app M₁) χ ≫ g := by
  let c := dmModulePullbackCongr hX hZ hpa
  refine dmModuleWeightProjectorOfProjFormula_natural r p hX hZ pf hm₁ hm₂
    (φ₁ ≫ c.hom.app M₁) (φ₂ ≫ c.hom.app M₂) g ?_ χ
  calc
    (dmModulePullback p hX hZ).map g ≫ (φ₂ ≫ c.hom.app M₂)
        = ((dmModulePullback p hX hZ).map g ≫ φ₂) ≫ c.hom.app M₂ := by
            rw [Category.assoc]
    _ = (φ₁ ≫ (dmModulePullback a hX hZ).map g) ≫ c.hom.app M₂ := by
            rw [hlin]
    _ = φ₁ ≫ ((dmModulePullback a hX hZ).map g ≫ c.hom.app M₂) := by
            rw [Category.assoc]
    _ = φ₁ ≫ (c.hom.app M₁ ≫ (dmModulePullback p hX hZ).map g) := by
            rw [c.hom.naturality g]
    _ = (φ₁ ≫ c.hom.app M₁) ≫ (dmModulePullback p hX hZ).map g := by
            rw [Category.assoc]

@[blueprint "torus_weight_projector_naturality"]
theorem torusWeight_projectorNaturality {S : Scheme.{u}} (r : ℕ)
    (Y : StackInGroupoidsOn.{u + 1, u, u, u + 1} (Scheme.fppfTopology.over S))
    (hY : IsDeligneMumford (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X) :
    let T := splitTorusOver S (ULift.{u} (Fin r))
    let YOver := StackOver.ofSlice Y.val Y.property.1 Y.property.2
    let hTY := groupSchemeActionProduct_isDeligneMumford T YOver hY
    let hTTY := groupSchemeActionTriple_isDeligneMumford T YOver hY
    let RY := structureSheafCommRing YOver.X.toSchPseudofunctor
    let act := trivialDmStackGroupAction T Y
    (∀ {H₁ H₂ : DifferentialStackModules YOver.X}
        (h₁ : (SheafOfModules.isQuasicoherent (ringCatSheaf RY)) H₁)
        (h₂ : (SheafOfModules.isQuasicoherent (ringCatSheaf RY)) H₂)
        (lin₁ : DmStackModuleLinearization S T.X hY act hTY hTTY H₁)
        (lin₂ : DmStackModuleLinearization S T.X hY act hTY hTTY H₂)
        (f : H₁ ⟶ H₂),
        IsEquivariantModuleHom r Y hY lin₁ lin₂ f →
        ∀ χ : TauCeti.SplitTorus.characterGroup (Fin r),
          f ≫ moduleWeightProjector r Y hY H₂ h₂ lin₂ χ =
            moduleWeightProjector r Y hY H₁ h₁ lin₁ χ ≫ f) := by
  intro T YOver hTY hTTY RY act H₁ H₂ h₁ h₂ lin₁ lin₂ f hf χ
  let Y' : StackOver S := ⟨YOver.X, YOver.toBase⟩
  let hTY' := groupSchemeActionProduct_isDeligneMumford T Y' hY
  let p : StackInGroupoids.Hom (groupSchemeActionProduct T.X Y').X YOver.X :=
    groupSchemeActionProjectionPseudofunctor T.X Y'
  calc
    f ≫ moduleWeightProjector r Y hY H₂ h₂ lin₂ χ
        = f ≫ dmModuleWeightProjectorOfProjFormula r p hY hTY'
            (splitTorusProjectionFormula r Y' hY) H₂ h₂
            (lin₂.lin.hom ≫ (dmModulePullbackCongr hY hTY'
              (trivialDmStackGroupAction_smul_eq_proj T Y)).hom.app H₂) χ :=
          congrArg (f ≫ ·) (moduleWeightProjector_def r Y hY H₂ h₂ lin₂ χ)
    _ = dmModuleWeightProjectorOfProjFormula r p hY hTY'
            (splitTorusProjectionFormula r Y' hY) H₁ h₁
            (lin₁.lin.hom ≫ (dmModulePullbackCongr hY hTY'
              (trivialDmStackGroupAction_smul_eq_proj T Y)).hom.app H₁) χ ≫ f :=
          torusWeight_projectorNaturality_step r p act.smul hY hTY'
            (trivialDmStackGroupAction_smul_eq_proj T Y)
            (splitTorusProjectionFormula r Y' hY) h₁ h₂ lin₁.lin.hom lin₂.lin.hom f
            ((isEquivariantModuleHom_iff r Y hY lin₁ lin₂ f).mp hf) χ
    _ = moduleWeightProjector r Y hY H₁ h₁ lin₁ χ ≫ f :=
          congrArg (· ≫ f) (moduleWeightProjector_def r Y hY H₁ h₁ lin₁ χ).symm

end HodgeAtoms
