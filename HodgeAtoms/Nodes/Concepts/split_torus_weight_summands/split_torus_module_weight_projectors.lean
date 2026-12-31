module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Weight

public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors_public.moduleWeightProjector
public import Mathlib.Algebra.Homology.ShortComplex.Linear

import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors.torus_weight_chart_comparison
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors.torus_weight_projector_naturality
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors.torus_weight_image_coproduct
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors.short_exact_idempotent_images
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors.dm_idempotent_subbundles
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







/-- The categorical image of `𝟙 H - e` in the category of sheaves of modules over the
structure sheaf on the ringed étale topos of `X`. -/
def moduleComplImage {X : StackInGroupoids.{u}} {H : Stack.DifferentialStackModules X}
    (e : H ⟶ H) : Stack.DifferentialStackModules X :=
  Limits.image (𝟙 H - e)

/-- The global moving subsheaf `H_mov = im(1 - e_0)` of an equivariant quasi-coherent module `H`
for the trivial `T`-action. -/
def moduleMovingSubsheaf {S : Scheme.{u}} (r : ℕ)
    (Y : StackInGroupoidsOn.{u + 1, u, u, u + 1} (Scheme.fppfTopology.over S))
    (hY : IsDeligneMumford (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X)
    (H : DifferentialStackModules (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X)
    (hH : (SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing
        (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X.toSchPseudofunctor))) H)
    (lin : DmStackModuleLinearization S (splitTorusOver S (ULift.{u} (Fin r))).X hY
      (trivialDmStackGroupAction (splitTorusOver S (ULift.{u} (Fin r))) Y)
      (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r)))
        (StackOver.ofSlice Y.val Y.property.1 Y.property.2) hY)
      (groupSchemeActionTriple_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r)))
        (StackOver.ofSlice Y.val Y.property.1 Y.property.2) hY)
      H) :
    DifferentialStackModules (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X :=
  moduleComplImage (moduleWeightProjector r Y hY H hH lin 1)






/-- Properties of the module weight projectors for the trivial `T`-action on `Y`:
orthogonality, idempotence, naturality, global direct sum decomposition, exactness,
preservation of finite local freeness (weight subbundles), and agreement on every affine étale
chart `Spec A ⟶ Y` with the `A[Λ]`-comodule weight projectors `TauCeti.Comodule.weightProj`
and weight spaces `TauCeti.DiagonalizableGroup.weightSpace`, commuting with chart restriction. -/
@[blueprint "split_torus_module_weight_projectors"]
theorem splitTorus_moduleWeightProjectors {S : Scheme.{u}} (r : ℕ)
    (Y : StackInGroupoidsOn.{u + 1, u, u, u + 1} (Scheme.fppfTopology.over S))
    (hY : IsDeligneMumford (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X) :
    let T := splitTorusOver S (ULift.{u} (Fin r))
    let YOver := StackOver.ofSlice Y.val Y.property.1 Y.property.2
    let hTY := groupSchemeActionProduct_isDeligneMumford T YOver hY
    let hTTY := groupSchemeActionTriple_isDeligneMumford T YOver hY
    let RY := structureSheafCommRing YOver.X.toSchPseudofunctor
    let act := trivialDmStackGroupAction T Y
    -- 1. Orthogonal idempotents
    (∀ (H : DifferentialStackModules YOver.X)
        (hH : (SheafOfModules.isQuasicoherent (ringCatSheaf RY)) H)
        (lin : DmStackModuleLinearization S T.X hY act hTY hTTY H)
        (χ : TauCeti.SplitTorus.characterGroup (Fin r)),
        moduleWeightProjector r Y hY H hH lin χ ≫
          moduleWeightProjector r Y hY H hH lin χ =
          moduleWeightProjector r Y hY H hH lin χ) ∧
    (∀ (H : DifferentialStackModules YOver.X)
        (hH : (SheafOfModules.isQuasicoherent (ringCatSheaf RY)) H)
        (lin : DmStackModuleLinearization S T.X hY act hTY hTTY H)
        (χ χ' : TauCeti.SplitTorus.characterGroup (Fin r)), χ ≠ χ' →
        moduleWeightProjector r Y hY H hH lin χ ≫
          moduleWeightProjector r Y hY H hH lin χ' = 0) ∧
    -- 2. Naturality under equivariant morphisms
    (∀ {H₁ H₂ : DifferentialStackModules YOver.X}
        (h₁ : (SheafOfModules.isQuasicoherent (ringCatSheaf RY)) H₁)
        (h₂ : (SheafOfModules.isQuasicoherent (ringCatSheaf RY)) H₂)
        (lin₁ : DmStackModuleLinearization S T.X hY act hTY hTTY H₁)
        (lin₂ : DmStackModuleLinearization S T.X hY act hTY hTTY H₂)
        (f : H₁ ⟶ H₂),
        IsEquivariantModuleHom r Y hY lin₁ lin₂ f →
        ∀ χ : TauCeti.SplitTorus.characterGroup (Fin r),
          f ≫ moduleWeightProjector r Y hY H₂ h₂ lin₂ χ =
            moduleWeightProjector r Y hY H₁ h₁ lin₁ χ ≫ f) ∧
    -- 3. Global direct sum decomposition `⨁_χ H_χ ≅ H`
    (∀ (H : DifferentialStackModules YOver.X)
        (hH : (SheafOfModules.isQuasicoherent (ringCatSheaf RY)) H)
        (lin : DmStackModuleLinearization S T.X hY act hTY hTTY H),
        IsIso (Limits.Sigma.desc
          (fun χ : ULift.{u + 1} (TauCeti.SplitTorus.characterGroup (Fin r)) =>
            Limits.image.ι (moduleWeightProjector r Y hY H hH lin χ.down)))) ∧
    -- 4. Exactness on short exact sequences of equivariant quasi-coherent modules
    (∀ (S' : ShortComplex (DifferentialStackModules YOver.X))
        (hEx : S'.ShortExact)
        (h₁ : (SheafOfModules.isQuasicoherent (ringCatSheaf RY)) S'.X₁)
        (h₂ : (SheafOfModules.isQuasicoherent (ringCatSheaf RY)) S'.X₂)
        (h₃ : (SheafOfModules.isQuasicoherent (ringCatSheaf RY)) S'.X₃)
        (lin₁ : DmStackModuleLinearization S T.X hY act hTY hTTY S'.X₁)
        (lin₂ : DmStackModuleLinearization S T.X hY act hTY hTTY S'.X₂)
        (lin₃ : DmStackModuleLinearization S T.X hY act hTY hTTY S'.X₃),
        IsEquivariantModuleHom r Y hY lin₁ lin₂ S'.f →
        IsEquivariantModuleHom r Y hY lin₂ lin₃ S'.g →
        ∀ χ : TauCeti.SplitTorus.characterGroup (Fin r),
          ∃ (fχ : moduleWeightSubsheaf r Y hY S'.X₁ h₁ lin₁ χ ⟶
              moduleWeightSubsheaf r Y hY S'.X₂ h₂ lin₂ χ)
            (gχ : moduleWeightSubsheaf r Y hY S'.X₂ h₂ lin₂ χ ⟶
              moduleWeightSubsheaf r Y hY S'.X₃ h₃ lin₃ χ)
            (hfg : fχ ≫ gχ = 0),
            fχ ≫ Limits.image.ι (moduleWeightProjector r Y hY S'.X₂ h₂ lin₂ χ) =
              Limits.image.ι (moduleWeightProjector r Y hY S'.X₁ h₁ lin₁ χ) ≫ S'.f ∧
            gχ ≫ Limits.image.ι (moduleWeightProjector r Y hY S'.X₃ h₃ lin₃ χ) =
              Limits.image.ι (moduleWeightProjector r Y hY S'.X₂ h₂ lin₂ χ) ≫ S'.g ∧
            (ShortComplex.mk fχ gχ hfg).ShortExact) ∧
    -- 5. Weight subbundles of equivariant vector bundles are finite locally free
    (∀ (H : DifferentialStackModules YOver.X)
        (hLF : SheafOfModules.isFiniteLocallyFree (ringCatSheaf RY) H)
        (hH : (SheafOfModules.isQuasicoherent (ringCatSheaf RY)) H)
        (lin : DmStackModuleLinearization S T.X hY act hTY hTTY H),
        (∀ χ : TauCeti.SplitTorus.characterGroup (Fin r),
          SheafOfModules.isFiniteLocallyFree (ringCatSheaf RY)
            (moduleWeightSubsheaf r Y hY H hH lin χ)) ∧
        SheafOfModules.isFiniteLocallyFree (ringCatSheaf RY)
          (moduleMovingSubsheaf r Y hY H hH lin)) ∧
    ModuleWeightChartCompat r Y hY := by
  have hc := torusWeight_chartComparison r Y hY
  obtain ⟨idem, orth⟩ := torusWeight_projectorProducts r Y hY hc
  have nat := @torusWeight_projectorNaturality S r Y hY
  refine ⟨idem, orth, @nat, torusWeight_imageCoproduct r Y hY hc, ?_, ?_, hc⟩
  · intro A hA h₁ h₂ h₃ l₁ l₂ l₃ hf hg χ
    exact shortExact_idempotentImages A hA _ _ _
      (idem _ h₁ l₁ χ) (idem _ h₂ l₂ χ) (idem _ h₃ l₃ χ)
      (nat h₁ h₂ l₁ l₂ A.f hf χ) (nat h₂ h₃ l₂ l₃ A.g hg χ)
  · intro H hLF hH lin
    have split (χ : TauCeti.SplitTorus.characterGroup (Fin r)) :=
      dmIdempotent_subbundles hY H hLF _ (idem H hH lin χ)
    exact ⟨fun χ => (split χ).1, (split 1).2⟩

end HodgeAtoms
