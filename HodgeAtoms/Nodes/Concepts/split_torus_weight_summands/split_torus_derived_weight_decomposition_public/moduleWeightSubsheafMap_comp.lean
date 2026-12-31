module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors

public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition_public.moduleWeightSubsheafMap
import Mathlib.CategoryTheory.Limits.Shapes.WideEqualizers

@[expose] public noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

set_option synthInstance.maxSize 512
set_option warn.classDefReducibility false in
attribute [local instance] HodgeAtoms.Stack.smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor







/-- The restricted map on weight-`χ` subsheaves commutes with the canonical inclusions. -/
theorem moduleWeightSubsheafMap_comp_ι {S : Scheme.{u}} (r : ℕ)
    (Y : StackInGroupoidsOn.{u + 1, u, u, u + 1} (Scheme.fppfTopology.over S))
    (hY : IsDeligneMumford (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X)
    {H₁ H₂ : DifferentialStackModules (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X}
    (h₁ : (SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing
        (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X.toSchPseudofunctor))) H₁)
    (h₂ : (SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing
        (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X.toSchPseudofunctor))) H₂)
    (lin₁ : DmStackModuleLinearization S (splitTorusOver S (ULift.{u} (Fin r))).X hY
      (trivialDmStackGroupAction (splitTorusOver S (ULift.{u} (Fin r))) Y)
      (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r)))
        (StackOver.ofSlice Y.val Y.property.1 Y.property.2) hY)
      (groupSchemeActionTriple_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r)))
        (StackOver.ofSlice Y.val Y.property.1 Y.property.2) hY)
      H₁)
    (lin₂ : DmStackModuleLinearization S (splitTorusOver S (ULift.{u} (Fin r))).X hY
      (trivialDmStackGroupAction (splitTorusOver S (ULift.{u} (Fin r))) Y)
      (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r)))
        (StackOver.ofSlice Y.val Y.property.1 Y.property.2) hY)
      (groupSchemeActionTriple_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r)))
        (StackOver.ofSlice Y.val Y.property.1 Y.property.2) hY)
      H₂)
    (f : H₁ ⟶ H₂) (hf : IsEquivariantModuleHom r Y hY lin₁ lin₂ f)
    (χ : TauCeti.SplitTorus.characterGroup (Fin r)) :
    moduleWeightSubsheafMap r Y hY h₁ h₂ lin₁ lin₂ f χ ≫
        Limits.image.ι (moduleWeightProjector r Y hY H₂ h₂ lin₂ χ) =
      Limits.image.ι (moduleWeightProjector r Y hY H₁ h₁ lin₁ χ) ≫ f := by
  let e₁ := moduleWeightProjector r Y hY H₁ h₁ lin₁ χ
  let e₂ := moduleWeightProjector r Y hY H₂ h₂ lin₂ χ
  have hnat : f ≫ e₂ = e₁ ≫ f :=
    (splitTorus_moduleWeightProjectors r Y hY).2.2.1 h₁ h₂ lin₁ lin₂ f hf χ
  have hidem : e₁ ≫ e₁ = e₁ :=
    (splitTorus_moduleWeightProjectors r Y hY).1 H₁ h₁ lin₁ χ
  have hi : Limits.image.ι e₁ ≫ e₁ = Limits.image.ι e₁ := by
    apply (cancel_epi (Limits.factorThruImage e₁)).1
    rw [Limits.image.fac_assoc, hidem, Limits.image.fac]
  change (Limits.image.ι e₁ ≫ f ≫ Limits.factorThruImage e₂) ≫ Limits.image.ι e₂ =
    Limits.image.ι e₁ ≫ f
  rw [Category.assoc, Category.assoc, Limits.image.fac, hnat, ← Category.assoc, hi]





end HodgeAtoms
