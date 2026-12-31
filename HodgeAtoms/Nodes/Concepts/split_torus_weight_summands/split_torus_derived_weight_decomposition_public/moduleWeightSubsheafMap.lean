module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors_public.moduleWeightProjector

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






/-- Restrict an equivariant morphism `f : H₁ ⟶ H₂` to the weight-`χ` subsheaves `H₁,χ ⟶ H₂,χ`. -/
def moduleWeightSubsheafMap {S : Scheme.{u}} (r : ℕ)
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
    (f : H₁ ⟶ H₂) (χ : TauCeti.SplitTorus.characterGroup (Fin r)) :
    moduleWeightSubsheaf r Y hY H₁ h₁ lin₁ χ ⟶
      moduleWeightSubsheaf r Y hY H₂ h₂ lin₂ χ :=
  Limits.image.ι (moduleWeightProjector r Y hY H₁ h₁ lin₁ χ) ≫ f ≫
    Limits.factorThruImage (moduleWeightProjector r Y hY H₂ h₂ lin₂ χ)






end HodgeAtoms
