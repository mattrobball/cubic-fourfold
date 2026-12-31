module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.derivedUnitAction
import all HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.derivedUnitAction

public noncomputable section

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
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor flatCochainLocalization

/-- Unfolding equation for `derivedUnitAction`. -/
theorem derivedUnitAction_def {Z : StackInGroupoids.{u}}
    (σ : SheafOfModules.unit (ringCatSheaf (structureSheafCommRing Z.toSchPseudofunctor)) ⟶
      SheafOfModules.unit (ringCatSheaf (structureSheafCommRing Z.toSchPseudofunctor)))
    (M : DerivedCategory.{u + 1} (DifferentialStackModules Z)) :
    derivedUnitAction σ M =
      (λ_ M).inv ≫
        (((HodgeAtoms.Stack.etaleDerivedTensorUnitIso Z).hom ≫
          (DerivedCategory.singleFunctor (DifferentialStackModules Z) 0).map σ ≫
          (HodgeAtoms.Stack.etaleDerivedTensorUnitIso Z).inv) ▷ M) ≫
        (λ_ M).hom := by
  rfl

end HodgeAtoms
