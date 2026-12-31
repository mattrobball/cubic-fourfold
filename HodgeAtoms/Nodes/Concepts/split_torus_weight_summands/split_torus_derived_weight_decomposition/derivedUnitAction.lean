module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_cotangent_morphism_composite_public.etaleDerivedTensorUnitIso

import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.splitTorusDerivedProjectionIsIso.unit_action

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

/-- Action of an endomorphism `σ` of the structure sheaf on any object `M` of `D(Z)`, through the
identification of the derived tensor unit with the structure sheaf in degree zero. -/
def derivedUnitAction {Z : StackInGroupoids.{u}}
    (σ : SheafOfModules.unit (ringCatSheaf (structureSheafCommRing Z.toSchPseudofunctor)) ⟶
      SheafOfModules.unit (ringCatSheaf (structureSheafCommRing Z.toSchPseudofunctor)))
    (M : DerivedCategory.{u + 1} (DifferentialStackModules Z)) : M ⟶ M :=
  (λ_ M).inv ≫
    (((HodgeAtoms.Stack.etaleDerivedTensorUnitIso Z).hom ≫
      (DerivedCategory.singleFunctor (DifferentialStackModules Z) 0).map σ ≫
      (HodgeAtoms.Stack.etaleDerivedTensorUnitIso Z).inv) ▷ M) ≫
    (λ_ M).hom

/-- The action of a unit endomorphism on the derived category is natural. -/
theorem derivedUnitAction_naturality {Z : StackInGroupoids.{u}}
    {σ : SheafOfModules.unit (ringCatSheaf (structureSheafCommRing Z.toSchPseudofunctor)) ⟶
      SheafOfModules.unit (ringCatSheaf (structureSheafCommRing Z.toSchPseudofunctor))}
    {M N : DerivedCategory.{u + 1} (DifferentialStackModules Z)} (f : M ⟶ N) :
    derivedUnitAction σ M ≫ f = f ≫ derivedUnitAction σ N :=
  unit_action_naturality _ f

/-- The action of a composite of structure-sheaf endomorphisms is the composite of the
actions. -/
theorem derivedUnitAction_comp {Z : StackInGroupoids.{u}}
    {σ₁ σ₂ : SheafOfModules.unit (ringCatSheaf (structureSheafCommRing Z.toSchPseudofunctor)) ⟶
      SheafOfModules.unit (ringCatSheaf (structureSheafCommRing Z.toSchPseudofunctor))}
    (M : DerivedCategory.{u + 1} (DifferentialStackModules Z)) :
    derivedUnitAction (σ₁ ≫ σ₂) M = derivedUnitAction σ₁ M ≫ derivedUnitAction σ₂ M := by
  let v := HodgeAtoms.Stack.etaleDerivedTensorUnitIso Z
  let F := DerivedCategory.singleFunctor (DifferentialStackModules Z) 0
  have h : v.hom ≫ F.map (σ₁ ≫ σ₂) ≫ v.inv =
      (v.hom ≫ F.map σ₁ ≫ v.inv) ≫ (v.hom ≫ F.map σ₂ ≫ v.inv) := by
    rw [Functor.map_comp]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
  refine (congrArg (fun t => (λ_ M).inv ≫ (t ▷ M) ≫ (λ_ M).hom) h).trans ?_
  change _ = ((λ_ M).inv ≫ ((v.hom ≫ F.map σ₁ ≫ v.inv) ▷ M) ≫ (λ_ M).hom) ≫
    ((λ_ M).inv ≫ ((v.hom ≫ F.map σ₂ ≫ v.inv) ▷ M) ≫ (λ_ M).hom)
  rw [MonoidalCategory.comp_whiskerRight]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]

/-- The action of the identity of the structure sheaf is the identity. -/
theorem derivedUnitAction_id {Z : StackInGroupoids.{u}}
    (M : DerivedCategory.{u + 1} (DifferentialStackModules Z)) :
    derivedUnitAction (𝟙 _) M = 𝟙 M := by
  let v := HodgeAtoms.Stack.etaleDerivedTensorUnitIso Z
  let F := DerivedCategory.singleFunctor (DifferentialStackModules Z) 0
  have h : v.hom ≫ F.map (𝟙 _) ≫ v.inv = 𝟙 _ := by
    rw [F.map_id, Category.id_comp, v.hom_inv_id]
  refine (congrArg (fun t => (λ_ M).inv ≫ (t ▷ M) ≫ (λ_ M).hom) h).trans ?_
  rw [MonoidalCategory.id_whiskerRight, Category.id_comp, Iso.inv_hom_id]

end HodgeAtoms
