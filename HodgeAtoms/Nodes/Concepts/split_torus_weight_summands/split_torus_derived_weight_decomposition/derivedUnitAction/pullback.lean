module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.derivedUnitAction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback

import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.derivedUnitAction.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.api
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.splitTorusDerivedProjectionIsIso.unit_action
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.splitTorusDerivedProjectionIsIso.degree_zero
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.splitTorusDerivedDirectImageUnitIso.higher_vanishing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.single_pullback_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.single_pullback_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal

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

/-- The derived pullback along `g : W ⟶ Z` sends the unit action of `σ` to the unit action of `τ`
whenever the module pullback does. -/
theorem dmStackDerivedPullback_map_derivedUnitAction
    {W Z : StackInGroupoids.{u}} (g : StackInGroupoids.Hom W Z)
    (hZ : IsDeligneMumford Z) (hW : IsDeligneMumford W)
    {σ : SheafOfModules.unit (ringCatSheaf (structureSheafCommRing Z.toSchPseudofunctor)) ⟶
      SheafOfModules.unit (ringCatSheaf (structureSheafCommRing Z.toSchPseudofunctor))}
    {τ : SheafOfModules.unit (ringCatSheaf (structureSheafCommRing W.toSchPseudofunctor)) ⟶
      SheafOfModules.unit (ringCatSheaf (structureSheafCommRing W.toSchPseudofunctor))}
    (hmod : (dmModulePullback g hZ hW).map
        ((λ_ (𝟙_ (DifferentialStackModules Z))).inv ≫
          (σ ▷ 𝟙_ (DifferentialStackModules Z)) ≫
          (λ_ (𝟙_ (DifferentialStackModules Z))).hom) =
      (λ_ ((dmModulePullback g hZ hW).obj (𝟙_ (DifferentialStackModules Z)))).inv ≫
        (τ ▷ (dmModulePullback g hZ hW).obj (𝟙_ (DifferentialStackModules Z))) ≫
        (λ_ ((dmModulePullback g hZ hW).obj (𝟙_ (DifferentialStackModules Z)))).hom)
    (M : DerivedCategory.{u + 1} (DifferentialStackModules Z)) :
    (dmStackDerivedPullback g hZ hW).map (derivedUnitAction σ M) =
      derivedUnitAction τ ((dmStackDerivedPullback g hZ hW).obj M) := by
  rw [dmStackDerivedPullback_eq g hZ hW]
  let RZ := structureSheafCommRing Z.toSchPseudofunctor
  let RW := structureSheafCommRing W.toSchPseudofunctor
  let φg := inducedEtaleRingedToposMorphism g hZ hW
  let Lg := Sheaf.ringedToposTotalLeftPullback RZ RW φg
  haveI : Lg.Braided := Sheaf.pullback_symmetric_monoidal RZ RW φg
  let L := Sheaf.modulePullback RZ RW φg
  letI : L.Monoidal := Sheaf.modulePullbackMonoidal RZ RW φg
  let εg := Functor.Monoidal.εIso L
  let o := SheafOfModules.unit (ringCatSheaf RZ)
  let sfZ := DerivedCategory.singleFunctor (DifferentialStackModules Z) 0
  let sfW := DerivedCategory.singleFunctor (DifferentialStackModules W) 0
  let uZ := HodgeAtoms.Stack.etaleDerivedTensorUnitIso Z
  let uW := HodgeAtoms.Stack.etaleDerivedTensorUnitIso W
  have hunit : ∀ {C : Type (u + 2)} [Category.{u + 1} C] [MonoidalCategory C] (a : 𝟙_ C ⟶ 𝟙_ C),
      (λ_ (𝟙_ C)).inv ≫ (a ▷ 𝟙_ C) ≫ (λ_ (𝟙_ C)).hom = a := by
    intro C _ _ a
    rw [unitors_equal, unitors_inv_equal, rightUnitor_naturality, Iso.inv_hom_id_assoc]
  have hmod' : L.map σ =
      (λ_ (L.obj (𝟙_ (DifferentialStackModules Z)))).inv ≫
        (τ ▷ L.obj (𝟙_ (DifferentialStackModules Z))) ≫
        (λ_ (L.obj (𝟙_ (DifferentialStackModules Z)))).hom := by
    rw [dmModulePullback_def g hZ hW] at hmod
    refine Eq.trans ?_ hmod
    exact congrArg L.map (hunit σ).symm
  have hε : εg.hom ≫ L.map σ ≫ εg.inv = τ := by
    have h := unit_action_naturality τ εg.hom
    rw [hunit τ, ← hmod'] at h
    rw [← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  haveI : IsIso (HodgeAtoms.Stack.ringedToposSinglePullbackComparison φg 0 o) :=
    HodgeAtoms.structureSheafUnit_singleComparison_isIso φg
  let c : Lg.obj (sfZ.obj o) ≅ sfW.obj (L.obj o) :=
    asIso (HodgeAtoms.Stack.ringedToposSinglePullbackComparison φg 0 o)
  have h4 : Lg.map (sfZ.map σ) ≫ c.hom = c.hom ≫ sfW.map (L.map σ) :=
    HodgeAtoms.Stack.ringedToposSinglePullbackComparison_naturality φg 0 σ
  let a : 𝟙_ (DerivedCategory.{u + 1} (DifferentialStackModules W)) ≅ sfW.obj (L.obj o) :=
    (Functor.Monoidal.εIso Lg) ≪≫ Lg.mapIso uZ ≪≫ c
  let b : 𝟙_ (DerivedCategory.{u + 1} (DifferentialStackModules W)) ≅ sfW.obj (L.obj o) :=
    uW ≪≫ sfW.mapIso εg
  have hconj := unit_conj_eq a b (sfW.map (L.map σ))
  have step1 : a.hom ≫ sfW.map (L.map σ) ≫ a.inv =
      (Functor.Monoidal.εIso Lg).hom ≫ Lg.map (uZ.hom ≫ sfZ.map σ ≫ uZ.inv) ≫
        (Functor.Monoidal.εIso Lg).inv := by
    simp only [a, Iso.trans_hom, Iso.trans_inv, Functor.mapIso_hom, Functor.mapIso_inv,
      Functor.map_comp, Category.assoc]
    rw [← reassoc_of% h4, c.hom_inv_id_assoc]
  have step2 : b.hom ≫ sfW.map (L.map σ) ≫ b.inv = uW.hom ≫ sfW.map τ ≫ uW.inv := by
    rw [← hε]
    simp only [b, Iso.trans_hom, Iso.trans_inv, Functor.mapIso_hom, Functor.mapIso_inv,
      Functor.map_comp, Category.assoc]
  have key : Functor.LaxMonoidal.ε Lg ≫ Lg.map (uZ.hom ≫ sfZ.map σ ≫ uZ.inv) ≫
      Functor.OplaxMonoidal.η Lg = uW.hom ≫ sfW.map τ ≫ uW.inv :=
    step1.symm.trans (hconj.trans step2)
  change Lg.map (derivedUnitAction σ M) = derivedUnitAction τ (Lg.obj M)
  rw [derivedUnitAction_def, derivedUnitAction_def, map_unit_action]
  exact congrArg (fun t => (λ_ (Lg.obj M)).inv ≫ (t ▷ Lg.obj M) ≫ (λ_ (Lg.obj M)).hom) key

end HodgeAtoms
