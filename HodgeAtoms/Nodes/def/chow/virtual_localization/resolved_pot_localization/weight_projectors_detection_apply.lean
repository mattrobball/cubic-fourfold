module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_diagram
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors_public.moduleWeightProjector
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors_public.moduleWeightProjector.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors.torus_weight_chart_orthogonality.torus_trivial_action
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.weight_detection
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.cochain_transfer.api
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2

/-- The pulled back linearization of a linearized module for the trivial split torus action
acts on each pulled back weight projector by the corresponding monomial. -/
theorem moving_weight_detection_apply {k : Type u} [Field k] {r : ℕ}
    {F : FppfSliceStack (Spec (CommRingCat.of k))} (hF : IsSeparatedDMFiniteType (OnBase F))
    (H : DifferentialStackModules (OnBase F).X)
    (hH : (SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing (OnBase F).X.toSchPseudofunctor))) H)
    (lin : DmStackModuleLinearization (Spec (CommRingCat.of k))
      (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin r))).X hF.1
      (trivialDmStackGroupAction (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin r))) F)
      (groupSchemeActionProduct_isDeligneMumford
        (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin r))) (OnBase F) hF.1)
      (groupSchemeActionTriple_isDeligneMumford
        (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin r))) (OnBase F) hF.1)
      H) :
    ∀ i, (lin.lin ≪≫ (dmModulePullbackCongr hF.1
        (groupSchemeActionProduct_isDeligneMumford
          (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin r))) (OnBase F) hF.1)
        (trivialDmStackGroupAction_smul_eq_proj
          (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin r))) F)).app H).hom ≫
      (dmModulePullback
        (groupSchemeActionProjectionPseudofunctor
          (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin r))).X (OnBase F)) hF.1
        (groupSchemeActionProduct_isDeligneMumford
          (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin r))) (OnBase F) hF.1)).map
        (moduleWeightProjector r F hF.1 H hH lin i) =
      (dmModulePullback
        (groupSchemeActionProjectionPseudofunctor
          (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin r))).X (OnBase F)) hF.1
        (groupSchemeActionProduct_isDeligneMumford
          (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin r))) (OnBase F) hF.1)).map
        (moduleWeightProjector r F hF.1 H hH lin i) ≫
      (λ_ ((dmModulePullback
        (groupSchemeActionProjectionPseudofunctor
          (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin r))).X (OnBase F)) hF.1
        (groupSchemeActionProduct_isDeligneMumford
          (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin r))) (OnBase F) hF.1)).obj H)).inv ≫
      (splitTorusMonomialMultiplication (OnBase F) i ▷ ((dmModulePullback
        (groupSchemeActionProjectionPseudofunctor
          (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin r))).X (OnBase F)) hF.1
        (groupSchemeActionProduct_isDeligneMumford
          (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin r))) (OnBase F) hF.1)).obj H)) ≫
      (λ_ ((dmModulePullback
        (groupSchemeActionProjectionPseudofunctor
          (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin r))).X (OnBase F)) hF.1
        (groupSchemeActionProduct_isDeligneMumford
          (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin r))) (OnBase F) hF.1)).obj H)).hom := by
  classical
  have ho (i j) : moduleWeightProjector r F hF.1 H hH lin i ≫
      moduleWeightProjector r F hF.1 H hH lin j =
      if i = j then moduleWeightProjector r F hF.1 H hH lin i else 0 := by
    rw [moduleWeightProjector_comp r F hF.1 H hH lin i j]
    by_cases h : i = j
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg (Ne.symm h)]
  exact fun i => (splitTorus_weight_detection r (OnBase F) hF.1 H hH
    (fun i => moduleWeightProjector r F hF.1 H hH lin i) ho
    (lin.lin ≪≫ (dmModulePullbackCongr hF.1
        (groupSchemeActionProduct_isDeligneMumford
          (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin r))) (OnBase F) hF.1)
        (trivialDmStackGroupAction_smul_eq_proj
          (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin r))) F)).app H)
    (fun i => moduleWeightProjector_def r F hF.1 H hH lin i)).1 i

end HodgeAtoms
