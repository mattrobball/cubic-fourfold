module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition_public.CochainPresentationCompatSquare
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors_public.moduleWeightProjector.api
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.trivial_coherent_action_public.trivialDmStackGroupAction.api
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
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

/-- Compute the weight projector from any endomorphism representing the linearization
on the projection pullback. -/
theorem moduleWeightProjector_eq_of_endomorphism {S : Scheme.{u}} (r : ℕ)
    (Y : StackInGroupoidsOn.{u + 1, u, u, u + 1} (Scheme.fppfTopology.over S))
    (hY : IsDeligneMumford (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X)
    (H : DifferentialStackModules (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X)
    (hH : SheafOfModules.isQuasicoherent (ringCatSheaf
      (structureSheafCommRing (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X.toSchPseudofunctor)) H)
    (lin : DmStackModuleLinearization S (splitTorusOver S (ULift.{u} (Fin r))).X hY
      (trivialDmStackGroupAction (splitTorusOver S (ULift.{u} (Fin r))) Y) (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r))) (StackOver.ofSlice Y.val Y.property.1 Y.property.2) hY) (groupSchemeActionTriple_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r))) (StackOver.ofSlice Y.val Y.property.1 Y.property.2) hY) H)
    (χ : TauCeti.SplitTorus.characterGroup (Fin r))
    (f : (dmModulePullback (groupSchemeActionProjectionPseudofunctor (splitTorusOver S (ULift.{u} (Fin r))).X (StackOver.ofSlice Y.val Y.property.1 Y.property.2)) hY (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r))) (StackOver.ofSlice Y.val Y.property.1 Y.property.2) hY)).obj H ⟶
      (dmModulePullback (groupSchemeActionProjectionPseudofunctor (splitTorusOver S (ULift.{u} (Fin r))).X (StackOver.ofSlice Y.val Y.property.1 Y.property.2)) hY (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r))) (StackOver.ofSlice Y.val Y.property.1 Y.property.2) hY)).obj H)
    (hf : f = lin.lin.hom ≫ (dmModulePullbackCongr hY (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r))) (StackOver.ofSlice Y.val Y.property.1 Y.property.2) hY)
      (trivialDmStackGroupAction_smul_eq_proj (splitTorusOver S (ULift.{u} (Fin r))) Y)).hom.app H) :
    moduleWeightProjector r Y hY H hH lin χ =
      dmModuleWeightProjectorOfProjFormula r (groupSchemeActionProjectionPseudofunctor (splitTorusOver S (ULift.{u} (Fin r))).X (StackOver.ofSlice Y.val Y.property.1 Y.property.2)) hY
        (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r))) (StackOver.ofSlice Y.val Y.property.1 Y.property.2) hY) (splitTorusProjectionFormula r (StackOver.ofSlice Y.val Y.property.1 Y.property.2) hY)
        H hH f χ := by
  subst f
  exact moduleWeightProjector_def r Y hY H hH lin χ

end HodgeAtoms
