module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_duality
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_arrow
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.bf_square_zero_lift_naturality

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_dual_single
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_dual_recovery.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.api.val
import HodgeAtoms.Nodes.Concepts.dm_cotangent_comparison_change_source
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell
import HodgeAtoms.Nodes.def.stack_layer.users.dm_realization.v1.two_cartesian_square_at.api
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.dm_stack_fibre_product_is_dm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.pullback_shift_single
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.modulePullback_preserves_finiteLocallyFree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.singlePullbackIsIsoOfFiniteLocallyFree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.dm_pullback_laws
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.square.trace_unit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_cotangent_morphism_composite_public.etaleDerivedTensorUnitIso
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.source_site_pullbacks

public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
set_option quotPrecheck false
local notation "R*(" f "," hS "," hX ")" =>
  unboundedTotalDirectImage (inducedEtaleRingedToposMorphism f hS hX)
local notation "adj(" f "," hS "," hX ")" =>
  DerivedPullbackDirectImageAdjunctionData.derivedAdj (derivedPullbackDirectImageAdjunction _ _
    (inducedEtaleRingedToposMorphism f hS hX))

local notation "SDM" T:max =>
  algebraicSpace_isDeligneMumford (Spaces.AlgSpace.ofScheme.obj T)

/-- A pullback of a complex represented by a bundle in degree zero is again represented by a bundle in degree zero. -/
theorem mapDualPulledBundle
    {Y : Scheme.{0}} {U : StackInGroupoids.{0}} (hU : IsDeligneMumford U)
    (F : StackInGroupoids.Hom U (schemeStack Y)) {Z : D[schemeStack Y]} (hZb : IsBundleComplex Z) :
    IsBundleComplex ((dmStackDerivedPullback F (SDM Y) hU).obj Z) := by
  obtain ⟨TZ, hTZ, ⟨eZ⟩⟩ := hZb
  let V : DifferentialStackModules U := dmModulePullbackObj (SDM Y) hU F TZ
  have hV : SheafOfModules.isFiniteLocallyFree
      (TauCeti.SheafOfModules.ringCatSheaf Ret[U]) V := by
    haveI : Limits.HasPullbacks
        (AlgebraicSpaceEtaleObject (schemeStack Y).toSchPseudofunctor) :=
      etaleSite_hasPullbacks _
    exact modulePullback_preserves_isFiniteLocallyFree
      (inducedEtaleRingedToposMorphism F (SDM Y) hU) hTZ
  let A : D[U] := (DerivedCategory.singleFunctor (DifferentialStackModules U) 0).obj V
  have eF : (dmStackDerivedPullback F (SDM Y) hU).obj Z ≅ A :=
    (dmStackDerivedPullback F (SDM Y) hU).mapIso eZ ≪≫
      (dmStackDerivedPullback_single_iso F (SDM Y) hU TZ hTZ 0).some
  exact ⟨V,hV,⟨eF⟩⟩

/-- The dual of the direct image of a pulled-back bundle commutes with pullback to the nodal curve itself. -/
theorem mapDualPullbackIso
    {Y : Scheme.{0}} {U M : StackInGroupoids.{0}} (hU : IsDeligneMumford U)
    (hM : IsDeligneMumford M) {π : StackInGroupoids.Hom U M} (hπ : IsProperNodalFamily π)
    (F : StackInGroupoids.Hom U (schemeStack Y)) {Z : D[schemeStack Y]} (hZ : IsBundleComplex Z) :
    IsIso (dualPullback hM hU π ((R*(π,hM,hU)).obj
      ((dmStackDerivedPullback F (SDM Y) hU).obj Z))) := by
  have h := (stackTwoFibreProductCartesianCell π π).2
  let sq : TwoCartesianSquareAt (Y := (twoFibreProductStack π π).toSchPseudofunctor) π π
      (TauCeti.Stack.twoFiberProduct.fst.{1,0} π π) (TauCeti.Stack.twoFiberProduct.snd.{1,0} π π) :=
    TwoCartesianSquareAt.mk (stackTwoFibreProductCartesianSquare π π) h.1
      (heq_of_eq h.2.1) (heq_of_eq h.2.2.1)
  exact (mapBaseChange_isIso hM hU hU (dmStackFibreProduct_isDeligneMumford π π hU hM hU)
    hπ F sq (G := (TauCeti.Stack.twoFiberProduct.fst.{1,0} π π).vcomp F) (Iso.refl _) hZ).2

end HodgeAtoms.Stack
