module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_value.api
public import TauCeti.CategoryTheory.Monoidal.Rigid.DoubleDual
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Dualizable
import StacksFrontier.Algebra.Homology.InternalHomComplex
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.dual_compose_single_pairing
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.source_site_pullbacks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.trace_duality.ringedSiteDerivedSingleDual_isIso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.isFiniteLocallyFree_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison.api.dmEtaleDerivedTwoMorphism_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.total_pullback_two_morphism_monoidal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.total_pullback_composition_monoidal

public section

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

/-- Derived pullback preserves the dual of a bundle in degree zero. -/
theorem bigJFixed_dualPullback_isIso {M Y : StackInGroupoids.{0}} (hM : IsDeligneMumford M)
    (hY : IsDeligneMumford Y) (t : StackInGroupoids.Hom M Y) {A : D[Y]} (_ : IsBundleComplex A) :
    IsIso (dualPullback hY hM t A) := by
  have hA := ‹IsBundleComplex A›
  obtain ⟨T, hT, ⟨e⟩⟩ := hA
  let _ : MonoidalClosed D[M] := derivedSheafMonoidalClosedData Ret[M]
  let _ : MonoidalClosed D[Y] := derivedSheafMonoidalClosedData Ret[Y]
  let _ : (dmStackDerivedPullback t hY hM).Braided :=
    pullback_symmetric_monoidal _ _ (inducedEtaleRingedToposMorphism t hY hM)
  have _ : Limits.HasPullbacks (AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) :=
    etaleSite_hasPullbacks _
  have _ : T.IsLocallyFree := hT.1
  have _ : T.IsFinitePresentation := hT.2
  have hTdual : SheafOfModules.isFiniteLocallyFree (TauCeti.SheafOfModules.ringCatSheaf Ret[Y])
      ((ihom T).obj (𝟙_ (DifferentialStackModules Y))) :=
    SheafOfModules.isFiniteLocallyFree_ihom_unit T
  have hTf := isFiniteLocallyFree_flat Ret[Y] T hT
  have hDf := isFiniteLocallyFree_flat Ret[Y] _ hTdual
  have _ : ExactPairing
      ((DerivedCategory.singleFunctor (DifferentialStackModules Y) 0).obj
        ((ihom T).obj (𝟙_ (DifferentialStackModules Y))))
      ((DerivedCategory.singleFunctor (DifferentialStackModules Y) 0).obj T) :=
    exactPairing_singleDual_of_isFiniteLocallyFree T hT hTf hDf
  let B := (DerivedCategory.singleFunctor (DifferentialStackModules Y) 0).obj
    ((ihom T).obj (𝟙_ (DifferentialStackModules Y)))
  have _ : ExactPairing B A := exactPairingCongrRight e
  have _ : IsIso ((dmStackDerivedPullback t hY hM).ihomComparison A) :=
    CategoryTheory.Functor.ihomComparison_isIso_of_exactPairing _ B A
  have _ : IsIso (Functor.OplaxMonoidal.η (dmStackDerivedPullback t hY hM)) := by
    rw [← CategoryTheory.Functor.Monoidal.εIso_inv]
    infer_instance
  rw [dualPullback_eq]
  infer_instance

end HodgeAtoms.Stack
