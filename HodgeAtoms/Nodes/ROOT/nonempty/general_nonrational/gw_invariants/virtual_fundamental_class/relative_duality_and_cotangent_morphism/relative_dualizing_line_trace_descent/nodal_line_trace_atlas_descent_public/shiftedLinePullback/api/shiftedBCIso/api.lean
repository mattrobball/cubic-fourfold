module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.shiftedLinePullback
public import TauCeti.Algebra.Homology.DerivedCategory.Grothendieck
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.shiftedLinePullback
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public import HodgeAtoms.Nodes.def.stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.structure_sheaf_comm_ring
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.shiftedLinePullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.isFiniteLocallyFree_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.cochainComparison_isIso_of_flat_kflat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.scheme_line_projection_formula_public.smallSheafModuleDerivedCategory_dm_derived_base_change_compa
import Mathlib.Algebra.Homology.Single

public noncomputable section

open CategoryTheory
open CategoryTheory.Sheaf
open CategoryTheory.Limits
open AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open scoped MonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms

local notation "Ring[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX

attribute [local instance] _root_.Child1
attribute [local instance]
  instAdditiveSheafOfModulesAlgebraicSpaceEtaleObjectToSchPseudofunctorEtaleRingCatSheafStructureSheafCommRingModulePullback
  instHasLeftDerivedFunctorHomotopyCategoryIntSheafOfModulesAlgebraicSpaceEtaleObjectToSchPseudofunctorEtaleRingCatSheafStructureSheafCommRingUpDerivedCategoryCompMapHomotopyCategoryModulePullbackQhQuasiIso
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

/-- The shifted line pullback of an isomorphism of modules along a morphism of
Deligne–Mumford stacks is an isomorphism. The domain comparison is the degree `-1`
single-term pullback comparison of the derived pullback, which is an isomorphism on the
invertible (hence finite locally free) sheaf `M`. -/
theorem shiftedBCIso {Y X : StackInGroupoids.{0}} (k : StackInGroupoids.Hom Y X)
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (M : Mod[X]) (N : Mod[Y])
    (hw : TauCeti.SheafOfModules.IsInvertible
      (R := TauCeti.SheafOfModules.ringCatSheaf (Ring[X])) M)
    (i : (Sheaf.modulePullback (Ring[X]) (Ring[Y]) E[k,hX,hY]).obj M ≅ N) :
    IsIso (shiftedLinePullback E[k,hX,hY] M N i.hom) := by
  have hM : SheafOfModules.isFiniteLocallyFree
      (TauCeti.SheafOfModules.ringCatSheaf (Ring[X])) M := by
    obtain ⟨q, hq⟩ := hw.exists_isInvertible
    haveI : M.IsLocallyFree := by
      haveI := hw
      infer_instance
    haveI : q.IsLocallyFreeData := hq.isLocallyFreeData
    haveI : q.IsFiniteType := by
      constructor
      intro i₀
      haveI := hq.basisSubsingleton i₀
      constructor
      infer_instance
    exact ⟨q.isLocallyFree, q.isFinitePresentation⟩
  have hFlat : _root_.Flat.{1} (Ring[X]) M := Sheaf.isFiniteLocallyFree_flat (Ring[X]) M hM
  haveI := hFlat.1
  haveI := hFlat.2
  haveI : (Sheaf.modulePullback (Ring[X]) (Ring[Y]) E[k,hX,hY]).Additive :=
    (Sheaf.modulePullback_preserves_kflat_and_quasi_iso (Ring[X]) (Ring[Y]) E[k,hX,hY]).choose
  let ModA := Mod[X]
  let ModB := Mod[Y]
  let F' := Sheaf.modulePullback (Ring[X]) (Ring[Y]) E[k,hX,hY]
  let L := Sheaf.ringedToposTotalLeftPullback (Ring[X]) (Ring[Y]) E[k,hX,hY]
  let Xc := (CochainComplex.singleFunctor ModA (-1)).obj M
  have hXflat : ∀ m : ℤ, _root_.Flat.{1} (Ring[X]) (Xc.X m) := by
    intro m
    by_cases hm : m = -1
    · subst hm
      show _root_.Flat.{1} (Ring[X])
        (((HomologicalComplex.single ModA (ComplexShape.up ℤ) (-1)).obj M).X (-1))
      rw [HomologicalComplex.single_obj_X_self]
      exact hFlat
    · have hz : IsZero (Xc.X m) :=
        HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) (-1) M m hm
      exact Sheaf.isZero_flat (Ring[X]) (Xc.X m) hz
  have hXkflat : CochainComplex.IsKFlat Xc :=
    CochainComplex.isKFlat_single_of_flat M (-1)
  have hcochain : IsIso
      ((Sheaf.ringedToposPullbackCochainComparison (Ring[X]) (Ring[Y]) E[k,hX,hY]).app Xc) :=
    Sheaf.cochainComparison_isIso_of_flat_kflat (Ring[X]) (Ring[Y]) E[k,hX,hY] Xc hXflat hXkflat
  haveI := hcochain
  have hcmp : ringedToposSinglePullbackComparison E[k,hX,hY] (-1) M =
      L.map ((DerivedCategory.singleFunctorIsoCompQ ModA (-1)).hom.app M) ≫
      (Sheaf.ringedToposPullbackCochainComparison (Ring[X]) (Ring[Y]) E[k,hX,hY]).app Xc ≫
      (DerivedCategory.Q (C := ModB)).map
        ((HomologicalComplex.singleMapHomologicalComplex F' (ComplexShape.up ℤ) (-1)).hom.app M) ≫
      (DerivedCategory.singleFunctorIsoCompQ ModB (-1)).inv.app (F'.obj M) := by
    rfl
  have h1 : IsIso (ringedToposSinglePullbackComparison E[k,hX,hY] (-1) M) := by
    rw [hcmp]
    haveI : IsIso (L.map ((DerivedCategory.singleFunctorIsoCompQ ModA (-1)).hom.app M)) :=
      inferInstance
    haveI : IsIso ((DerivedCategory.Q (C := ModB)).map
        ((HomologicalComplex.singleMapHomologicalComplex F' (ComplexShape.up ℤ) (-1)).hom.app M)) :=
      inferInstance
    haveI : IsIso ((DerivedCategory.singleFunctorIsoCompQ ModB (-1)).inv.app (F'.obj M)) :=
      inferInstance
    infer_instance
  haveI h1' := h1
  haveI := i.isIso_hom
  unfold shiftedLinePullback
  infer_instance

end HodgeAtoms
