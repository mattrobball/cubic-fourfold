module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.schemeNodalEtaleLine
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleCompIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleIdIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleTwoIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.nativeEtaleSingleComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.shiftedLinePullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent.SchemeNodalTraceBaseChangeSquare
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_etale_derived_pullback_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq

import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.LocalTriviality
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.FinitePresentation
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Basic
import TauCeti.Algebra.Category.ModuleCat.Sheaf.GeneratingSections
import StacksFrontier.AlgebraicGeometry.Topologies.QuasicoherentSiteEquivalenceOfUniv
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.native_lift_slice_presheaf
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.sheaf_of_modules_is_invertible_module_pullback
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.native_zariski_module_lift_pullback
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.native_zariski_lift_pullback_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line_public.schemeNodalDualizingLine_isInvertible
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_dualizing_line_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line_base_change_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent.SchemeNodalTraceBaseChangeSquare.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.shiftedLinePullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleCompIso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleIdIso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleTwoIso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.nativeEtaleSingleComparisonDef.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_etale_derived_pullback_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_derived_pullback_comparison.complexes
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_derived_pushforward_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_module_lift_exact
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_etale_zariski_ringed_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.zariski_lifted_ringed_topos_morphism_comp_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_etale_zariski_derived_pullback_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.coherence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackTwoIso_symm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_topos_iso_symm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.associator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.two_morphism_vertical_composition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.iso_api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.sheaf_valued_site_morphism.geometric_iso_subsingleton_thin
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_pullback_coherence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.single_pullback_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.ringedToposSinglePullbackComparisonCompId
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.ringedToposSinglePullbackComparisonTwo
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_stack_cartesian_comparison
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.instSubsingletonHom_CategoryObjLocallyDiscreteOppositeCatPre
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso.api.etaleRingedToposTwoCellIso_trans
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso.api.etaleRingedToposTwoCellIso_eqToIso_alpha

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
  TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Sheaf HodgeAtoms.SchemeEtaleZariski TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf LocalTrivializations)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard _root_.Child1 CategoryTheory.uliftCategory
  nativeZariskiModuleLift_additive nativeZariskiModuleLift_preservesFiniteLimits
  nativeZariskiModuleLift_preservesFiniteColimits

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

local notation "Oet[" X "]" => structureSheafCommRing
  (StackInGroupoids.toSchPseudofunctor X)
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "L(" m ")" => ringedToposTotalLeftPullback _ _ m
local notation "P(" m ")" => modulePullback _ _ m
local notation "J[" T "]" => nativeZariskiDerivedLift T ⋙ L(etaleZariskiRingedToposMorphism T)
local notation "DM[" T "]" => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "ωs[" p "]" => schemeNodalDualizingLine (𝟙 _) p p (Category.comp_id p)
local notation "ShiftS[" C "]" => DerivedCategory.singleFunctor (Scheme.Modules C) (-1)
local notation "As[" C "," p "]" => Functor.obj (ShiftS[C]) ωs[p]

/-- The native Zariski lift of the scheme nodal dualizing line is invertible. -/
theorem schemeNodalDualizingLine_lift_isInvertible {C T : Scheme.{u}} (q : C ⟶ T)
    [PrestableFamily q] :
    TauCeti.SheafOfModules.IsInvertible
      (R := ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} C).1)
      ((nativeZariskiModuleLift C).obj ωs[q]) := by
  classical
  have hinv : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible C ωs[q] :=
    schemeNodalDualizingLine_isInvertible (𝟙 T) q q (Category.comp_id q)
  haveI : TauCeti.SheafOfModules.IsInvertible (R := C.ringCatSheaf) ωs[q] := hinv
  have hfin : SheafOfModules.isFiniteLocallyFree C.ringCatSheaf ωs[q] :=
    ⟨inferInstance, inferInstance⟩
  let t : LocalTrivializations (R := C.ringCatSheaf) ωs[q] :=
    LocalTrivializations.ofIsInvertible ωs[q]
  have hiso : ∀ i : t.I,
      Nonempty (SheafOfModules.free
          (R := (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} C).1).over
            (AsSmall.equiv.functor.obj (t.X i))) PUnit.{u + 2} ≅
        ((nativeZariskiModuleLift C).obj ωs[q]).over (AsSmall.equiv.functor.obj (t.X i))) := by
    intro i
    let σ : (ωs[q].over (t.X i)).GeneratingSections :=
      (SheafOfModules.free.generatingSections
        (R := C.ringCatSheaf.over (t.X i)) PUnit.{u + 1}).equivOfIso (t.iso i)
    haveI : IsIso σ.π := SheafOfModules.GeneratingSections.isIso_equivOfIso_π _ _
    haveI : Finite σ.I := by
      rw [SheafOfModules.GeneratingSections.equivOfIso_apply_I,
        SheafOfModules.free.generatingSections_I]
      infer_instance
    have hσe : Nonempty (σ.I ≃ Fin 1) := by
      rw [SheafOfModules.GeneratingSections.equivOfIso_apply_I,
        SheafOfModules.free.generatingSections_I]
      exact ⟨{ toFun := fun _ => 0
               invFun := fun _ => PUnit.unit
               left_inv := fun _ => rfl
               right_inv := fun k => (Fin.eq_zero k).symm }⟩
    obtain ⟨e⟩ := HodgeAtoms.Stack.nativeLiftSlicePresheaf_freeIso C (t.X i) ⟨ωs[q], hfin⟩ 1 σ hσe
    haveI : Unique (ULift.{u + 1} σ.I) := by
      let e1 : σ.I ≃ Fin 1 := hσe.some
      haveI : Unique σ.I := Equiv.unique e1
      infer_instance
    let R_i := (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} C).1).over
      (AsSmall.equiv.functor.obj (t.X i))
    exact ⟨TauCeti.SheafOfModules.freePUnitIsoUnit R_i ≪≫
      (CategoryTheory.Limits.coproductUniqueIso (fun _ : ULift.{u + 1} σ.I =>
        SheafOfModules.unit R_i)).symm ≪≫ e⟩
  have hcov1 : (AsSmall.equiv.inverse.inducedTopology
        (Opens.grothendieckTopology C)).CoversTop
      (fun i => AsSmall.equiv.functor.obj (t.X i)) :=
    Stacks.SheafOfModules.SiteTransport.coversTop_functor_obj _ t.coversTop
  have hcov : (AsSmall.equiv.inverse.inducedTopology
        (Opens.grothendieckTopology C)).CoversTop
      ((fun i => AsSmall.equiv.functor.obj (t.X i)) ∘ ULift.down) :=
    Stacks.coversTop_comp_of_surjective hcov1 (f := ULift.down) (fun a => ⟨ULift.up a, rfl⟩)
  exact LocalTrivializations.isInvertible
    { I := ULift.{u + 1} t.I
      X := (fun i => AsSmall.equiv.functor.obj (t.X i)) ∘ ULift.down
      coversTop := hcov
      iso := fun j => (hiso j.down).some }

/-- The native Zariski lift of the scheme nodal dualizing line is finite locally free. -/
theorem schemeNodalDualizingLine_lift_isFiniteLocallyFree {C T : Scheme.{u}} (q : C ⟶ T)
    [PrestableFamily q] :
    SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} C).1)
      ((nativeZariskiModuleLift C).obj ωs[q]) := by
  haveI := schemeNodalDualizingLine_lift_isInvertible q
  exact ⟨inferInstance, inferInstance⟩

/-- The small-étale scheme nodal dualizing line is invertible. -/
theorem schemeNodalEtaleLine_isInvertible {C T : Scheme.{u}} (q : C ⟶ T)
    [PrestableFamily q] :
    TauCeti.SheafOfModules.IsInvertible
      (R := ringCatSheaf (Oet[schemeStack C])) (schemeNodalEtaleLine q) := by
  haveI := schemeNodalDualizingLine_lift_isInvertible q
  exact HodgeAtoms.Stack.isInvertible_modulePullback _ _
    (etaleZariskiRingedToposMorphism C) ((nativeZariskiModuleLift C).obj ωs[q])

/-- Natural isomorphism comparing étale module pullback along a scheme morphism `k : C' ⟶ C`
with scheme pullback followed by native Zariski lift and étale pullback. -/
def schemeNativeEtalePullbackIso {C' C : Scheme.{u}} (k : C' ⟶ C) :
    nativeZariskiModuleLift C ⋙
        Sheaf.modulePullback.{u + 1} _ _ (etaleZariskiRingedToposMorphism C) ⋙
        Sheaf.modulePullback.{u + 1} _ _ E[schemeStackMap k, DM[C], DM[C']] ≅
      Scheme.Modules.pullback k ⋙ nativeZariskiModuleLift C' ⋙
        Sheaf.modulePullback.{u + 1} _ _ (etaleZariskiRingedToposMorphism C') := by
  let kZ := zariskiLiftedRingedToposMorphism.{u, u + 1} k
  let kE := E[schemeStackMap k, DM[C], DM[C']]
  let εC := etaleZariskiRingedToposMorphism C
  let εC' := etaleZariskiRingedToposMorphism C'
  let sq : RingedToposMorphism.Iso (RingedToposMorphism.comp kZ εC')
      (RingedToposMorphism.comp εC kE) := (schemeEtaleZariskiRingedSquare k).choose
  haveI : IsIso (HodgeAtoms.Stack.nativeZariskiLift_pullback k) :=
    HodgeAtoms.Stack.nativeZariskiLift_pullback_isIso k
  exact Functor.isoWhiskerLeft (nativeZariskiModuleLift C)
      ((Sheaf.modulePullbackCompIso.{u + 1} εC kE).symm ≪≫
        (Sheaf.modulePullbackTwoIso.{u + 1} sq).symm ≪≫
        Sheaf.modulePullbackCompIso.{u + 1} kZ εC') ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (asIso (HodgeAtoms.Stack.nativeZariskiLift_pullback k))
      (Sheaf.modulePullback.{u + 1} _ _ εC') ≪≫
    Functor.associator _ _ _

/-- Unfolding formula for the component of `schemeNativeEtalePullbackIso`. -/
private theorem schemeNativeEtalePullbackIso_hom_app {C' C : Scheme.{u}} (k : C' ⟶ C)
    (M : C.Modules) :
    (schemeNativeEtalePullbackIso k).hom.app M =
      (Sheaf.modulePullbackCompIso.{u + 1} (etaleZariskiRingedToposMorphism C)
          E[schemeStackMap k, DM[C], DM[C']]).inv.app ((nativeZariskiModuleLift C).obj M) ≫
        (Sheaf.modulePullbackTwoIso.{u + 1} (schemeEtaleZariskiRingedSquare k).choose).inv.app
          ((nativeZariskiModuleLift C).obj M) ≫
        (Sheaf.modulePullbackCompIso.{u + 1} (zariskiLiftedRingedToposMorphism.{u, u + 1} k)
          (etaleZariskiRingedToposMorphism C')).hom.app ((nativeZariskiModuleLift C).obj M) ≫
        (P(etaleZariskiRingedToposMorphism C')).map
          ((HodgeAtoms.Stack.nativeZariskiLift_pullback k).app M) := by
  dsimp only [schemeNativeEtalePullbackIso]
  simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
    Functor.isoWhiskerRight_hom, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.associator_hom_app, Functor.associator_inv_app, asIso_hom, Functor.comp_obj,
    Category.id_comp, Category.comp_id, Category.assoc]

/-- Base-change isomorphism for the small-étale nodal dualizing line across a Cartesian square
of schemes. -/
def schemeNodalEtaleLineBaseChangeIso
    {S C S' C' : Scheme.{u}} {f : C ⟶ S} {f' : C' ⟶ S'} {g : S' ⟶ S} {k : C' ⟶ C}
    (hf : PrestableFamily f) (sq : IsPullback k f' f g) :
    letI := hf
    letI := PrestableFamily.of_isPullback sq
    (P(E[schemeStackMap k, DM[C], DM[C']])).obj (schemeNodalEtaleLine f) ≅
      schemeNodalEtaleLine f' := by
  letI := hf
  letI := PrestableFamily.of_isPullback sq
  exact ((schemeNativeEtalePullbackIso k).app ωs[f]) ≪≫
    (P(etaleZariskiRingedToposMorphism C')).mapIso
      ((nativeZariskiModuleLift C').mapIso (schemeNodalDualizingLineBaseChangeIso hf sq))

/-- Two geometric-morphism 2-isomorphisms with the same inverse-image isomorphism are equal. -/
private theorem geometricIso_ext_alpha {C₁ C₂ : Type (u + 1)}
    [Category.{u + 1} C₁] [Category.{u + 1} C₂]
    {J₁ : GrothendieckTopology C₁} {J₂ : GrothendieckTopology C₂}
    {f g : GeometricMorphism J₁ J₂} {a b : GeometricMorphism.Iso f g}
    (h : a.alpha = b.alpha) : a = b := by
  obtain ⟨α, β, u, c⟩ := a
  obtain ⟨α', β', u', c'⟩ := b
  obtain rfl : α = α' := h
  obtain rfl : β = β' := by
    ext1
    ext1
    funext F
    apply (g.adj.homEquiv _ _).symm.injective
    rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit,
      ← cancel_epi (α.hom.app (f.R.obj F)), ← α.hom.naturality_assoc, ← α.hom.naturality_assoc]
    exact (NatTrans.congr_app c F).trans (NatTrans.congr_app c' F).symm
  rfl

/-- Abstract module-pullback hexagon for a prism of ringed-topos morphisms whose
outer 2-isomorphism hexagon commutes. -/
private theorem ringedTopos_square_hexagon
    {C₁ C₂ C₃ D₁ D₂ D₃ : Type (u + 1)}
    [Category.{u + 1} C₁] [Category.{u + 1} C₂] [Category.{u + 1} C₃]
    [Category.{u + 1} D₁] [Category.{u + 1} D₂] [Category.{u + 1} D₃]
    {J₁ : GrothendieckTopology C₁} {J₂ : GrothendieckTopology C₂} {J₃ : GrothendieckTopology C₃}
    {K₁ : GrothendieckTopology D₁} {K₂ : GrothendieckTopology D₂} {K₃ : GrothendieckTopology D₃}
    [J₁.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [J₂.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [J₃.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [K₁.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [K₂.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [K₃.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [HasWeakSheafify J₂ AddCommGrpCat.{u + 1}] [J₂.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    [HasWeakSheafify J₃ AddCommGrpCat.{u + 1}] [J₃.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    [HasWeakSheafify K₁ AddCommGrpCat.{u + 1}] [K₁.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    [HasWeakSheafify K₂ AddCommGrpCat.{u + 1}] [K₂.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    [HasWeakSheafify K₃ AddCommGrpCat.{u + 1}] [K₃.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    {R₁ : Sheaf J₁ CommRingCat.{u + 1}} {R₂ : Sheaf J₂ CommRingCat.{u + 1}}
    {R₃ : Sheaf J₃ CommRingCat.{u + 1}}
    {S₁ : Sheaf K₁ CommRingCat.{u + 1}} {S₂ : Sheaf K₂ CommRingCat.{u + 1}}
    {S₃ : Sheaf K₃ CommRingCat.{u + 1}}
    (kZ : RingedToposMorphism R₁ R₂) (lZ : RingedToposMorphism R₂ R₃)
    (lkZ : RingedToposMorphism R₁ R₃)
    (kE : RingedToposMorphism S₁ S₂) (lE : RingedToposMorphism S₂ S₃)
    (lkE : RingedToposMorphism S₁ S₃)
    (εC : RingedToposMorphism R₁ S₁) (εC' : RingedToposMorphism R₂ S₂)
    (εC'' : RingedToposMorphism R₃ S₃)
    (z : RingedToposMorphism.Iso lkZ (RingedToposMorphism.comp kZ lZ))
    (sq_k : RingedToposMorphism.Iso (RingedToposMorphism.comp kZ εC')
      (RingedToposMorphism.comp εC kE))
    (sq_l : RingedToposMorphism.Iso (RingedToposMorphism.comp lZ εC'')
      (RingedToposMorphism.comp εC' lE))
    (sq_lk : RingedToposMorphism.Iso (RingedToposMorphism.comp lkZ εC'')
      (RingedToposMorphism.comp εC lkE))
    (etIso : RingedToposMorphism.Iso lkE (RingedToposMorphism.comp kE lE))
    [Quiver.IsThin C₁]
    (N : SheafOfModules.{u + 1} (ringCatSheaf R₁)) :
    (Sheaf.modulePullbackTwoIso.{u + 1} etIso).hom.app ((P(εC)).obj N) ≫
        (Sheaf.modulePullbackCompIso.{u + 1} kE lE).hom.app ((P(εC)).obj N) ≫
        (P(lE)).map ((Sheaf.modulePullbackCompIso.{u + 1} εC kE).inv.app N ≫
          (Sheaf.modulePullbackTwoIso.{u + 1} sq_k).inv.app N ≫
          (Sheaf.modulePullbackCompIso.{u + 1} kZ εC').hom.app N) ≫
        (Sheaf.modulePullbackCompIso.{u + 1} εC' lE).inv.app ((P(kZ)).obj N) ≫
        (Sheaf.modulePullbackTwoIso.{u + 1} sq_l).inv.app ((P(kZ)).obj N) ≫
        (Sheaf.modulePullbackCompIso.{u + 1} lZ εC'').hom.app ((P(kZ)).obj N) =
      (Sheaf.modulePullbackCompIso.{u + 1} εC lkE).inv.app N ≫
        (Sheaf.modulePullbackTwoIso.{u + 1} sq_lk).inv.app N ≫
        (Sheaf.modulePullbackCompIso.{u + 1} lkZ εC'').hom.app N ≫
        (P(εC'')).map ((Sheaf.modulePullbackTwoIso.{u + 1} z).hom.app N ≫
          (Sheaf.modulePullbackCompIso.{u + 1} kZ lZ).hom.app N) := by
  obtain ⟨ez, -, hPez⟩ :=
    (Sheaf.modulePullback_coherence.{u + 1}.2.2.2.2 lkZ (RingedToposMorphism.comp kZ lZ) εC'' εC'').1 z
  obtain ⟨el, -, hPel⟩ :=
    (Sheaf.modulePullback_coherence.{u + 1}.2.2.2.2 kZ kZ (RingedToposMorphism.comp lZ εC'')
      (RingedToposMorphism.comp εC' lE)).2 sq_l
  obtain ⟨ek, -, hPek⟩ :=
    (Sheaf.modulePullback_coherence.{u + 1}.2.2.2.2 (RingedToposMorphism.comp kZ εC')
      (RingedToposMorphism.comp εC kE) lE lE).1 sq_k
  obtain ⟨eE, -, hPeE⟩ :=
    (Sheaf.modulePullback_coherence.{u + 1}.2.2.2.2 εC εC lkE (RingedToposMorphism.comp kE lE)).2 etIso
  have hhex :
      sq_lk.trans eE =
        ez.trans ((RingedToposMorphism.associator kZ lZ εC'').trans
          (el.trans ((ringedToposIsoSymm (RingedToposMorphism.associator kZ εC' lE)).trans
            (ek.trans (RingedToposMorphism.associator εC kE lE))))) :=
    RingedToposMorphism.Iso.ext
      ((GeometricMorphism.iso_subsingleton_of_isThin _ _).elim _ _)
  have hPhex :
      (Sheaf.modulePullbackTwoIso.{u + 1} sq_lk).hom.app N ≫
        (Sheaf.modulePullbackTwoIso.{u + 1} eE).hom.app N =
      (Sheaf.modulePullbackTwoIso.{u + 1} ez).hom.app N ≫
        (Sheaf.modulePullbackTwoIso.{u + 1} (RingedToposMorphism.associator kZ lZ εC'')).hom.app N ≫
        (Sheaf.modulePullbackTwoIso.{u + 1} el).hom.app N ≫
        (Sheaf.modulePullbackTwoIso.{u + 1} (RingedToposMorphism.associator kZ εC' lE)).inv.app N ≫
        (Sheaf.modulePullbackTwoIso.{u + 1} ek).hom.app N ≫
        (Sheaf.modulePullbackTwoIso.{u + 1} (RingedToposMorphism.associator εC kE lE)).hom.app N := by
    have h := congrArg (fun α => (Sheaf.modulePullbackTwoIso.{u + 1} α).hom.app N) hhex
    simpa only [Sheaf.modulePullback_coherence.{u + 1}.2.1,
      Sheaf.modulePullbackTwoIso_ringedToposIsoSymm, Iso.trans_hom, Iso.symm_hom,
      NatTrans.comp_app, Category.assoc] using h
  have h1 := congrArg (fun α => α.hom.app N) hPeE
  have h2 := congrArg (fun α => α.hom.app N) hPez
  have h3 := congrArg (fun α => α.hom.app N) hPel
  have h4 := congrArg (fun α => α.hom.app N) hPek
  have hA1 := congrArg (fun α => α.hom.app N) (Sheaf.modulePullback_coherence.{u + 1}.2.2.1 kZ lZ εC'')
  have hA2 := congrArg (fun α => α.hom.app N) (Sheaf.modulePullback_coherence.{u + 1}.2.2.1 kZ εC' lE)
  have hA3 := congrArg (fun α => α.hom.app N) (Sheaf.modulePullback_coherence.{u + 1}.2.2.1 εC kE lE)
  simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom,
    Functor.isoWhiskerRight_hom, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.associator_hom_app, Functor.comp_obj, Category.comp_id] at h1 h2 h3 h4 hA1 hA2 hA3
  have hstep1 :
      (Sheaf.modulePullbackTwoIso.{u + 1} sq_lk).hom.app N ≫
        (Sheaf.modulePullbackCompIso.{u + 1} εC lkE).hom.app N ≫
        (Sheaf.modulePullbackTwoIso.{u + 1} etIso).hom.app ((P(εC)).obj N) ≫
        (Sheaf.modulePullbackCompIso.{u + 1} kE lE).hom.app ((P(εC)).obj N) =
      (Sheaf.modulePullbackTwoIso.{u + 1} sq_lk).hom.app N ≫
        (Sheaf.modulePullbackTwoIso.{u + 1} eE).hom.app N ≫
        (Sheaf.modulePullbackCompIso.{u + 1} εC (RingedToposMorphism.comp kE lE)).hom.app N ≫
        (Sheaf.modulePullbackCompIso.{u + 1} kE lE).hom.app ((P(εC)).obj N) := by
    rw [← Category.assoc ((Sheaf.modulePullbackCompIso.{u + 1} εC lkE).hom.app N), ← h1]
    simp only [Category.assoc]
  have hstep2 :
      (Sheaf.modulePullbackCompIso.{u + 1} εC (RingedToposMorphism.comp kE lE)).hom.app N ≫
        (Sheaf.modulePullbackCompIso.{u + 1} kE lE).hom.app ((P(εC)).obj N) =
      (Sheaf.modulePullbackTwoIso.{u + 1} (RingedToposMorphism.associator εC kE lE)).inv.app N ≫
        (Sheaf.modulePullbackCompIso.{u + 1} (RingedToposMorphism.comp εC kE) lE).hom.app N ≫
        (P(lE)).map ((Sheaf.modulePullbackCompIso.{u + 1} εC kE).hom.app N) := by
    rw [← cancel_epi ((Sheaf.modulePullbackTwoIso.{u + 1} (RingedToposMorphism.associator εC kE lE)).hom.app N),
      Iso.hom_inv_id_app_assoc]
    exact hA3
  have hA2' : (Sheaf.modulePullbackTwoIso.{u + 1} (RingedToposMorphism.associator kZ εC' lE)).inv.app N ≫
      (Sheaf.modulePullbackCompIso.{u + 1} (RingedToposMorphism.comp kZ εC') lE).hom.app N ≫
      (P(lE)).map ((Sheaf.modulePullbackCompIso.{u + 1} kZ εC').hom.app N) =
    (Sheaf.modulePullbackCompIso.{u + 1} kZ (RingedToposMorphism.comp εC' lE)).hom.app N ≫
      (Sheaf.modulePullbackCompIso.{u + 1} εC' lE).hom.app ((P(kZ)).obj N) := by
    rw [← cancel_epi ((Sheaf.modulePullbackTwoIso.{u + 1} (RingedToposMorphism.associator kZ εC' lE)).hom.app N),
      Iso.hom_inv_id_app_assoc]
    exact hA2.symm
  rw [← cancel_epi ((Sheaf.modulePullbackCompIso.{u + 1} εC lkE).hom.app N),
    ← cancel_epi ((Sheaf.modulePullbackTwoIso.{u + 1} sq_lk).hom.app N)]
  rw [Iso.hom_inv_id_app_assoc, Iso.hom_inv_id_app_assoc]
  calc
    (Sheaf.modulePullbackTwoIso.{u + 1} sq_lk).hom.app N ≫
        (Sheaf.modulePullbackCompIso.{u + 1} εC lkE).hom.app N ≫
        (Sheaf.modulePullbackTwoIso.{u + 1} etIso).hom.app ((P(εC)).obj N) ≫
        (Sheaf.modulePullbackCompIso.{u + 1} kE lE).hom.app ((P(εC)).obj N) ≫
        (P(lE)).map ((Sheaf.modulePullbackCompIso.{u + 1} εC kE).inv.app N ≫
          (Sheaf.modulePullbackTwoIso.{u + 1} sq_k).inv.app N ≫
          (Sheaf.modulePullbackCompIso.{u + 1} kZ εC').hom.app N) ≫
        (Sheaf.modulePullbackCompIso.{u + 1} εC' lE).inv.app ((P(kZ)).obj N) ≫
        (Sheaf.modulePullbackTwoIso.{u + 1} sq_l).inv.app ((P(kZ)).obj N) ≫
        (Sheaf.modulePullbackCompIso.{u + 1} lZ εC'').hom.app ((P(kZ)).obj N)
        = ((Sheaf.modulePullbackTwoIso.{u + 1} sq_lk).hom.app N ≫
            (Sheaf.modulePullbackCompIso.{u + 1} εC lkE).hom.app N ≫
            (Sheaf.modulePullbackTwoIso.{u + 1} etIso).hom.app ((P(εC)).obj N) ≫
            (Sheaf.modulePullbackCompIso.{u + 1} kE lE).hom.app ((P(εC)).obj N)) ≫
          (P(lE)).map ((Sheaf.modulePullbackCompIso.{u + 1} εC kE).inv.app N ≫
            (Sheaf.modulePullbackTwoIso.{u + 1} sq_k).inv.app N ≫
            (Sheaf.modulePullbackCompIso.{u + 1} kZ εC').hom.app N) ≫
          (Sheaf.modulePullbackCompIso.{u + 1} εC' lE).inv.app ((P(kZ)).obj N) ≫
          (Sheaf.modulePullbackTwoIso.{u + 1} sq_l).inv.app ((P(kZ)).obj N) ≫
          (Sheaf.modulePullbackCompIso.{u + 1} lZ εC'').hom.app ((P(kZ)).obj N) := by
            simp only [Category.assoc]
    _ = (Sheaf.modulePullbackTwoIso.{u + 1} ez).hom.app N ≫
          (Sheaf.modulePullbackTwoIso.{u + 1} (RingedToposMorphism.associator kZ lZ εC'')).hom.app N ≫
          (Sheaf.modulePullbackTwoIso.{u + 1} el).hom.app N ≫
          (Sheaf.modulePullbackTwoIso.{u + 1} (RingedToposMorphism.associator kZ εC' lE)).inv.app N ≫
          (Sheaf.modulePullbackTwoIso.{u + 1} ek).hom.app N ≫
          (Sheaf.modulePullbackCompIso.{u + 1} (RingedToposMorphism.comp εC kE) lE).hom.app N ≫
          (P(lE)).map ((Sheaf.modulePullbackCompIso.{u + 1} εC kE).hom.app N) ≫
          (P(lE)).map ((Sheaf.modulePullbackCompIso.{u + 1} εC kE).inv.app N ≫
            (Sheaf.modulePullbackTwoIso.{u + 1} sq_k).inv.app N ≫
            (Sheaf.modulePullbackCompIso.{u + 1} kZ εC').hom.app N) ≫
          (Sheaf.modulePullbackCompIso.{u + 1} εC' lE).inv.app ((P(kZ)).obj N) ≫
          (Sheaf.modulePullbackTwoIso.{u + 1} sq_l).inv.app ((P(kZ)).obj N) ≫
          (Sheaf.modulePullbackCompIso.{u + 1} lZ εC'').hom.app ((P(kZ)).obj N) := by
            rw [hstep1]
            simp only [Category.assoc]
            rw [← Category.assoc ((Sheaf.modulePullbackTwoIso.{u + 1} sq_lk).hom.app N), hPhex]
            simp only [Category.assoc]
            rw [← Category.assoc ((Sheaf.modulePullbackCompIso.{u + 1} εC _).hom.app N), hstep2]
            simp only [Category.assoc, Iso.hom_inv_id_app_assoc]
    _ = (Sheaf.modulePullbackTwoIso.{u + 1} ez).hom.app N ≫
          (Sheaf.modulePullbackTwoIso.{u + 1} (RingedToposMorphism.associator kZ lZ εC'')).hom.app N ≫
          (Sheaf.modulePullbackTwoIso.{u + 1} el).hom.app N ≫
          (Sheaf.modulePullbackTwoIso.{u + 1} (RingedToposMorphism.associator kZ εC' lE)).inv.app N ≫
          (Sheaf.modulePullbackCompIso.{u + 1} (RingedToposMorphism.comp kZ εC') lE).hom.app N ≫
          (P(lE)).map ((Sheaf.modulePullbackCompIso.{u + 1} kZ εC').hom.app N) ≫
          (Sheaf.modulePullbackCompIso.{u + 1} εC' lE).inv.app ((P(kZ)).obj N) ≫
          (Sheaf.modulePullbackTwoIso.{u + 1} sq_l).inv.app ((P(kZ)).obj N) ≫
          (Sheaf.modulePullbackCompIso.{u + 1} lZ εC'').hom.app ((P(kZ)).obj N) := by
            rw [← Functor.map_comp_assoc, Iso.hom_inv_id_app_assoc, Functor.map_comp,
              Category.assoc]
            rw [← Category.assoc ((Sheaf.modulePullbackTwoIso.{u + 1} ek).hom.app N), h4]
            simp only [Category.assoc]
            rw [← Functor.map_comp_assoc, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id,
              Category.id_comp]
    _ = (Sheaf.modulePullbackTwoIso.{u + 1} ez).hom.app N ≫
          (Sheaf.modulePullbackTwoIso.{u + 1} (RingedToposMorphism.associator kZ lZ εC'')).hom.app N ≫
          (Sheaf.modulePullbackTwoIso.{u + 1} el).hom.app N ≫
          (Sheaf.modulePullbackCompIso.{u + 1} kZ (RingedToposMorphism.comp εC' lE)).hom.app N ≫
          (Sheaf.modulePullbackTwoIso.{u + 1} sq_l).inv.app ((P(kZ)).obj N) ≫
          (Sheaf.modulePullbackCompIso.{u + 1} lZ εC'').hom.app ((P(kZ)).obj N) := by
            have hA2'' := congrArg (· ≫ (Sheaf.modulePullbackCompIso.{u + 1} εC' lE).inv.app ((P(kZ)).obj N)) hA2'
            simp only [Category.assoc, Iso.hom_inv_id_app] at hA2''
            dsimp only [Functor.comp_obj] at hA2''
            rw [Category.comp_id] at hA2''
            have hA2''' := congrArg (· ≫
              (Sheaf.modulePullbackTwoIso.{u + 1} sq_l).inv.app ((P(kZ)).obj N) ≫
              (Sheaf.modulePullbackCompIso.{u + 1} lZ εC'').hom.app ((P(kZ)).obj N)) hA2''
            simp only [Category.assoc] at hA2'''
            rw [hA2''']
    _ = (Sheaf.modulePullbackTwoIso.{u + 1} ez).hom.app N ≫
          (Sheaf.modulePullbackTwoIso.{u + 1} (RingedToposMorphism.associator kZ lZ εC'')).hom.app N ≫
          (Sheaf.modulePullbackCompIso.{u + 1} kZ (RingedToposMorphism.comp lZ εC'')).hom.app N ≫
          (Sheaf.modulePullbackCompIso.{u + 1} lZ εC'').hom.app ((P(kZ)).obj N) := by
            rw [← Category.assoc ((Sheaf.modulePullbackTwoIso.{u + 1} el).hom.app N), h3]
            simp only [Category.assoc, Iso.hom_inv_id_app_assoc]
    _ = (Sheaf.modulePullbackTwoIso.{u + 1} ez).hom.app N ≫
          (Sheaf.modulePullbackCompIso.{u + 1} (RingedToposMorphism.comp kZ lZ) εC'').hom.app N ≫
          (P(εC'')).map ((Sheaf.modulePullbackCompIso.{u + 1} kZ lZ).hom.app N) := by
            rw [hA1]
    _ = (Sheaf.modulePullbackCompIso.{u + 1} lkZ εC'').hom.app N ≫
          (P(εC'')).map ((Sheaf.modulePullbackTwoIso.{u + 1} z).hom.app N ≫
            (Sheaf.modulePullbackCompIso.{u + 1} kZ lZ).hom.app N) := by
            rw [← Category.assoc ((Sheaf.modulePullbackTwoIso.{u + 1} ez).hom.app N), h2]
            simp only [Category.assoc, Functor.map_comp]

/-- Abstract assembly of `ringedTopos_square_hexagon` with a coherent pullback natural
transformation `pk, pl, plk, pc`. -/
private theorem ringedTopos_square_hexagon_assembly
    {C₁ C₂ C₃ D₁ D₂ D₃ : Type (u + 1)}
    [Category.{u + 1} C₁] [Category.{u + 1} C₂] [Category.{u + 1} C₃]
    [Category.{u + 1} D₁] [Category.{u + 1} D₂] [Category.{u + 1} D₃]
    {J₁ : GrothendieckTopology C₁} {J₂ : GrothendieckTopology C₂} {J₃ : GrothendieckTopology C₃}
    {K₁ : GrothendieckTopology D₁} {K₂ : GrothendieckTopology D₂} {K₃ : GrothendieckTopology D₃}
    [J₁.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [J₂.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [J₃.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [K₁.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [K₂.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [K₃.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [HasWeakSheafify J₂ AddCommGrpCat.{u + 1}] [J₂.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    [HasWeakSheafify J₃ AddCommGrpCat.{u + 1}] [J₃.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    [HasWeakSheafify K₁ AddCommGrpCat.{u + 1}] [K₁.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    [HasWeakSheafify K₂ AddCommGrpCat.{u + 1}] [K₂.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    [HasWeakSheafify K₃ AddCommGrpCat.{u + 1}] [K₃.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    {R₁ : Sheaf J₁ CommRingCat.{u + 1}} {R₂ : Sheaf J₂ CommRingCat.{u + 1}}
    {R₃ : Sheaf J₃ CommRingCat.{u + 1}}
    {S₁ : Sheaf K₁ CommRingCat.{u + 1}} {S₂ : Sheaf K₂ CommRingCat.{u + 1}}
    {S₃ : Sheaf K₃ CommRingCat.{u + 1}}
    (kZ : RingedToposMorphism R₁ R₂) (lZ : RingedToposMorphism R₂ R₃)
    (lkZ : RingedToposMorphism R₁ R₃)
    (kE : RingedToposMorphism S₁ S₂) (lE : RingedToposMorphism S₂ S₃)
    (lkE : RingedToposMorphism S₁ S₃)
    (εC : RingedToposMorphism R₁ S₁) (εC' : RingedToposMorphism R₂ S₂)
    (εC'' : RingedToposMorphism R₃ S₃)
    (z : RingedToposMorphism.Iso lkZ (RingedToposMorphism.comp kZ lZ))
    (sq_k : RingedToposMorphism.Iso (RingedToposMorphism.comp kZ εC')
      (RingedToposMorphism.comp εC kE))
    (sq_l : RingedToposMorphism.Iso (RingedToposMorphism.comp lZ εC'')
      (RingedToposMorphism.comp εC' lE))
    (sq_lk : RingedToposMorphism.Iso (RingedToposMorphism.comp lkZ εC'')
      (RingedToposMorphism.comp εC lkE))
    (etIso : RingedToposMorphism.Iso lkE (RingedToposMorphism.comp kE lE))
    [Quiver.IsThin C₁]
    {N : SheafOfModules.{u + 1} (ringCatSheaf R₁)}
    {N' : SheafOfModules.{u + 1} (ringCatSheaf R₂)}
    {N'' N''' : SheafOfModules.{u + 1} (ringCatSheaf R₃)}
    (pk : (P(kZ)).obj N ⟶ N') (pl : (P(lZ)).obj N' ⟶ N'') (pc : N'' ⟶ N''')
    (plk : (P(lkZ)).obj N ⟶ N''')
    (hcomp : plk = (Sheaf.modulePullbackTwoIso.{u + 1} z).hom.app N ≫
      (Sheaf.modulePullbackCompIso.{u + 1} kZ lZ).hom.app N ≫ (P(lZ)).map pk ≫ pl ≫ pc) :
    (Sheaf.modulePullbackTwoIso.{u + 1} etIso).hom.app ((P(εC)).obj N) ≫
      (Sheaf.modulePullbackCompIso.{u + 1} kE lE).hom.app ((P(εC)).obj N) ≫
      (P(lE)).map ((Sheaf.modulePullbackCompIso.{u + 1} εC kE).inv.app N ≫
        (Sheaf.modulePullbackTwoIso.{u + 1} sq_k).inv.app N ≫
        (Sheaf.modulePullbackCompIso.{u + 1} kZ εC').hom.app N ≫ (P(εC')).map pk) ≫
      (Sheaf.modulePullbackCompIso.{u + 1} εC' lE).inv.app N' ≫
      (Sheaf.modulePullbackTwoIso.{u + 1} sq_l).inv.app N' ≫
      (Sheaf.modulePullbackCompIso.{u + 1} lZ εC'').hom.app N' ≫
      (P(εC'')).map pl ≫
      (P(εC'')).map pc =
    (Sheaf.modulePullbackCompIso.{u + 1} εC lkE).inv.app N ≫
      (Sheaf.modulePullbackTwoIso.{u + 1} sq_lk).inv.app N ≫
      (Sheaf.modulePullbackCompIso.{u + 1} lkZ εC'').hom.app N ≫ (P(εC'')).map plk := by
  have hModHex := ringedTopos_square_hexagon kZ lZ lkZ kE lE lkE εC εC' εC'' z sq_k sq_l sq_lk etIso N
  have hnat_l :
      (P(lE)).map ((P(εC')).map pk) ≫
        (Sheaf.modulePullbackCompIso.{u + 1} εC' lE).inv.app N' ≫
        (Sheaf.modulePullbackTwoIso.{u + 1} sq_l).inv.app N' ≫
        (Sheaf.modulePullbackCompIso.{u + 1} lZ εC'').hom.app N' =
      (Sheaf.modulePullbackCompIso.{u + 1} εC' lE).inv.app ((P(kZ)).obj N) ≫
        (Sheaf.modulePullbackTwoIso.{u + 1} sq_l).inv.app ((P(kZ)).obj N) ≫
        (Sheaf.modulePullbackCompIso.{u + 1} lZ εC'').hom.app ((P(kZ)).obj N) ≫
        (P(εC'')).map ((P(lZ)).map pk) := by
    have h := (((Sheaf.modulePullbackCompIso.{u + 1} εC' lE).symm ≪≫
      (Sheaf.modulePullbackTwoIso.{u + 1} sq_l).symm ≪≫
      Sheaf.modulePullbackCompIso.{u + 1} lZ εC'').hom).naturality pk
    dsimp only [Functor.comp_obj, Functor.comp_map] at h
    simpa only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Functor.comp_obj,
      Category.assoc] using h
  have hModHex' :
      (Sheaf.modulePullbackTwoIso.{u + 1} etIso).hom.app ((P(εC)).obj N) ≫
        (Sheaf.modulePullbackCompIso.{u + 1} kE lE).hom.app ((P(εC)).obj N) ≫
        (P(lE)).map ((Sheaf.modulePullbackCompIso.{u + 1} εC kE).inv.app N) ≫
        (P(lE)).map ((Sheaf.modulePullbackTwoIso.{u + 1} sq_k).inv.app N) ≫
        (P(lE)).map ((Sheaf.modulePullbackCompIso.{u + 1} kZ εC').hom.app N) ≫
        (Sheaf.modulePullbackCompIso.{u + 1} εC' lE).inv.app ((P(kZ)).obj N) ≫
        (Sheaf.modulePullbackTwoIso.{u + 1} sq_l).inv.app ((P(kZ)).obj N) ≫
        (Sheaf.modulePullbackCompIso.{u + 1} lZ εC'').hom.app ((P(kZ)).obj N) =
      (Sheaf.modulePullbackCompIso.{u + 1} εC lkE).inv.app N ≫
        (Sheaf.modulePullbackTwoIso.{u + 1} sq_lk).inv.app N ≫
        (Sheaf.modulePullbackCompIso.{u + 1} lkZ εC'').hom.app N ≫
        (P(εC'')).map ((Sheaf.modulePullbackTwoIso.{u + 1} z).hom.app N) ≫
        (P(εC'')).map ((Sheaf.modulePullbackCompIso.{u + 1} kZ lZ).hom.app N) := by
    simpa only [Functor.map_comp, Category.assoc] using hModHex
  rw [Functor.map_comp, Functor.map_comp, Functor.map_comp]
  simp only [Category.assoc]
  have hnat_l' := congrArg (· ≫ (P(εC'')).map pl ≫ (P(εC'')).map pc) hnat_l
  simp only [Category.assoc] at hnat_l'
  rw [hnat_l']
  have hModHex'' := congrArg (· ≫
    (P(εC'')).map ((P(lZ)).map pk) ≫ (P(εC'')).map pl ≫ (P(εC'')).map pc) hModHex'
  simp only [Category.assoc] at hModHex''
  rw [hModHex'', hcomp]
  simp only [Functor.map_comp]

/-- Composition of `etaleModuleTwoIso` and `etaleModuleCompIso` in terms of `modulePullbackTwoIso`. -/
private theorem etaleModuleTwoIso_comp_etaleModuleCompIso
    {X Y Z : StackInGroupoids.{u}} (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (hZ : IsDeligneMumford Z)
    (w : StackInGroupoids.Hom Y X) (m : StackInGroupoids.Hom Z Y)
    {g : StackInGroupoids.Hom Z X} (α : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := Z.toSchPseudofunctor) (G := X.toSchPseudofunctor)) g (m.vcomp w))
    (M : Mod[X]) :
    (etaleModuleTwoIso α hX hZ).hom.app M ≫ (etaleModuleCompIso w m hX hY hZ).hom.app M =
      (Sheaf.modulePullbackTwoIso.{u + 1}
        ((etaleRingedToposTwoCellIso hX hZ α).trans
          (etaleRingedToposCompositionIso w m hX hY hZ))).hom.app M ≫
        (Sheaf.modulePullbackCompIso.{u + 1} E[w, hX, hY] E[m, hY, hZ]).hom.app M := by
  rw [etaleModuleTwoIso_eq, etaleModuleCompIso_eq,
    Sheaf.modulePullback_coherence.{u + 1}.2.1]
  simp only [Iso.trans_hom, NatTrans.comp_app, Category.assoc]

/-- Ordinary module-pullback hexagon for composable scheme morphisms `l : C'' ⟶ C'` and
`k : C' ⟶ C`: the étale-to-Zariski ordinary pullback comparison is coherent with composition. -/
private theorem schemeNativeEtalePullbackIso_comp {C'' C' C : Scheme.{u}}
    (l : C'' ⟶ C') (k : C' ⟶ C) (M : C.Modules) :
    (etaleModuleTwoIso (eqToIso (HodgeAtoms.Stack.schemeStackMap_comp_eq l k))
        DM[C] DM[C'']).hom.app
          ((P(etaleZariskiRingedToposMorphism C)).obj ((nativeZariskiModuleLift C).obj M)) ≫
      (etaleModuleCompIso (schemeStackMap k) (schemeStackMap l)
        DM[C] DM[C'] DM[C'']).hom.app
          ((P(etaleZariskiRingedToposMorphism C)).obj ((nativeZariskiModuleLift C).obj M)) ≫
      (P(E[schemeStackMap l, DM[C'], DM[C'']])).map ((schemeNativeEtalePullbackIso k).hom.app M) ≫
      (schemeNativeEtalePullbackIso l).hom.app ((Scheme.Modules.pullback k).obj M) ≫
      (P(etaleZariskiRingedToposMorphism C'')).map ((nativeZariskiModuleLift C'').map
        ((Scheme.Modules.pullbackComp l k).hom.app M)) =
    (schemeNativeEtalePullbackIso (l ≫ k)).hom.app M := by
  let z := (zariskiLiftedRingedToposMorphism_comp_iso_nonempty l k).some
  haveI : Quiver.IsThin (AsSmall.{u + 1} C.Opens) := fun U V =>
    ⟨fun x y => ULift.ext (Subsingleton.elim _ _)⟩
  have hEt := etaleModuleTwoIso_comp_etaleModuleCompIso
    (X := schemeStack C) (Y := schemeStack C') (Z := schemeStack C'')
    DM[C] DM[C'] DM[C''] (schemeStackMap k) (schemeStackMap l)
    (eqToIso (HodgeAtoms.Stack.schemeStackMap_comp_eq l k))
    ((P(etaleZariskiRingedToposMorphism C)).obj ((nativeZariskiModuleLift C).obj M))
  rw [schemeNativeEtalePullbackIso_hom_app k M,
    schemeNativeEtalePullbackIso_hom_app l ((Scheme.Modules.pullback k).obj M),
    schemeNativeEtalePullbackIso_hom_app (l ≫ k) M,
    ← Category.assoc ((etaleModuleTwoIso _ _ _).hom.app _), hEt]
  rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc]
  refine ringedTopos_square_hexagon_assembly
    (zariskiLiftedRingedToposMorphism.{u, u + 1} k)
    (zariskiLiftedRingedToposMorphism.{u, u + 1} l)
    (zariskiLiftedRingedToposMorphism.{u, u + 1} (l ≫ k))
    E[schemeStackMap k, DM[C], DM[C']]
    E[schemeStackMap l, DM[C'], DM[C'']]
    E[schemeStackMap (l ≫ k), DM[C], DM[C'']]
    (etaleZariskiRingedToposMorphism C)
    (etaleZariskiRingedToposMorphism C')
    (etaleZariskiRingedToposMorphism C'')
    z
    (schemeEtaleZariskiRingedSquare k).choose
    (schemeEtaleZariskiRingedSquare l).choose
    (schemeEtaleZariskiRingedSquare (l ≫ k)).choose
    ((etaleRingedToposTwoCellIso (X := schemeStack C) (Y := schemeStack C'') DM[C] DM[C'']
      (eqToIso (HodgeAtoms.Stack.schemeStackMap_comp_eq l k))).trans
      (etaleRingedToposCompositionIso (X := schemeStack C) (Y := schemeStack C')
        (Z := schemeStack C'') (schemeStackMap k) (schemeStackMap l) DM[C] DM[C'] DM[C'']))
    ((HodgeAtoms.Stack.nativeZariskiLift_pullback k).app M)
    ((HodgeAtoms.Stack.nativeZariskiLift_pullback l).app ((Scheme.Modules.pullback k).obj M))
    ((nativeZariskiModuleLift C'').map ((Scheme.Modules.pullbackComp l k).hom.app M))
    ((HodgeAtoms.Stack.nativeZariskiLift_pullback (l ≫ k)).app M)
    (HodgeAtoms.Stack.nativeZariskiLift_pullback_comp l k z M)

/-- Composition / pasting law for the small-étale nodal dualizing line base-change isomorphism. -/
theorem schemeNodalEtaleLineBaseChangeIso_comp
    {S C S' C' S'' C'' : Scheme.{u}}
    {f : C ⟶ S} {f' : C' ⟶ S'} {f'' : C'' ⟶ S''}
    {g : S' ⟶ S} {k : C' ⟶ C} {h : S'' ⟶ S'} {l : C'' ⟶ C'}
    (hf : PrestableFamily f)
    (sq : IsPullback k f' f g) (sq' : IsPullback l f'' f' h) :
    letI := hf
    letI := PrestableFamily.of_isPullback sq
    letI := PrestableFamily.of_isPullback sq'
    (etaleModuleTwoIso (eqToIso (HodgeAtoms.Stack.schemeStackMap_comp_eq l k))
        DM[C] DM[C'']).hom.app (schemeNodalEtaleLine f) ≫
      (etaleModuleCompIso (schemeStackMap k) (schemeStackMap l)
        DM[C] DM[C'] DM[C'']).hom.app (schemeNodalEtaleLine f) ≫
      (P(E[schemeStackMap l, DM[C'], DM[C'']])).map
        (schemeNodalEtaleLineBaseChangeIso hf sq).hom ≫
      (schemeNodalEtaleLineBaseChangeIso (PrestableFamily.of_isPullback sq) sq').hom =
    (schemeNodalEtaleLineBaseChangeIso hf (sq'.paste_horiz sq)).hom := by
  letI := hf
  letI := PrestableFamily.of_isPullback sq
  letI := PrestableFamily.of_isPullback sq'
  let lE := E[schemeStackMap l, DM[C'], DM[C'']]
  let εC' := etaleZariskiRingedToposMorphism C'
  let εC'' := etaleZariskiRingedToposMorphism C''
  have hbc :
      schemeNodalDualizingLineBaseChangeIso hf (sq'.paste_horiz sq) =
        ((Scheme.Modules.pullbackComp l k).app ωs[f]).symm ≪≫
          (Scheme.Modules.pullback l).mapIso (schemeNodalDualizingLineBaseChangeIso hf sq) ≪≫
          schemeNodalDualizingLineBaseChangeIso (PrestableFamily.of_isPullback sq) sq' :=
    ((ExistsUnique.exists schemeNodalDualizingLine_baseChange).choose_spec.2.2.2.2.1
      hf sq sq').1
  have hnat_l := (schemeNativeEtalePullbackIso l).hom.naturality
    (schemeNodalDualizingLineBaseChangeIso hf sq).hom
  dsimp only [Functor.comp_map] at hnat_l
  dsimp only [schemeNodalEtaleLineBaseChangeIso]
  simp only [Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Functor.map_comp, Category.assoc]
  rw [← Category.assoc ((P(lE)).map ((P(εC')).map _)), hnat_l]
  simp only [Category.assoc]
  have hcomp := schemeNativeEtalePullbackIso_comp l k ωs[f]
  have hbc_hom :
      ((Scheme.Modules.pullbackComp l k).hom.app ωs[f]) ≫
        (schemeNodalDualizingLineBaseChangeIso hf (sq'.paste_horiz sq)).hom =
      (Scheme.Modules.pullback l).map (schemeNodalDualizingLineBaseChangeIso hf sq).hom ≫
        (schemeNodalDualizingLineBaseChangeIso (PrestableFamily.of_isPullback sq) sq').hom := by
    have h := congrArg Iso.hom hbc
    simp only [Iso.trans_hom, Iso.symm_hom, Iso.app_inv, Functor.mapIso_hom] at h
    rw [h, Iso.hom_inv_id_app_assoc]
  calc
    (etaleModuleTwoIso (eqToIso (HodgeAtoms.Stack.schemeStackMap_comp_eq l k))
        DM[C] DM[C'']).hom.app (schemeNodalEtaleLine f) ≫
      (etaleModuleCompIso (schemeStackMap k) (schemeStackMap l)
        DM[C] DM[C'] DM[C'']).hom.app (schemeNodalEtaleLine f) ≫
      (P(lE)).map ((schemeNativeEtalePullbackIso k).hom.app ωs[f]) ≫
      (schemeNativeEtalePullbackIso l).hom.app ((Scheme.Modules.pullback k).obj ωs[f]) ≫
      (P(εC'')).map ((nativeZariskiModuleLift C'').map
        ((Scheme.Modules.pullback l).map (schemeNodalDualizingLineBaseChangeIso hf sq).hom)) ≫
      (P(εC'')).map ((nativeZariskiModuleLift C'').map
        (schemeNodalDualizingLineBaseChangeIso (PrestableFamily.of_isPullback sq) sq').hom)
        = (etaleModuleTwoIso (eqToIso (HodgeAtoms.Stack.schemeStackMap_comp_eq l k))
              DM[C] DM[C'']).hom.app (schemeNodalEtaleLine f) ≫
            (etaleModuleCompIso (schemeStackMap k) (schemeStackMap l)
              DM[C] DM[C'] DM[C'']).hom.app (schemeNodalEtaleLine f) ≫
            (P(lE)).map ((schemeNativeEtalePullbackIso k).hom.app ωs[f]) ≫
            (schemeNativeEtalePullbackIso l).hom.app ((Scheme.Modules.pullback k).obj ωs[f]) ≫
            (P(εC'')).map ((nativeZariskiModuleLift C'').map
              ((Scheme.Modules.pullbackComp l k).hom.app ωs[f])) ≫
            (P(εC'')).map ((nativeZariskiModuleLift C'').map
              (schemeNodalDualizingLineBaseChangeIso hf (sq'.paste_horiz sq)).hom) := by
            simp only [← Functor.map_comp, hbc_hom]
    _ = (schemeNativeEtalePullbackIso (l ≫ k)).hom.app ωs[f] ≫
          (P(εC'')).map ((nativeZariskiModuleLift C'').map
            (schemeNodalDualizingLineBaseChangeIso hf (sq'.paste_horiz sq)).hom) := by
          dsimp only [schemeNodalEtaleLine, lE, εC'']
          have h1 := congrArg (· ≫ (P(etaleZariskiRingedToposMorphism C'')).map
            ((nativeZariskiModuleLift C'').map
              (schemeNodalDualizingLineBaseChangeIso hf (sq'.paste_horiz sq)).hom)) hcomp
          simpa only [Category.assoc] using h1

/-- Equality of `schemeStackMap (𝟙 C)` with the identity 1-morphism of `schemeStack C`. -/
theorem schemeStackMap_id_eq (C : Scheme.{u}) :
    schemeStackMap (𝟙 C) = Pseudofunctor.StrongTrans.id (schemeStack C).toSchPseudofunctor := by
  exact HodgeAtoms.Stack.strongTrans_eq_of_pt (P := yoneda.obj C) (fun _ _ => by
    rw [HodgeAtoms.schemeStackMap_def, yoneda.map_id]; rfl)

/-- Any two parallel 2-cells into a scheme stack are equal (discrete fibers). -/
private theorem schemeStack_cell_eq {X : StackInGroupoids.{u}} {C : Scheme.{u}}
    {u v : StackInGroupoids.Hom X (schemeStack C)}
    (α β : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := X.toSchPseudofunctor) (G := (schemeStack C).toSchPseudofunctor)) u v) :
    α = β := by
  apply Iso.ext
  ext T x
  rcases T with ⟨T⟩
  exact @Subsingleton.elim _
    (HodgeAtoms.Stack.instSubsingletonHomαCategoryObjLocallyDiscreteOppositeCatPresheafPseudofunctorMkOp
      (F := yoneda.obj C) (T := T.unop)
      ((u.app ⟨T⟩).toFunctor.obj x) ((v.app ⟨T⟩).toFunctor.obj x)) _ _

/-- Abstract cancellation of an endofunctor identity isomorphism against a left-unit 2-cell. -/
private theorem endofunctor_idIso_cancel {C : Type*} [Category C]
    {G H : C ⥤ C} (η : G ≅ 𝟭 C) (c : H ≅ G ⋙ G) (t : H ≅ G) (tinv : G ⟶ H)
    (hlu : t = c ≪≫ Functor.isoWhiskerLeft G η ≪≫ Functor.rightUnitor G)
    (L : C) (htinv : tinv.app L ≫ t.hom.app L = 𝟙 (G.obj L)) :
    tinv.app L ≫ c.hom.app L ≫ G.map (η.hom.app L) = 𝟙 (G.obj L) := by
  have hnat : G.map (η.hom.app L) ≫ η.hom.app L = η.hom.app (G.obj L) ≫ η.hom.app L :=
    η.hom.naturality (η.hom.app L)
  have hmap : G.map (η.hom.app L) = η.hom.app (G.obj L) :=
    (cancel_mono (η.hom.app L)).mp hnat
  have ht : t.hom.app L = c.hom.app L ≫ η.hom.app (G.obj L) := by
    rw [hlu]; simp
  rw [hmap, ← ht, htinv]

/-- Left-unit decomposition of `etaleModuleTwoIso` on any Deligne–Mumford stack. -/
private theorem etaleModule_leftUnitor_eq {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X) :
    etaleModuleTwoIso
        (Bicategory.leftUnitor (a := X.toSchPseudofunctor) (b := X.toSchPseudofunctor)
          (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor)) hX hX =
      etaleModuleCompIso (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor)
          (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor) hX hX hX ≪≫
        Functor.isoWhiskerLeft
          (Sheaf.modulePullback.{u + 1} (Oet[X]) (Oet[X])
            E[Pseudofunctor.StrongTrans.id X.toSchPseudofunctor, hX, hX])
          (etaleModuleIdIso X hX) ≪≫
        Functor.rightUnitor _ := by
  let idX := Pseudofunctor.StrongTrans.id X.toSchPseudofunctor
  let lu := Bicategory.leftUnitor (a := X.toSchPseudofunctor) (b := X.toSchPseudofunctor) idX
  let F := E[idX, hX, hX]
  let IX := RingedToposMorphism.id (Oet[X])
  let PF := Sheaf.modulePullback.{u + 1} (Oet[X]) (Oet[X]) F
  obtain ⟨e, he_alpha, hlu⟩ := etaleRingedTopos_leftUnit hX hX idX
  obtain ⟨e', he'_alpha, hPe'⟩ :=
    (Sheaf.modulePullback_coherence.{u + 1}.2.2.2.2 F F F IX).2
      (etaleRingedToposIdentityIso X hX)
  have hee' : e = e' := by
    apply RingedToposMorphism.Iso.ext
    apply geometricIso_ext_alpha
    exact he_alpha.trans he'_alpha.symm
  rw [hee'] at hlu
  have hru := (Sheaf.modulePullback_coherence.{u + 1}.2.2.2.1 F).2
  change etaleModuleTwoIso lu hX hX =
    etaleModuleCompIso idX idX hX hX hX ≪≫
      Functor.isoWhiskerLeft PF (etaleModuleIdIso X hX) ≪≫
      Functor.rightUnitor PF
  rw [etaleModuleTwoIso_eq, hlu, Sheaf.modulePullback_coherence.{u + 1}.2.1,
    Sheaf.modulePullback_coherence.{u + 1}.2.1, etaleModuleCompIso_eq,
    etaleModuleIdIso_eq, ← hru]
  calc
    Sheaf.modulePullbackTwoIso.{u + 1} (etaleRingedToposCompositionIso idX idX hX hX hX) ≪≫
        Sheaf.modulePullbackTwoIso.{u + 1} e' ≪≫
        (Sheaf.modulePullbackCompIso.{u + 1} F IX ≪≫
          Functor.isoWhiskerLeft PF (Sheaf.modulePullbackIdIso.{u + 1} (Oet[X])) ≪≫
          Functor.rightUnitor PF)
        = Sheaf.modulePullbackTwoIso.{u + 1} (etaleRingedToposCompositionIso idX idX hX hX hX) ≪≫
            (Sheaf.modulePullbackTwoIso.{u + 1} e' ≪≫ Sheaf.modulePullbackCompIso.{u + 1} F IX) ≪≫
            Functor.isoWhiskerLeft PF (Sheaf.modulePullbackIdIso.{u + 1} (Oet[X])) ≪≫
            Functor.rightUnitor PF := by
          simp only [Iso.trans_assoc]
    _ = Sheaf.modulePullbackTwoIso.{u + 1} (etaleRingedToposCompositionIso idX idX hX hX hX) ≪≫
          (Sheaf.modulePullbackCompIso.{u + 1} F F ≪≫
            Functor.isoWhiskerLeft PF
              (Sheaf.modulePullbackTwoIso.{u + 1} (etaleRingedToposIdentityIso X hX))) ≪≫
          Functor.isoWhiskerLeft PF (Sheaf.modulePullbackIdIso.{u + 1} (Oet[X])) ≪≫
          Functor.rightUnitor PF := by
          rw [hPe']
    _ = (Sheaf.modulePullbackTwoIso.{u + 1} (etaleRingedToposCompositionIso idX idX hX hX hX) ≪≫
          Sheaf.modulePullbackCompIso.{u + 1} F F) ≪≫
          Functor.isoWhiskerLeft PF
            (Sheaf.modulePullbackTwoIso.{u + 1} (etaleRingedToposIdentityIso X hX) ≪≫
              Sheaf.modulePullbackIdIso.{u + 1} (Oet[X])) ≪≫
          Functor.rightUnitor PF := by
          simp only [Iso.trans_assoc, Functor.isoWhiskerLeft_trans]

/-- Abstract left-unit cancellation for a functor `G : C ⥤ D` and an identity iso `η : I ≅ 𝟭 D`. -/
private theorem functor_leftUnit_cancel {C D : Type*} [Category C] [Category D]
    {G H : C ⥤ D} {I : D ⥤ D} (η : I ≅ 𝟭 D) (c : H ≅ G ⋙ I) (t : H ≅ G) (tinv : G ⟶ H)
    (h : t = c ≪≫ Functor.isoWhiskerLeft G η ≪≫ Functor.rightUnitor G)
    (M : C) (hi : tinv.app M ≫ t.hom.app M = 𝟙 (G.obj M)) :
    tinv.app M ≫ c.hom.app M ≫ η.hom.app (G.obj M) = 𝟙 (G.obj M) := by
  have ht : t.hom.app M = c.hom.app M ≫ η.hom.app (G.obj M) := by
    rw [h]; simp
  rw [← ht, hi]

/-- Abstract left-unit cancellation for any morphism of Deligne–Mumford stacks `g : Y ⟶ X`. -/
theorem etaleModule_leftUnit_cancel {X Y : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (g : StackInGroupoids.Hom Y X) (L : Mod[X]) :
    (etaleModuleTwoIso (Bicategory.leftUnitor (a := Y.toSchPseudofunctor)
        (b := X.toSchPseudofunctor) g).symm hX hY).hom.app L ≫
      (etaleModuleCompIso g (Pseudofunctor.StrongTrans.id Y.toSchPseudofunctor) hX hY hY).hom.app L ≫
      (etaleModuleIdIso Y hY).hom.app
        ((Sheaf.modulePullback.{u + 1} (Oet[X]) (Oet[Y]) E[g, hX, hY]).obj L) = 𝟙 _ := by
  let idY := Pseudofunctor.StrongTrans.id Y.toSchPseudofunctor
  let lu := Bicategory.leftUnitor (a := Y.toSchPseudofunctor) (b := X.toSchPseudofunctor) g
  let F := E[g, hX, hY]
  let IY := RingedToposMorphism.id (Oet[Y])
  let PF := Sheaf.modulePullback.{u + 1} (Oet[X]) (Oet[Y]) F
  obtain ⟨e, he_alpha, hlu⟩ := etaleRingedTopos_leftUnit hX hY g
  obtain ⟨e', he'_alpha, hPe'⟩ :=
    (Sheaf.modulePullback_coherence.{u + 1}.2.2.2.2 F F E[idY, hY, hY] IY).2
      (etaleRingedToposIdentityIso Y hY)
  have hee' : e = e' := by
    apply RingedToposMorphism.Iso.ext
    apply geometricIso_ext_alpha
    exact he_alpha.trans he'_alpha.symm
  rw [hee'] at hlu
  have hru := (Sheaf.modulePullback_coherence.{u + 1}.2.2.2.1 F).2
  have hlu_mod :
      etaleModuleTwoIso lu hX hY =
        etaleModuleCompIso g idY hX hY hY ≪≫
          Functor.isoWhiskerLeft PF (etaleModuleIdIso Y hY) ≪≫
          Functor.rightUnitor PF := by
    rw [etaleModuleTwoIso_eq, hlu, Sheaf.modulePullback_coherence.{u + 1}.2.1,
      Sheaf.modulePullback_coherence.{u + 1}.2.1, etaleModuleCompIso_eq,
      etaleModuleIdIso_eq, ← hru]
    calc
      Sheaf.modulePullbackTwoIso.{u + 1} (etaleRingedToposCompositionIso g idY hX hY hY) ≪≫
          Sheaf.modulePullbackTwoIso.{u + 1} e' ≪≫
          (Sheaf.modulePullbackCompIso.{u + 1} F IY ≪≫
            Functor.isoWhiskerLeft PF (Sheaf.modulePullbackIdIso.{u + 1} (Oet[Y])) ≪≫
            Functor.rightUnitor PF)
          = Sheaf.modulePullbackTwoIso.{u + 1} (etaleRingedToposCompositionIso g idY hX hY hY) ≪≫
              (Sheaf.modulePullbackTwoIso.{u + 1} e' ≪≫ Sheaf.modulePullbackCompIso.{u + 1} F IY) ≪≫
              Functor.isoWhiskerLeft PF (Sheaf.modulePullbackIdIso.{u + 1} (Oet[Y])) ≪≫
              Functor.rightUnitor PF := by
            simp only [Iso.trans_assoc]
      _ = Sheaf.modulePullbackTwoIso.{u + 1} (etaleRingedToposCompositionIso g idY hX hY hY) ≪≫
            (Sheaf.modulePullbackCompIso.{u + 1} F E[idY, hY, hY] ≪≫
              Functor.isoWhiskerLeft PF
                (Sheaf.modulePullbackTwoIso.{u + 1} (etaleRingedToposIdentityIso Y hY))) ≪≫
            Functor.isoWhiskerLeft PF (Sheaf.modulePullbackIdIso.{u + 1} (Oet[Y])) ≪≫
            Functor.rightUnitor PF := by
            rw [hPe']
      _ = (Sheaf.modulePullbackTwoIso.{u + 1} (etaleRingedToposCompositionIso g idY hX hY hY) ≪≫
            Sheaf.modulePullbackCompIso.{u + 1} F E[idY, hY, hY]) ≪≫
            Functor.isoWhiskerLeft PF
              (Sheaf.modulePullbackTwoIso.{u + 1} (etaleRingedToposIdentityIso Y hY) ≪≫
                Sheaf.modulePullbackIdIso.{u + 1} (Oet[Y])) ≪≫
            Functor.rightUnitor PF := by
            simp only [Iso.trans_assoc, Functor.isoWhiskerLeft_trans]
  have htr : (etaleRingedToposTwoCellIso hX hY lu.symm).trans
      (etaleRingedToposTwoCellIso hX hY lu) = RingedToposMorphism.Iso.refl F := by
    have h1 := etaleRingedToposTwoCellIso_trans hX hY lu.symm lu
    rw [← h1]
    have hsym : lu.symm ≪≫ lu = @Iso.refl _ (Pseudofunctor.StrongTrans.homCategory
        (F := Y.toSchPseudofunctor) (G := X.toSchPseudofunctor)) g := Iso.symm_self_id lu
    rw [hsym]
    apply RingedToposMorphism.Iso.ext
    apply geometricIso_ext_alpha
    exact etaleRingedToposTwoCellIso_eqToIso_alpha hX hY (rfl : g = g)
  have hc_inv :
      (etaleModuleTwoIso lu.symm hX hY).hom.app L ≫
        (etaleModuleTwoIso lu hX hY).hom.app L = 𝟙 _ := by
    rw [etaleModuleTwoIso_eq, etaleModuleTwoIso_eq]
    have hmod := congrArg (fun α => (Sheaf.modulePullbackTwoIso.{u + 1} α).hom.app L) htr
    rw [Sheaf.modulePullback_coherence.{u + 1}.2.1,
      Sheaf.modulePullback_coherence.{u + 1}.1] at hmod
    simpa only [Iso.trans_hom, Iso.refl_hom, NatTrans.comp_app, NatTrans.id_app] using hmod
  exact functor_leftUnit_cancel (etaleModuleIdIso Y hY) (etaleModuleCompIso g idY hX hY hY)
    (etaleModuleTwoIso lu hX hY) (etaleModuleTwoIso lu.symm hX hY).hom hlu_mod L hc_inv

/-- Abstract left-unit cancellation for `etaleModuleIdIso` on any Deligne–Mumford stack. -/
private theorem etaleModule_id_cancel {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (L : Mod[X]) :
    (etaleModuleTwoIso (Bicategory.leftUnitor (a := X.toSchPseudofunctor)
        (b := X.toSchPseudofunctor) (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor)).symm
        hX hX).hom.app L ≫
      (etaleModuleCompIso (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor)
        (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor) hX hX hX).hom.app L ≫
      (Sheaf.modulePullback.{u + 1} _ _
        E[Pseudofunctor.StrongTrans.id X.toSchPseudofunctor, hX, hX]).map
        ((etaleModuleIdIso X hX).hom.app L) = 𝟙 _ := by
  let idX := Pseudofunctor.StrongTrans.id X.toSchPseudofunctor
  let lu := Bicategory.leftUnitor (a := X.toSchPseudofunctor) (b := X.toSchPseudofunctor) idX
  let F := E[idX, hX, hX]
  have htr : (etaleRingedToposTwoCellIso hX hX lu.symm).trans
      (etaleRingedToposTwoCellIso hX hX lu) = RingedToposMorphism.Iso.refl F := by
    have h1 := etaleRingedToposTwoCellIso_trans hX hX lu.symm lu
    rw [← h1]
    have hsym : lu.symm ≪≫ lu = @Iso.refl _ (Pseudofunctor.StrongTrans.homCategory
        (F := X.toSchPseudofunctor) (G := X.toSchPseudofunctor)) idX := Iso.symm_self_id lu
    rw [hsym]
    apply RingedToposMorphism.Iso.ext
    apply geometricIso_ext_alpha
    exact etaleRingedToposTwoCellIso_eqToIso_alpha hX hX (rfl : idX = idX)
  have hc_inv :
      (etaleModuleTwoIso lu.symm hX hX).hom.app L ≫
        (etaleModuleTwoIso lu hX hX).hom.app L = 𝟙 _ := by
    rw [etaleModuleTwoIso_eq, etaleModuleTwoIso_eq]
    have hmod := congrArg (fun α => (Sheaf.modulePullbackTwoIso.{u + 1} α).hom.app L) htr
    rw [Sheaf.modulePullback_coherence.{u + 1}.2.1,
      Sheaf.modulePullback_coherence.{u + 1}.1] at hmod
    simpa only [Iso.trans_hom, Iso.refl_hom, NatTrans.comp_app, NatTrans.id_app] using hmod
  exact endofunctor_idIso_cancel (etaleModuleIdIso X hX)
    (etaleModuleCompIso idX idX hX hX hX)
    (etaleModuleTwoIso lu hX hX)
    (etaleModuleTwoIso lu.symm hX hX).hom
    (etaleModule_leftUnitor_eq hX) L hc_inv

/-- `etaleModuleTwoIso` sends a reflexive equality 2-cell to `Iso.refl`. -/
private theorem etaleModuleTwoIso_eqToIso_refl {X Y : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (g : StackInGroupoids.Hom Y X) :
    etaleModuleTwoIso (@eqToIso _ (Pseudofunctor.StrongTrans.homCategory
      (F := Y.toSchPseudofunctor) (G := X.toSchPseudofunctor))
      _ _ (rfl : g = g)) hX hY = Iso.refl _ := by
  rw [etaleModuleTwoIso_eq]
  have : etaleRingedToposTwoCellIso hX hY
      (@eqToIso _ (Pseudofunctor.StrongTrans.homCategory
        (F := Y.toSchPseudofunctor) (G := X.toSchPseudofunctor))
        _ _ (rfl : g = g)) =
      RingedToposMorphism.Iso.refl _ := by
    apply RingedToposMorphism.Iso.ext
    apply geometricIso_ext_alpha
    exact etaleRingedToposTwoCellIso_eqToIso_alpha hX hY (rfl : g = g)
  rw [this]
  exact Sheaf.modulePullback_coherence.{u + 1}.1 E[g, hX, hY]

/-- Transport `etaleModule_id_cancel` along an equality `g = id` when 2-cells are unique. -/
private theorem etaleModule_id_cancel_of_eq {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (L : Mod[X]) (g : StackInGroupoids.Hom X X)
    (hg : g = Pseudofunctor.StrongTrans.id X.toSchPseudofunctor)
    (c : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := X.toSchPseudofunctor) (G := X.toSchPseudofunctor)) g (g.vcomp g))
    (huniq : ∀ {u v : StackInGroupoids.Hom X X}
      (α β : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := X.toSchPseudofunctor) (G := X.toSchPseudofunctor)) u v), α = β) :
    (etaleModuleTwoIso c hX hX).hom.app L ≫
      (etaleModuleCompIso g g hX hX hX).hom.app L ≫
      (P(E[g, hX, hX])).map
        (((etaleModuleTwoIso (@eqToIso _ (Pseudofunctor.StrongTrans.homCategory
          (F := X.toSchPseudofunctor) (G := X.toSchPseudofunctor))
          _ _ hg) hX hX ≪≫
          etaleModuleIdIso X hX).hom).app L) = 𝟙 _ := by
  subst hg
  have hIdEq := etaleModuleTwoIso_eqToIso_refl hX hX
    (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor)
  have hc_eq : c = (Bicategory.leftUnitor (a := X.toSchPseudofunctor)
      (b := X.toSchPseudofunctor) (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor)).symm :=
    huniq _ _
  rw [hIdEq, hc_eq, Iso.refl_trans]
  exact etaleModule_id_cancel hX L

/-- Identity law for the small-étale nodal dualizing line base-change isomorphism, obtained
by cancellation from the composition law at `(𝟙 C, 𝟙 C)`. -/
theorem schemeNodalEtaleLineBaseChangeIso_id
    {S C : Scheme.{u}} (f : C ⟶ S) (hf : PrestableFamily f) :
    letI := hf
    (schemeNodalEtaleLineBaseChangeIso hf (IsPullback.id_horiz f)).hom =
      (etaleModuleTwoIso (@eqToIso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack C).toSchPseudofunctor) (G := (schemeStack C).toSchPseudofunctor))
        _ _ (schemeStackMap_id_eq C)) DM[C] DM[C]).hom.app
          (schemeNodalEtaleLine f) ≫
        (etaleModuleIdIso (schemeStack C) DM[C]).hom.app (schemeNodalEtaleLine f) := by
  letI := hf
  let L := schemeNodalEtaleLine f
  let idE := E[schemeStackMap (𝟙 C), DM[C], DM[C]]
  let idC := Pseudofunctor.StrongTrans.id (schemeStack C).toSchPseudofunctor
  let idCell : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (schemeStack C).toSchPseudofunctor) (G := (schemeStack C).toSchPseudofunctor))
      (schemeStackMap (𝟙 C)) idC :=
    @eqToIso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (schemeStack C).toSchPseudofunctor) (G := (schemeStack C).toSchPseudofunctor))
      _ _ (schemeStackMap_id_eq C)
  let c0 : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (schemeStack C).toSchPseudofunctor) (G := (schemeStack C).toSchPseudofunctor))
      (schemeStackMap (𝟙 C)) ((schemeStackMap (𝟙 C)).vcomp (schemeStackMap (𝟙 C))) :=
    @eqToIso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (schemeStack C).toSchPseudofunctor) (G := (schemeStack C).toSchPseudofunctor))
      _ _ (by rw [← HodgeAtoms.Stack.schemeStackMap_comp_eq, Category.id_comp])
  let ψNat : Sheaf.modulePullback.{u + 1} _ _ idE ≅ 𝟭 Mod[schemeStack C] :=
    etaleModuleTwoIso idCell DM[C] DM[C] ≪≫ etaleModuleIdIso (schemeStack C) DM[C]
  let φ : (P(idE)).obj L ⟶ L :=
    (schemeNodalEtaleLineBaseChangeIso hf (IsPullback.id_horiz f)).hom
  haveI : IsIso φ := inferInstanceAs (IsIso (schemeNodalEtaleLineBaseChangeIso hf _).hom)
  have hφ_comp :
      (etaleModuleTwoIso c0 DM[C] DM[C]).hom.app L ≫
        (etaleModuleCompIso (schemeStackMap (𝟙 C)) (schemeStackMap (𝟙 C))
          DM[C] DM[C] DM[C]).hom.app L ≫
        (P(idE)).map φ ≫ φ = φ := by
    have hcomp_raw := schemeNodalEtaleLineBaseChangeIso_comp hf
      (IsPullback.id_horiz f) (IsPullback.id_horiz f)
    have hgen : ∀ (k : C ⟶ C) (g : S ⟶ S) (hk : k = 𝟙 C) (hg : g = 𝟙 S)
        (sqp : IsPullback k f f g)
        (heq : schemeStackMap k = (schemeStackMap (𝟙 C)).vcomp (schemeStackMap (𝟙 C))),
        (etaleModuleTwoIso (@eqToIso _ (Pseudofunctor.StrongTrans.homCategory
            (F := (schemeStack C).toSchPseudofunctor) (G := (schemeStack C).toSchPseudofunctor))
            _ _ heq) DM[C] DM[C]).hom.app L ≫
          (etaleModuleCompIso (schemeStackMap (𝟙 C)) (schemeStackMap (𝟙 C))
            DM[C] DM[C] DM[C]).hom.app L ≫
          (P(idE)).map φ ≫ φ =
        (schemeNodalEtaleLineBaseChangeIso hf sqp).hom →
        (etaleModuleTwoIso c0 DM[C] DM[C]).hom.app L ≫
          (etaleModuleCompIso (schemeStackMap (𝟙 C)) (schemeStackMap (𝟙 C))
            DM[C] DM[C] DM[C]).hom.app L ≫
          (P(idE)).map φ ≫ φ = φ := by
      rintro _ _ rfl rfl sqp heq h
      have hsq : sqp = IsPullback.id_horiz f := Subsingleton.elim _ _
      subst hsq
      have hc : @eqToIso _ (Pseudofunctor.StrongTrans.homCategory
          (F := (schemeStack C).toSchPseudofunctor) (G := (schemeStack C).toSchPseudofunctor))
          _ _ heq = c0 := schemeStack_cell_eq _ _
      rw [hc] at h
      exact h
    exact hgen (𝟙 C ≫ 𝟙 C) (𝟙 S ≫ 𝟙 S) (Category.id_comp _) (Category.id_comp _)
      ((IsPullback.id_horiz f).paste_horiz (IsPullback.id_horiz f))
      (HodgeAtoms.Stack.schemeStackMap_comp_eq (𝟙 C) (𝟙 C)) hcomp_raw
  have hφ :
      (etaleModuleTwoIso c0 DM[C] DM[C]).hom.app L ≫
        (etaleModuleCompIso (schemeStackMap (𝟙 C)) (schemeStackMap (𝟙 C))
          DM[C] DM[C] DM[C]).hom.app L ≫
        (P(idE)).map φ = 𝟙 _ :=
    (cancel_mono φ).mp (by simpa only [Category.assoc, Category.id_comp] using hφ_comp)
  have hψ :
      (etaleModuleTwoIso c0 DM[C] DM[C]).hom.app L ≫
        (etaleModuleCompIso (schemeStackMap (𝟙 C)) (schemeStackMap (𝟙 C))
          DM[C] DM[C] DM[C]).hom.app L ≫
        (P(idE)).map (ψNat.hom.app L) = 𝟙 _ :=
    etaleModule_id_cancel_of_eq (X := schemeStack C) DM[C] L (schemeStackMap (𝟙 C))
      (schemeStackMap_id_eq C) c0 (fun α β => schemeStack_cell_eq α β)
  have hmap_eq : (P(idE)).map φ = (P(idE)).map (ψNat.hom.app L) := by
    have h1 := hφ.trans hψ.symm
    exact (cancel_epi ((etaleModuleCompIso (schemeStackMap (𝟙 C)) (schemeStackMap (𝟙 C))
      DM[C] DM[C] DM[C]).hom.app L)).mp
      ((cancel_epi ((etaleModuleTwoIso c0 DM[C] DM[C]).hom.app L)).mp h1)
  have hnat_φ := ψNat.hom.naturality φ
  have hnat_ψ := ψNat.hom.naturality (ψNat.hom.app L)
  dsimp only [Functor.id_obj, Functor.id_map] at hnat_φ hnat_ψ
  have h2 : ψNat.hom.app ((P(idE)).obj L) ≫ φ = ψNat.hom.app ((P(idE)).obj L) ≫ ψNat.hom.app L := by
    rw [← hnat_φ, hmap_eq, hnat_ψ]
  exact (cancel_epi (ψNat.hom.app ((P(idE)).obj L))).mp h2

/-- Abstract cochain-level square for a natural transformation `τ : FC ⋙ PkZ ⟶ Pk ⋙ FC'`
on single complexes in degree `-1`. -/
private theorem singleMap_cochain_nat_square
    {A A' B B' : Type*} [Category A] [Category A'] [Category B] [Category B']
    [Preadditive A] [Preadditive A'] [Preadditive B] [Preadditive B']
    [HasZeroObject A] [HasZeroObject A'] [HasZeroObject B] [HasZeroObject B']
    (FC : A ⥤ B) (FC' : A' ⥤ B') (Pk : A ⥤ A') (PkZ : B ⥤ B')
    [FC.Additive] [FC'.Additive] [Pk.Additive] [PkZ.Additive]
    (τ : FC ⋙ PkZ ⟶ Pk ⋙ FC') (M : A) (N : A') (b : Pk.obj M ⟶ N) :
    let K : CochainComplex A ℤ := (CochainComplex.singleFunctor A (-1)).obj M
    (NatTrans.mapHomologicalComplex τ (ComplexShape.up ℤ)).app K ≫
      (FC'.mapHomologicalComplex (ComplexShape.up ℤ)).map
        (((HomologicalComplex.singleMapHomologicalComplex Pk
            (ComplexShape.up ℤ) (-1)).hom.app M) ≫
          (CochainComplex.singleFunctor A' (-1)).map b) ≫
      (HomologicalComplex.singleMapHomologicalComplex FC' (ComplexShape.up ℤ) (-1)).hom.app N =
    (PkZ.mapHomologicalComplex (ComplexShape.up ℤ)).map
        ((HomologicalComplex.singleMapHomologicalComplex FC (ComplexShape.up ℤ) (-1)).hom.app M) ≫
      ((HomologicalComplex.singleMapHomologicalComplex PkZ (ComplexShape.up ℤ) (-1)).hom.app
        (FC.obj M)) ≫
      (CochainComplex.singleFunctor B' (-1)).map (τ.app M ≫ FC'.map b) := by
  let K : CochainComplex A ℤ := (CochainComplex.singleFunctor A (-1)).obj M
  have hsing_nat :
      ((HomologicalComplex.singleMapHomologicalComplex PkZ (ComplexShape.up ℤ) (-1)).hom.app
          (FC.obj M)) ≫
        (CochainComplex.singleFunctor B' (-1)).map (τ.app M) =
      (PkZ.mapHomologicalComplex (ComplexShape.up ℤ)).map
          ((HomologicalComplex.singleMapHomologicalComplex FC (ComplexShape.up ℤ) (-1)).inv.app M) ≫
        (NatTrans.mapHomologicalComplex τ (ComplexShape.up ℤ)).app K ≫
        (FC'.mapHomologicalComplex (ComplexShape.up ℤ)).map
          ((HomologicalComplex.singleMapHomologicalComplex Pk
            (ComplexShape.up ℤ) (-1)).hom.app M) ≫
        (HomologicalComplex.singleMapHomologicalComplex FC' (ComplexShape.up ℤ) (-1)).hom.app
          (Pk.obj M) := by
    apply HomologicalComplex.hom_ext
    intro j
    by_cases hj : j = -1
    · subst hj
      have hnat := τ.naturality (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (-1) M).hom
      dsimp only [Functor.comp_map] at hnat
      have hnat' : PkZ.map (FC.map (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (-1) M).inv) ≫
          τ.app (((HomologicalComplex.single A (ComplexShape.up ℤ) (-1)).obj M).X (-1)) ≫
          FC'.map (Pk.map (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (-1) M).hom) =
          τ.app M := by
        rw [← hnat, ← Functor.map_comp_assoc, ← Functor.map_comp, Iso.inv_hom_id,
          CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp]
      simp only [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f,
        NatTrans.mapHomologicalComplex_app_f, HomologicalComplex.singleMapHomologicalComplex_hom_app_self,
        HomologicalComplex.singleMapHomologicalComplex_inv_app_self, CochainComplex.singleFunctor,
        HomologicalComplex.single_map_f_self, Functor.map_comp, Category.assoc, Iso.inv_hom_id_assoc]
      dsimp only [K, CochainComplex.singleFunctor]
      rw [← Functor.map_comp_assoc FC'
          (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (-1) (Pk.obj M)).inv
          (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (-1) (Pk.obj M)).hom,
        Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp,
        ← Category.assoc (τ.app _), ← Category.assoc (PkZ.map (FC.map _)), hnat']
      rfl
    · simp [HomologicalComplex.singleMapHomologicalComplex, K, hj]
  have hsing_nat' :
      (NatTrans.mapHomologicalComplex τ (ComplexShape.up ℤ)).app K ≫
        (FC'.mapHomologicalComplex (ComplexShape.up ℤ)).map
          ((HomologicalComplex.singleMapHomologicalComplex Pk
            (ComplexShape.up ℤ) (-1)).hom.app M) ≫
        (HomologicalComplex.singleMapHomologicalComplex FC' (ComplexShape.up ℤ) (-1)).hom.app
          (Pk.obj M) =
      (PkZ.mapHomologicalComplex (ComplexShape.up ℤ)).map
          ((HomologicalComplex.singleMapHomologicalComplex FC (ComplexShape.up ℤ) (-1)).hom.app M) ≫
        ((HomologicalComplex.singleMapHomologicalComplex PkZ (ComplexShape.up ℤ) (-1)).hom.app
          (FC.obj M)) ≫
        (CochainComplex.singleFunctor B' (-1)).map (τ.app M) := by
    have h := congrArg ((PkZ.mapHomologicalComplex (ComplexShape.up ℤ)).map
        ((HomologicalComplex.singleMapHomologicalComplex FC (ComplexShape.up ℤ) (-1)).hom.app M) ≫ ·)
      hsing_nat.symm
    simpa only [← Functor.map_comp_assoc, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id,
      Category.id_comp, Category.assoc] using h
  have hsing_fc' :=
    (HomologicalComplex.singleMapHomologicalComplex FC' (ComplexShape.up ℤ) (-1)).hom.naturality b
  dsimp only [Functor.comp_map] at hsing_fc' ⊢
  rw [Functor.map_comp, Category.assoc, hsing_fc']
  have h1 := congrArg (· ≫ (CochainComplex.singleFunctor B' (-1)).map (FC'.map b)) hsing_nat'
  simp only [Functor.map_comp, Category.assoc] at h1 ⊢
  exact h1

/-- Abstract diagram chase for the native Zariski half of `schemeNodalEtaleLineBaseChangeIso_shifted`.
Keeping all categories and functors abstract prevents Lean from unfolding `modulePullback` or
`nativeZariskiModuleLift` while matching `mapHomologicalComplex` composites. -/
private theorem zariski_shifted_abstract
    {A A' B B' : Type*} [Category A] [Category A'] [Category B] [Category B']
    [Abelian A] [Abelian A'] [Abelian B] [Abelian B']
    [HasDerivedCategory A] [HasDerivedCategory A'] [HasDerivedCategory B] [HasDerivedCategory B']
    (FC : A ⥤ B) (FC' : A' ⥤ B') (Pk : A ⥤ A') (PkZ : B ⥤ B')
    [FC.Additive] [FC'.Additive] [Pk.Additive] [PkZ.Additive]
    [PreservesFiniteLimits FC] [PreservesFiniteColimits FC]
    [PreservesFiniteLimits FC'] [PreservesFiniteColimits FC']
    (LPk : DerivedCategory A ⥤ DerivedCategory A')
    (LPkZ : DerivedCategory B ⥤ DerivedCategory B')
    (counit : DerivedCategory.Q ⋙ LPk ⟶
      Pk.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    (coch : DerivedCategory.Q ⋙ LPkZ ⟶
      PkZ.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    (cmp : FC.mapDerivedCategory ⋙ LPkZ ⟶ LPk ⋙ FC'.mapDerivedCategory)
    (τ : FC ⋙ PkZ ⟶ Pk ⋙ FC')
    (M : A) (N : A') (b : Pk.obj M ⟶ N)
    (hQ : cmp.app (DerivedCategory.Q.obj ((CochainComplex.singleFunctor A (-1)).obj M)) ≫
        FC'.mapDerivedCategory.map
          (counit.app ((CochainComplex.singleFunctor A (-1)).obj M)) =
      LPkZ.map (FC.mapDerivedCategoryFactors.hom.app
          ((CochainComplex.singleFunctor A (-1)).obj M)) ≫
        coch.app ((FC.mapHomologicalComplex (ComplexShape.up ℤ)).obj
          ((CochainComplex.singleFunctor A (-1)).obj M)) ≫
        DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex τ (ComplexShape.up ℤ)).app
          ((CochainComplex.singleFunctor A (-1)).obj M)) ≫
        FC'.mapDerivedCategoryFactors.inv.app
          ((Pk.mapHomologicalComplex (ComplexShape.up ℤ)).obj
            ((CochainComplex.singleFunctor A (-1)).obj M))) :
    LPkZ.map (FC.mapDerivedCategory.map
        ((DerivedCategory.singleFunctorIsoCompQ A (-1)).hom.app M)) ≫
      cmp.app (DerivedCategory.Q.obj ((CochainComplex.singleFunctor A (-1)).obj M)) ≫
      FC'.mapDerivedCategory.map
        (counit.app ((CochainComplex.singleFunctor A (-1)).obj M) ≫
          DerivedCategory.Q.map
            ((HomologicalComplex.singleMapHomologicalComplex Pk (ComplexShape.up ℤ) (-1)).hom.app M ≫
              (CochainComplex.singleFunctor A' (-1)).map b)) ≫
      FC'.mapDerivedCategory.map ((DerivedCategory.singleFunctorIsoCompQ A' (-1)).inv.app N) ≫
      (FC'.mapDerivedCategorySingleFunctor (-1)).hom.app N =
    LPkZ.map ((FC.mapDerivedCategorySingleFunctor (-1)).hom.app M) ≫
      (LPkZ.map ((DerivedCategory.singleFunctorIsoCompQ B (-1)).hom.app (FC.obj M)) ≫
        coch.app ((CochainComplex.singleFunctor B (-1)).obj (FC.obj M)) ≫
        DerivedCategory.Q.map
          ((HomologicalComplex.singleMapHomologicalComplex PkZ (ComplexShape.up ℤ) (-1)).hom.app
            (FC.obj M)) ≫
        (DerivedCategory.singleFunctorIsoCompQ B' (-1)).inv.app (PkZ.obj (FC.obj M))) ≫
      (DerivedCategory.singleFunctor B' (-1)).map (τ.app M ≫ FC'.map b) := by
  let K : CochainComplex A ℤ := (CochainComplex.singleFunctor A (-1)).obj M
  let φ_sing := ((HomologicalComplex.singleMapHomologicalComplex Pk
      (ComplexShape.up ℤ) (-1)).hom.app M) ≫
    (CochainComplex.singleFunctor A' (-1)).map b
  have hnat_fac := FC'.mapDerivedCategoryFactors.inv.naturality φ_sing
  have hcoch_nat := coch.naturality
    ((HomologicalComplex.singleMapHomologicalComplex FC (ComplexShape.up ℤ) (-1)).hom.app M)
  dsimp only [Functor.comp_map] at hcoch_nat
  have hinner := singleMap_cochain_nat_square FC FC' Pk PkZ τ M N b
  have hsing_Q :=
    ((DerivedCategory.singleFunctorIsoCompQ B' (-1)).inv.naturality (τ.app M ≫ FC'.map b)).symm
  dsimp only [Functor.comp_obj, Functor.comp_map] at hsing_Q
  have hfac : FC'.mapDerivedCategoryFactors.inv.app ((Pk.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ≫
      FC'.mapDerivedCategory.map (DerivedCategory.Q.map φ_sing) ≫
      FC'.mapDerivedCategoryFactors.hom.app ((CochainComplex.singleFunctor A' (-1)).obj N) =
    DerivedCategory.Q.map ((FC'.mapHomologicalComplex (ComplexShape.up ℤ)).map φ_sing) := by
    have h := congrArg (· ≫ FC'.mapDerivedCategoryFactors.hom.app
      ((CochainComplex.singleFunctor A' (-1)).obj N)) hnat_fac.symm
    dsimp only [Functor.comp_obj, Functor.comp_map] at h
    simp only [Category.assoc] at h
    rw [Iso.inv_hom_id_app] at h
    exact h.trans (Category.comp_id _)
  rw [Functor.mapDerivedCategorySingleFunctor_hom_app,
    Functor.mapDerivedCategorySingleFunctor_hom_app,
    Functor.map_comp FC'.mapDerivedCategory (counit.app K) (DerivedCategory.Q.map φ_sing),
    Functor.map_comp LPkZ, Functor.map_comp LPkZ, Functor.map_comp LPkZ]
  simp only [Category.assoc]
  rw [← Functor.map_comp_assoc FC'.mapDerivedCategory
      ((DerivedCategory.singleFunctorIsoCompQ A' (-1)).inv.app N)
      ((DerivedCategory.singleFunctorIsoCompQ A' (-1)).hom.app N),
    Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, Category.id_comp]
  rw [← Functor.map_comp_assoc LPkZ
      ((DerivedCategory.singleFunctorIsoCompQ B (-1)).inv.app (FC.obj M))
      ((DerivedCategory.singleFunctorIsoCompQ B (-1)).hom.app (FC.obj M)),
    Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, Category.id_comp]
  rw [reassoc_of% hQ, reassoc_of% hfac,
    ← Functor.map_comp_assoc DerivedCategory.Q ((FC'.mapHomologicalComplex (ComplexShape.up ℤ)).map φ_sing),
    ← Functor.map_comp_assoc DerivedCategory.Q ((NatTrans.mapHomologicalComplex τ (ComplexShape.up ℤ)).app K)]
  have hinner' :
      (NatTrans.mapHomologicalComplex τ (ComplexShape.up ℤ)).app K ≫
        (FC'.mapHomologicalComplex (ComplexShape.up ℤ)).map φ_sing ≫
        (HomologicalComplex.singleMapHomologicalComplex FC' (ComplexShape.up ℤ) (-1)).hom.app N =
      (PkZ.mapHomologicalComplex (ComplexShape.up ℤ)).map
          ((HomologicalComplex.singleMapHomologicalComplex FC (ComplexShape.up ℤ) (-1)).hom.app M) ≫
        (HomologicalComplex.singleMapHomologicalComplex PkZ (ComplexShape.up ℤ) (-1)).hom.app (FC.obj M) ≫
        (CochainComplex.singleFunctor B' (-1)).map (τ.app M ≫ FC'.map b) := hinner
  rw [hinner', Functor.map_comp, Functor.map_comp]
  simp only [Category.assoc]
  rw [reassoc_of% hcoch_nat.symm, hsing_Q]

/-- Native Zariski half of `schemeNodalEtaleLineBaseChangeIso_shifted`. -/
private theorem schemeNodalEtaleLineBaseChangeIso_shifted_zariski
    {S C S' C' : Scheme.{u}} {f : C ⟶ S} {f' : C' ⟶ S'} {g : S' ⟶ S} {k : C' ⟶ C}
    (hf : PrestableFamily f) (sq : IsPullback k f' f g) :
    letI := hf
    letI := PrestableFamily.of_isPullback sq
    letI := zariskiHasDerivedCategory C
    letI := zariskiHasDerivedCategory C'
    (nativeZariskiDerivedPullbackComparison k).app As[C, f] ≫
        (nativeZariskiDerivedLift C').map (schemeShiftedLinePullback f f' g k sq hf) ≫
        ((nativeZariskiModuleLift C').mapDerivedCategorySingleFunctor (-1)).hom.app ωs[f'] =
      (L(zariskiLiftedRingedToposMorphism.{u, u + 1} k)).map
          (((nativeZariskiModuleLift C).mapDerivedCategorySingleFunctor (-1)).hom.app ωs[f]) ≫
        ringedToposSinglePullbackComparison (zariskiLiftedRingedToposMorphism.{u, u + 1} k) (-1)
          ((nativeZariskiModuleLift C).obj ωs[f]) ≫
        (DerivedCategory.singleFunctor _ (-1)).map
          ((HodgeAtoms.Stack.nativeZariskiLift_pullback k).app ωs[f] ≫
            (nativeZariskiModuleLift C').map
              (schemeNodalDualizingLineBaseChangeIso hf sq).hom) := by
  letI := hf
  letI := PrestableFamily.of_isPullback sq
  letI := zariskiHasDerivedCategory C
  letI := zariskiHasDerivedCategory C'
  let kZ := zariskiLiftedRingedToposMorphism.{u, u + 1} k
  letI : (P(kZ)).Additive := (modulePullback_preserves_kflat_and_quasi_iso _ _ kZ).choose
  let K : CochainComplex C.Modules ℤ := (CochainComplex.singleFunctor C.Modules (-1)).obj ωs[f]
  have habs := zariski_shifted_abstract
    (nativeZariskiModuleLift C) (nativeZariskiModuleLift C')
    (Scheme.Modules.pullback k) (Sheaf.modulePullback.{u + 1} _ _ kZ)
    _ (L(kZ)) _
    (Sheaf.ringedToposPullbackCochainComparison _ _ kZ)
    (nativeZariskiDerivedPullbackComparison k)
    (HodgeAtoms.Stack.nativeZariskiLift_pullback k)
    ωs[f] ωs[f'] (schemeNodalDualizingLineBaseChangeIso hf sq).hom
    (nativeZariskiDerivedPullbackComparison_app_Q k K)
  have h1 : (L(kZ)).map ((nativeZariskiModuleLift C).mapDerivedCategory.map
        ((DerivedCategory.singleFunctorIsoCompQ C.Modules (-1)).hom.app ωs[f])) ≫
      (nativeZariskiDerivedPullbackComparison k).app (DerivedCategory.Q.obj K) =
    (nativeZariskiDerivedPullbackComparison k).app As[C, f] := by
    rw [DerivedCategory.singleFunctorIsoCompQ_hom_app, CategoryTheory.Functor.map_id,
      CategoryTheory.Functor.map_id]
    exact Category.id_comp _
  have h2 : (nativeZariskiModuleLift C').mapDerivedCategory.map
        ((DerivedCategory.singleFunctorIsoCompQ C'.Modules (-1)).inv.app ωs[f']) ≫
      ((nativeZariskiModuleLift C').mapDerivedCategorySingleFunctor (-1)).hom.app ωs[f'] =
    ((nativeZariskiModuleLift C').mapDerivedCategorySingleFunctor (-1)).hom.app ωs[f'] := by
    rw [DerivedCategory.singleFunctorIsoCompQ_inv_app]
    exact (congrArg (· ≫ _) (CategoryTheory.Functor.map_id
      (nativeZariskiModuleLift C').mapDerivedCategory _)).trans (Category.id_comp _)
  rw [h2, ← Category.assoc ((L(kZ)).map _), h1] at habs
  rw [schemeShiftedLinePullback_def]
  exact habs

/-- Étale half of `schemeNodalEtaleLineBaseChangeIso_shifted`. -/
private theorem schemeNodalEtaleLineBaseChangeIso_shifted_etale
    {S C S' C' : Scheme.{u}} {f : C ⟶ S} {f' : C' ⟶ S'} {g : S' ⟶ S} {k : C' ⟶ C}
    (hf : PrestableFamily f) (sq : IsPullback k f' f g) :
    letI := hf
    letI := PrestableFamily.of_isPullback sq
    let kZ := zariskiLiftedRingedToposMorphism.{u, u + 1} k
    let kE := E[schemeStackMap k, DM[C], DM[C']]
    let εC := etaleZariskiRingedToposMorphism C
    let εC' := etaleZariskiRingedToposMorphism C'
    let FC := nativeZariskiModuleLift C
    let FC' := nativeZariskiModuleLift C'
    letI := zariskiHasDerivedCategory C
    letI := zariskiHasDerivedCategory C'
    let b := schemeNodalDualizingLineBaseChangeIso hf sq
    let φ_ord := (HodgeAtoms.Stack.nativeZariskiLift_pullback k).app ωs[f] ≫ FC'.map b.hom
    (schemeEtaleZariskiDerivedPullbackComparison k).inv.app
        ((DerivedCategory.singleFunctor _ (-1)).obj (FC.obj ωs[f])) ≫
      (L(εC')).map (ringedToposSinglePullbackComparison kZ (-1) (FC.obj ωs[f])) ≫
      ringedToposSinglePullbackComparison εC' (-1) ((P(kZ)).obj (FC.obj ωs[f])) ≫
      (DerivedCategory.singleFunctor _ (-1)).map ((P(εC')).map φ_ord) =
    (L(kE)).map (ringedToposSinglePullbackComparison εC (-1) (FC.obj ωs[f])) ≫
      ringedToposSinglePullbackComparison kE (-1) ((P(εC)).obj (FC.obj ωs[f])) ≫
      (DerivedCategory.singleFunctor _ (-1)).map
        ((schemeNodalEtaleLineBaseChangeIso hf sq).hom) := by
  letI := hf
  letI := PrestableFamily.of_isPullback sq
  let kZ := zariskiLiftedRingedToposMorphism.{u, u + 1} k
  let kE := E[schemeStackMap k, DM[C], DM[C']]
  let εC := etaleZariskiRingedToposMorphism C
  let εC' := etaleZariskiRingedToposMorphism C'
  let FC := nativeZariskiModuleLift C
  let FC' := nativeZariskiModuleLift C'
  letI := zariskiHasDerivedCategory C
  letI := zariskiHasDerivedCategory C'
  letI : (P(kZ)).Additive := (modulePullback_preserves_kflat_and_quasi_iso _ _ kZ).choose
  letI : (P(kE)).Additive := (modulePullback_preserves_kflat_and_quasi_iso _ _ kE).choose
  letI : (P(εC)).Additive := (modulePullback_preserves_kflat_and_quasi_iso _ _ εC).choose
  letI : (P(εC')).Additive := (modulePullback_preserves_kflat_and_quasi_iso _ _ εC').choose
  letI : (P(RingedToposMorphism.comp kZ εC')).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso _ _ (RingedToposMorphism.comp kZ εC')).choose
  letI : (P(RingedToposMorphism.comp εC kE)).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso _ _ (RingedToposMorphism.comp εC kE)).choose
  letI : Functor.HasLeftDerivedFunctor
      ((P(kZ)).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
    (modulePullback_preserves_kflat_and_quasi_iso _ _ kZ).choose_spec.2
  letI : Functor.HasLeftDerivedFunctor
      ((P(kE)).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
    (modulePullback_preserves_kflat_and_quasi_iso _ _ kE).choose_spec.2
  letI : Functor.HasLeftDerivedFunctor
      ((P(εC)).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
    (modulePullback_preserves_kflat_and_quasi_iso _ _ εC).choose_spec.2
  letI : Functor.HasLeftDerivedFunctor
      ((P(εC')).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
    (modulePullback_preserves_kflat_and_quasi_iso _ _ εC').choose_spec.2
  letI : Functor.HasLeftDerivedFunctor
      ((P(RingedToposMorphism.comp kZ εC')).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
    (modulePullback_preserves_kflat_and_quasi_iso _ _ (RingedToposMorphism.comp kZ εC')).choose_spec.2
  letI : Functor.HasLeftDerivedFunctor
      ((P(RingedToposMorphism.comp εC kE)).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
    (modulePullback_preserves_kflat_and_quasi_iso _ _ (RingedToposMorphism.comp εC kE)).choose_spec.2
  let b := schemeNodalDualizingLineBaseChangeIso hf sq
  let sqR : RingedToposMorphism.Iso (RingedToposMorphism.comp kZ εC')
      (RingedToposMorphism.comp εC kE) := (schemeEtaleZariskiRingedSquare k).choose
  let φ_ord := (HodgeAtoms.Stack.nativeZariskiLift_pullback k).app ωs[f] ≫ FC'.map b.hom
  have hcomp1 := HodgeAtoms.Stack.ringedToposSinglePullbackComparison_comp kZ εC' (-1)
    (FC.obj ωs[f]) ((P(εC')).map φ_ord)
  have hcomp2 := HodgeAtoms.Stack.ringedToposSinglePullbackComparison_comp εC kE (-1)
    (FC.obj ωs[f]) (schemeNodalEtaleLineBaseChangeIso hf sq).hom
  have htwo := HodgeAtoms.Stack.ringedToposSinglePullbackComparison_two sqR (-1)
    (FC.obj ωs[f]) ((Sheaf.modulePullbackCompIso εC kE).hom.app (FC.obj ωs[f]) ≫
      (schemeNodalEtaleLineBaseChangeIso hf sq).hom)
  have hord :
      (Sheaf.modulePullbackTwoIso sqR).hom.app (FC.obj ωs[f]) ≫
        (Sheaf.modulePullbackCompIso εC kE).hom.app (FC.obj ωs[f]) ≫
        (schemeNodalEtaleLineBaseChangeIso hf sq).hom =
      (Sheaf.modulePullbackCompIso kZ εC').hom.app (FC.obj ωs[f]) ≫ (P(εC')).map φ_ord := by
    have h1 : (schemeNodalEtaleLineBaseChangeIso hf sq).hom =
        (Sheaf.modulePullbackCompIso.{u + 1} εC kE).inv.app (FC.obj ωs[f]) ≫
          (Sheaf.modulePullbackTwoIso.{u + 1} sqR).inv.app (FC.obj ωs[f]) ≫
          (Sheaf.modulePullbackCompIso.{u + 1} kZ εC').hom.app (FC.obj ωs[f]) ≫
          (P(εC')).map φ_ord := by
      dsimp only [schemeNodalEtaleLineBaseChangeIso]
      rw [Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Functor.mapIso_hom,
        schemeNativeEtalePullbackIso_hom_app]
      simp only [Category.assoc, Functor.map_comp, φ_ord, b, εC, kE, sqR, kZ, εC', FC, FC']
    rw [h1, Iso.hom_inv_id_app_assoc, Iso.hom_inv_id_app_assoc]
  have hinv_def :
      (schemeEtaleZariskiDerivedPullbackComparison k).inv.app
          ((DerivedCategory.singleFunctor _ (-1)).obj (FC.obj ωs[f])) =
        (Sheaf.totalPullbackCompositionComparison εC kE).inv.app
            ((DerivedCategory.singleFunctor _ (-1)).obj (FC.obj ωs[f])) ≫
          (Sheaf.totalPullbackTwoMorphismComparison.{u + 1} sqR).inv.app
            ((DerivedCategory.singleFunctor _ (-1)).obj (FC.obj ωs[f])) ≫
          (Sheaf.totalPullbackCompositionComparison kZ εC').hom.app
            ((DerivedCategory.singleFunctor _ (-1)).obj (FC.obj ωs[f])) := by
    change (((Sheaf.totalPullbackCompositionComparison kZ εC').symm ≪≫
        Sheaf.totalPullbackTwoMorphismComparison.{u + 1} sqR ≪≫
        Sheaf.totalPullbackCompositionComparison εC kE).inv).app
          ((DerivedCategory.singleFunctor _ (-1)).obj (FC.obj ωs[f])) = _
    simp only [Iso.trans_inv, Iso.symm_inv, NatTrans.comp_app, Category.assoc]
  have htwo' :
      (Sheaf.totalPullbackTwoMorphismComparison.{u + 1} sqR).inv.app
          ((DerivedCategory.singleFunctor _ (-1)).obj (FC.obj ωs[f])) ≫
        ringedToposSinglePullbackComparison (RingedToposMorphism.comp kZ εC') (-1) (FC.obj ωs[f]) ≫
        (DerivedCategory.singleFunctor _ (-1)).map
          ((Sheaf.modulePullbackTwoIso sqR).hom.app (FC.obj ωs[f]) ≫
            (Sheaf.modulePullbackCompIso εC kE).hom.app (FC.obj ωs[f]) ≫
            (schemeNodalEtaleLineBaseChangeIso hf sq).hom) =
      ringedToposSinglePullbackComparison (RingedToposMorphism.comp εC kE) (-1) (FC.obj ωs[f]) ≫
        (DerivedCategory.singleFunctor _ (-1)).map
          ((Sheaf.modulePullbackCompIso εC kE).hom.app (FC.obj ωs[f]) ≫
            (schemeNodalEtaleLineBaseChangeIso hf sq).hom) := by
    have h := congrArg (((Sheaf.totalPullbackTwoMorphismComparison.{u + 1} sqR).inv.app
      ((DerivedCategory.singleFunctor _ (-1)).obj (FC.obj ωs[f]))) ≫ ·) htwo.symm
    simpa only [Category.assoc, Iso.inv_hom_id_app_assoc] using h
  dsimp only []
  rw [hinv_def]
  simp only [Category.assoc]
  rw [← hcomp1, ← hord, htwo', hcomp2, Iso.inv_hom_id_app_assoc]

/-- Compatibility of `schemeNodalEtaleLineBaseChangeIso` with the shifted derived pullback
comparison `nativeEtaleDerivedPullbackComparison`, `schemeShiftedLinePullback`,
`nativeEtaleSingleComparison`, and `shiftedLinePullback`. -/
theorem schemeNodalEtaleLineBaseChangeIso_shifted
    {S C S' C' : Scheme.{u}} {f : C ⟶ S} {f' : C' ⟶ S'} {g : S' ⟶ S} {k : C' ⟶ C}
    (hf : PrestableFamily f) (sq : IsPullback k f' f g) :
    letI := hf
    letI := PrestableFamily.of_isPullback sq
    let kE := E[schemeStackMap k, DM[C], DM[C']]
    (nativeEtaleDerivedPullbackComparison k).app As[C, f] ≫
        (J[C']).map (schemeShiftedLinePullback f f' g k sq hf) ≫
        nativeEtaleSingleComparison C' (-1) ωs[f'] =
      (L(kE)).map (nativeEtaleSingleComparison C (-1) ωs[f]) ≫
        shiftedLinePullback kE (schemeNodalEtaleLine f) (schemeNodalEtaleLine f')
          (schemeNodalEtaleLineBaseChangeIso hf sq).hom := by
  letI := hf
  letI := PrestableFamily.of_isPullback sq
  letI := zariskiHasDerivedCategory C
  letI := zariskiHasDerivedCategory C'
  let kZ := zariskiLiftedRingedToposMorphism.{u, u + 1} k
  let kE := E[schemeStackMap k, DM[C], DM[C']]
  let εC := etaleZariskiRingedToposMorphism C
  let εC' := etaleZariskiRingedToposMorphism C'
  let FC := nativeZariskiModuleLift C
  let FC' := nativeZariskiModuleLift C'
  let b := schemeNodalDualizingLineBaseChangeIso hf sq
  let φ_ord := (HodgeAtoms.Stack.nativeZariskiLift_pullback k).app ωs[f] ≫ FC'.map b.hom
  have hZar := schemeNodalEtaleLineBaseChangeIso_shifted_zariski hf sq
  have hEtale := schemeNodalEtaleLineBaseChangeIso_shifted_etale hf sq
  have hnat_comp_e :
      (L(kE)).map ((L(εC)).map ((FC.mapDerivedCategorySingleFunctor (-1)).hom.app ωs[f])) ≫
        (schemeEtaleZariskiDerivedPullbackComparison k).inv.app
          ((DerivedCategory.singleFunctor _ (-1)).obj (FC.obj ωs[f])) =
      (schemeEtaleZariskiDerivedPullbackComparison k).inv.app
          ((nativeZariskiDerivedLift C).obj As[C, f]) ≫
        (L(εC')).map ((L(kZ)).map ((FC.mapDerivedCategorySingleFunctor (-1)).hom.app ωs[f])) :=
    (schemeEtaleZariskiDerivedPullbackComparison k).inv.naturality
      ((FC.mapDerivedCategorySingleFunctor (-1)).hom.app ωs[f])
  have hnat_sing_e := HodgeAtoms.Stack.ringedToposSinglePullbackComparison_naturality εC' (-1) φ_ord
  dsimp only []
  rw [nativeEtaleDerivedPullbackComparison_app, shiftedLinePullback_def kE,
    nativeEtaleSingleComparison_def C (-1) ωs[f],
    nativeEtaleSingleComparison_def C' (-1) ωs[f']]
  dsimp only [Functor.comp_map]
  simp only [Functor.map_comp, Category.assoc]
  have hZar' :
      (L(εC')).map ((nativeZariskiDerivedPullbackComparison k).app As[C, f]) ≫
        (L(εC')).map ((nativeZariskiDerivedLift C').map (schemeShiftedLinePullback f f' g k sq hf)) ≫
        (L(εC')).map ((FC'.mapDerivedCategorySingleFunctor (-1)).hom.app ωs[f']) =
      (L(εC')).map ((L(kZ)).map ((FC.mapDerivedCategorySingleFunctor (-1)).hom.app ωs[f])) ≫
        (L(εC')).map (ringedToposSinglePullbackComparison kZ (-1) (FC.obj ωs[f])) ≫
        (L(εC')).map ((DerivedCategory.singleFunctor _ (-1)).map φ_ord) := by
    have h := congrArg (L(εC')).map hZar
    rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, Functor.map_comp] at h
    exact h
  calc
    (schemeEtaleZariskiDerivedPullbackComparison k).inv.app ((nativeZariskiDerivedLift C).obj As[C, f]) ≫
        (L(εC')).map ((nativeZariskiDerivedPullbackComparison k).app As[C, f]) ≫
        (L(εC')).map ((nativeZariskiDerivedLift C').map (schemeShiftedLinePullback f f' g k sq hf)) ≫
        (L(εC')).map ((FC'.mapDerivedCategorySingleFunctor (-1)).hom.app ωs[f']) ≫
        ringedToposSinglePullbackComparison εC' (-1) (FC'.obj ωs[f'])
        = (schemeEtaleZariskiDerivedPullbackComparison k).inv.app
              ((nativeZariskiDerivedLift C).obj As[C, f]) ≫
            (L(εC')).map ((L(kZ)).map ((FC.mapDerivedCategorySingleFunctor (-1)).hom.app ωs[f])) ≫
            (L(εC')).map (ringedToposSinglePullbackComparison kZ (-1) (FC.obj ωs[f])) ≫
            (L(εC')).map ((DerivedCategory.singleFunctor _ (-1)).map φ_ord) ≫
            ringedToposSinglePullbackComparison εC' (-1) (FC'.obj ωs[f']) := by
          have h := congrArg
            (fun x => (schemeEtaleZariskiDerivedPullbackComparison k).inv.app
              ((nativeZariskiDerivedLift C).obj As[C, f]) ≫ x ≫
              ringedToposSinglePullbackComparison εC' (-1) (FC'.obj ωs[f'])) hZar'
          simpa only [Category.assoc] using h
    _ = (L(kE)).map ((L(εC)).map ((FC.mapDerivedCategorySingleFunctor (-1)).hom.app ωs[f])) ≫
          (schemeEtaleZariskiDerivedPullbackComparison k).inv.app
            ((DerivedCategory.singleFunctor _ (-1)).obj (FC.obj ωs[f])) ≫
          (L(εC')).map (ringedToposSinglePullbackComparison kZ (-1) (FC.obj ωs[f])) ≫
          ringedToposSinglePullbackComparison εC' (-1) ((P(kZ)).obj (FC.obj ωs[f])) ≫
          (DerivedCategory.singleFunctor _ (-1)).map ((P(εC')).map φ_ord) := by
          rw [hnat_sing_e]
          rw [← Category.assoc ((schemeEtaleZariskiDerivedPullbackComparison k).inv.app _),
            ← hnat_comp_e]
          simp only [Category.assoc]
          rfl
    _ = (L(kE)).map ((L(εC)).map ((FC.mapDerivedCategorySingleFunctor (-1)).hom.app ωs[f])) ≫
          (L(kE)).map (ringedToposSinglePullbackComparison εC (-1) (FC.obj ωs[f])) ≫
          ringedToposSinglePullbackComparison kE (-1) (schemeNodalEtaleLine f) ≫
          (DerivedCategory.singleFunctor _ (-1)).map
            (schemeNodalEtaleLineBaseChangeIso hf sq).hom := by
          exact congrArg
            ((L(kE)).map ((L(εC)).map ((FC.mapDerivedCategorySingleFunctor (-1)).hom.app ωs[f])) ≫ ·)
            hEtale

end HodgeAtoms
