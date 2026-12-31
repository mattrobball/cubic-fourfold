module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_base_change_comparison
public import HodgeAtoms.Nodes.«def».stack_layer.proper_stack_hom
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_derived_module_equivalence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.single_pullback_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.singlePullbackIsIsoOfFiniteLocallyFree
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_fibre_product_is_dm
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleCompIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleTwoIso
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.Hom
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.etale_zariski_ringed_topos_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_module_lift
public import Mathlib.Analysis.Complex.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
import StacksFrontier.Cotangent.SheavesOfRings.NaiveComparisonCanonical
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.fibre
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.vanishing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.base_change_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.degree_zero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.ringed_compat
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.modulePullback_preserves_finiteLocallyFree
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.source_site_pullbacks
public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open HodgeAtoms.SchemeEtaleZariski

namespace HodgeAtoms.Stack

attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local irreducible] Sheaf.moduleDirectImage Sheaf.modulePullback

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

local notation "ℂₛ" => Spec (CommRingCat.of ℂ)
local notation "RingEt[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Oet[" X "]" => ringCatSheaf (RingEt[X])
set_option quotPrecheck false in
local notation "ModEt[" X "]" => SheafOfModules.{1} (Oet[X])
set_option quotPrecheck false in
local notation "DerEt[" X "]" => DerivedCategory.{1} (ModEt[X])
set_option quotPrecheck false in
local notation "single₀[" X "]" => DerivedCategory.singleFunctor (ModEt[X]) 0
set_option quotPrecheck false in
local notation "hT⟨" T "⟩" => schemeStack_isDeligneMumford T
set_option quotPrecheck false in
local notation "XT⟨" π ", " g "⟩" => twoFibreProductStack (π).left g
set_option quotPrecheck false in
local notation "hXT⟨" π ", " g ", " hC ", " hM ", " T "⟩" =>
  dmStackFibreProduct_isDeligneMumford (π).left g hC hM hT⟨T⟩
set_option quotPrecheck false in
local notation "r⟨" C ", " π ", " g "⟩" =>
  (TauCeti.Stack.twoFiberProduct.fst.{1, 0} (π).left g :
    StackInGroupoids.Hom (twoFibreProductStack (π).left g) (C).X)
set_option quotPrecheck false in
local notation "q⟨" π ", " g ", " T "⟩" =>
  (TauCeti.Stack.twoFiberProduct.snd.{1, 0} (π).left g :
    StackInGroupoids.Hom (twoFibreProductStack (π).left g) (schemeStack T))
set_option quotPrecheck false in
local notation "πEt⟨" π ", " hC ", " hM "⟩" =>
  inducedEtaleRingedToposMorphism (π).left hM hC
set_option quotPrecheck false in
local notation "rEt⟨" C ", " π ", " g ", " hC ", " hM ", " T "⟩" =>
  inducedEtaleRingedToposMorphism r⟨C, π, g⟩ hC hXT⟨π, g, hC, hM, T⟩
set_option quotPrecheck false in
local notation "gEt⟨" g ", " hM ", " T "⟩" => inducedEtaleRingedToposMorphism g hM hT⟨T⟩
set_option quotPrecheck false in
local notation "qEt⟨" π ", " g ", " hC ", " hM ", " T "⟩" =>
  inducedEtaleRingedToposMorphism q⟨π, g, T⟩ hT⟨T⟩ hXT⟨π, g, hC, hM, T⟩
set_option quotPrecheck false in
local notation "rStar⟨" C ", " π ", " g ", " hC ", " hM ", " T "⟩" =>
  Sheaf.modulePullback (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (C).X))
    (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor XT⟨π, g⟩)) rEt⟨C, π, g, hC, hM, T⟩
set_option quotPrecheck false in
local notation "dBC⟨" C ", " π ", " g ", " hC ", " hM ", " T "⟩" =>
  dmDerivedBaseChangeComparison (π).left g hC hM hT⟨T⟩ hXT⟨π, g, hC, hM, T⟩

/-- Stack version of `acyclicPushforwardBaseChange`: for a proper, flat, finitely
presented representable family of curves over a Deligne--Mumford stack, a finite locally
free sheaf with vanishing cohomology on every geometric fibre has finite locally free
direct image, its derived direct image is concentrated in degree zero, and derived and
ordinary base change along every morphism from a scheme are isomorphisms, compatibly. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change"]
theorem stackAcyclicPushforwardBaseChange {C M : StackOver ℂₛ}
    (π : StackOver.Hom C M)
    (hC : IsDeligneMumford C.X) (hM : IsDeligneMumford M.X)
    (hProper : IsProperStack π.left)
    (hFlatFP : IsRepresentableWith (HoldsViaSome (@Flat ⊓ @LocallyOfFinitePresentation)) π.left)
    (hFibre : ∀ (k : Type) [Field k] [IsAlgClosed k]
      (s : StackInGroupoids.Hom (schemeStack (Spec (.of k))) M.X),
      ∃ (R : SpaceRep π.left s) (D : Scheme.{0}) (d : D ⟶ Spec (.of k))
        (e : R.space ≅ yoneda.obj D),
        e.hom ≫ yoneda.map d = R.toBase ∧ IsProper d ∧ topologicalKrullDim D ≤ 1 ∧
          IsZero ((Scheme.Modules.cohomologyFunctor D 1).obj (SheafOfModules.unit D.ringCatSheaf))) :
    Nonempty (StackAcyclicPushforwardData π hC hM) := by
  obtain ⟨iDeg0, hnat⟩ := stackDegreeZeroIsoFamily (C := C) (M := M) π hC hM
  have hconc := stackPushforwardFiniteAndConcentrated (C := C) (M := M) π hC hM
    hProper hFlatFP hFibre
  have hbc := stackBaseChangeComparisonIsIso (C := C) (M := M) π hC hM
    hProper hFlatFP hFibre
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro F hF hFV
    exact iDeg0 F (hconc F hF hFV).2
  · intro F G hF hFV hG hGV φ
    exact hnat F G φ (hconc F hF hFV).2 (hconc G hG hGV).2
  · intro F hF hFV
    exact (hconc F hF hFV).1
  · intro F hF hFV T g
    obtain ⟨hord, hder⟩ := hbc F hF hFV T g
    haveI hordI : IsIso ((stackOrdinaryBaseChange π hC hM T g).app F) := hord
    have hfinM : SheafOfModules.isFiniteLocallyFree (Oet[M.X])
        ((Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism π.left hM hC)).obj F) :=
      (hconc F hF hFV).1
    haveI : HasPullbacks (AlgebraicSpaceEtaleObject M.X.toSchPseudofunctor) :=
      etaleSite_hasPullbacks M.X.toSchPseudofunctor
    have hfinG : SheafOfModules.isFiniteLocallyFree (Oet[schemeStack T])
        ((Sheaf.modulePullback (RingEt[M.X]) (RingEt[schemeStack T])
          (inducedEtaleRingedToposMorphism g hM (schemeStack_isDeligneMumford T))).obj
          ((Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism π.left hM hC)).obj F)) :=
      modulePullback_preserves_isFiniteLocallyFree _ hfinM
    refine ⟨?_, hord, hder, ⟨?_⟩⟩
    · exact ObjectProperty.prop_of_iso
        (P := SheafOfModules.isFiniteLocallyFree (Oet[schemeStack T]))
        (asIso ((stackOrdinaryBaseChange π hC hM T g).app F)) hfinG
    · let cmpR := ringedToposSinglePullbackComparison rEt⟨C, π, g, hC, hM, T⟩ 0 F
      let cmpG := ringedToposSinglePullbackComparison gEt⟨g, hM, T⟩ 0
        ((Sheaf.moduleDirectImage πEt⟨π, hC, hM⟩).obj F)
      haveI hcmpR : IsIso cmpR :=
        singlePullbackIsIsoOfFiniteLocallyFree (RingEt[C.X]) (RingEt[XT⟨π, g⟩])
          rEt⟨C, π, g, hC, hM, T⟩ F hF
      haveI hcmpG : IsIso cmpG :=
        singlePullbackIsIsoOfFiniteLocallyFree (RingEt[M.X]) (RingEt[schemeStack T])
          gEt⟨g, hM, T⟩ ((Sheaf.moduleDirectImage πEt⟨π, hC, hM⟩).obj F)
          (hconc F hF hFV).1
      haveI hbc0 : IsIso ((dBC⟨C, π, g, hC, hM, T⟩).app ((single₀[C.X]).obj F)) := hder 0
      obtain ⟨iT, hsq⟩ :=
        degreeZeroBaseChangeSquare_exists_iso
          (bc := dBC⟨C, π, g, hC, hM, T⟩)
          (ord := stackOrdinaryBaseChange π hC hM T g)
          (sC := single₀[C.X]) (sM := single₀[M.X])
          (sCT := single₀[XT⟨π, g⟩]) (sT := single₀[schemeStack T])
          (F := F) (iF := iDeg0 F (hconc F hF hFV).2)
          (cmpR := cmpR) (cmpG := cmpG)
      exact ⟨iT, hsq⟩

end HodgeAtoms.Stack
