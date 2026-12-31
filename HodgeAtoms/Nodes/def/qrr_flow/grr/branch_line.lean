module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.scheme_cover
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_datum
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import StacksFrontier.AlgebraicGeometry.Chow.LocalizedChern.RegularImmersionStructureSheaf
import StacksFrontier.AlgebraicGeometry.Modules.DualShortExact
import StacksFrontier.AlgebraicGeometry.Reflexive.DualMap

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.stable_curve
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.cover_nodal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_tautological_quotient.scheme_helpers
public import StacksFrontier.AlgebraicGeometry.Chow.ChernClassDerived.DirectSum
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.residue_epi
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_datum.cotangent_rank.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.new_marking_cotangent_degree.psi_line_scheme_comparison.curve_cartesian_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.new_marking_cotangent_degree.psi_line_scheme_comparison.scheme_realization_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers.section_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_to_etale_pullback_iso
import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_cut.comparison.api
import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_bundle.cotangent_base
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.g
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_proj_product_hyperplane
public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open Stacks.Chow Stacks.AlgebraicGeometry.RegularIdealSheaf Stacks.AlgebraicGeometry.ReflexiveModules
open Stacks.AlgebraicGeometry.SheafOfModules (IsFiniteLocallyFreeOfRank)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

open Stack QRR
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

set_option backward.isDefEq.respectTransparency false

local notation "B₀" => Spec (CommRingCat.of ℂ)
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
set_option quotPrecheck false in
local notation "h(" U ")" =>
  (StackOver.mk (schemeStack U) (schemeStackMap (Comma.hom U)) : StackOver B₀)


local notation "Ω(" p ")" => Stacks.AlgebraicGeometry.Scheme.Hom.relativeDifferentials p


set_option quotPrecheck false
local notation "z(" A "," n "," b ";" Z "," w ")" =>
  (⟨Z, w⟩ : Pseudofunctor.CoGrothendieck M(A,n,b).X.toSchPseudofunctor)

/-- The cotangent line pulled back along a scheme cover at a marking is the pullback of the
relative differentials of the pulled-back curve along its marking section. -/
@[blueprint "HodgeAtoms.qrrCoverCotangentIso"]
theorem qrrCoverCotangentIso {Y : SmoothProjectiveComplexVariety} {n : ℕ} {β : H₂(Y)}
    {i : Fin n} {L : StackFiniteLocallyFreeModule M(Y,n,β).X}
    (hL : QrrFlowGRRCotangentBundle Y n β i L)
    {Z : Scheme.{0}} (v : (schemeStack Z).toSchPseudofunctor ⟶ M(Y,n,β).X.toSchPseudofunctor)
    (x : M(Y,n,β).X.toSchPseudofunctor.obj ⟨op Z⟩)
    (hx : x = (v.app ⟨op Z⟩).toFunctor.obj ⟨⟨𝟙 Z⟩⟩) :
    Nonempty (((stackFiniteLocallyFree_pullback v L).pullback ⟨Z, ⟨⟨𝟙 Z⟩⟩⟩).obj ≅
      (Scheme.Modules.pullback (stableMapCurveMark i z(Y,n,β;Z,x)).1).obj Ω(stableMapCurveBase z(Y,n,β;Z,x))) := by
  let := degreeStableMapProperty_isClosed Y n β
  let hM : IsDeligneMumford M(Y,n,β).X := (stableMapDMRealization_dm Y n β).1
  let p := chosenStableMapMarkedCotangentPresentation Y n β hM
  subst hx
  let F := (degreeStableMapProperty Y n β).fullsubcategory
  let zv : (totalProj F).Fiber Z := (v.app ⟨op Z⟩).toFunctor.obj ⟨⟨𝟙 Z⟩⟩
  let η : F.obj ⟨op (Over.mk (SliceExtension.g zv))⟩ := (SliceExtension.base_eq zv).symm ▸ zv.1.fiber
  obtain ⟨g, cart, sections⟩ :=
    stableMap_curve_twoCartesian_and_section Y n β (Over.mk (SliceExtension.g zv)) hM p v η
      ⟨eqToIso (SliceExtension.mk_eta zv).symm⟩
  let curve := η.obj.of.obj.curve
  obtain ⟨ht⟩ := sections i
  obtain ⟨e_sec⟩ := section_pullback_cotangent p i
    (schemeStack_isDeligneMumford Z) (schemeStack_isDeligneMumford curve.total)
    v (schemeStackMap curve.toBase) g cart (schemeStackMap (curve.marking i)) ht
  obtain ⟨e_pull⟩ := stackFiniteLocallyFree_toEtale_pullback_iso v hM
    (schemeStack_isDeligneMumford Z) L
  obtain ⟨e_cut⟩ := qrrCutLine hL
  have e0 : stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback v L) ≅
      (SheafOfModules.restrictScalars.{1} (structureSheafComparison (schemeStack Z)).inv).obj
        (stackSectionCotangentModule (schemeStack_isDeligneMumford Z)
          (schemeStack_isDeligneMumford curve.total) (schemeStackMap curve.toBase)
          (schemeStackMap (curve.marking i))) :=
    e_pull.symm ≪≫ rationalSectionPullbackTarget_mapIso v
      (schemeStack_isDeligneMumford Z) hM e_cut ≪≫ e_sec
  have hN := Stack.gwMarkedSectionCotangentLine_isInvertible_ofPointed curve i
  have hline : Nonempty (((stackFiniteLocallyFree_pullback v L).pullback ⟨Z, ⟨⟨𝟙 Z⟩⟩⟩).obj ≅
      HodgeAtoms.Nodes.Concepts.gwMarkedSectionCotangentLine curve.toBase (curve.marking i)) := by
    obtain ⟨a⟩ := Stack.stackSectionCotangent_iso_normalChartEtaleModule curve.toBase (curve.marking i)
    refine Stack.stackFiniteLocallyFree_pullback_id_iso_of_normalChartEtaleModule Z
      (schemeStack_isDeligneMumford Z) (stackFiniteLocallyFree_pullback v L) _ ⟨inferInstance, inferInstance⟩ ?_
    let S := schemeStack Z
    have hcomp : SheafOfModules.restrictScalars.{1} (structureSheafComparison S).inv ⋙
        SheafOfModules.restrictScalars.{1} (structureSheafComparison S).hom = 𝟭 _ := by
      rw [Stacks.SheafOfModules.restrictScalars_comp, Iso.hom_inv_id]
      rfl
    have c := (SheafOfModules.restrictScalars.{1}
      (structureSheafComparison S).hom).mapIso e0
    rw [← Functor.comp_obj, hcomp, Functor.id_obj] at c
    exact c ≪≫ a
  obtain ⟨e_line⟩ := hline
  have key : ∀ {B : Over (Spec (CommRingCat.of ℂ))} (h : zv.1.base = B)
      (y : F.obj ⟨op zv.1.base⟩),
      (Scheme.Modules.pullback
          ((h ▸ y : F.obj ⟨op B⟩).obj.of.obj.curve.marking i)).obj
        Ω((h ▸ y : F.obj ⟨op B⟩).obj.of.obj.curve.toBase) ≅
        (Scheme.Modules.pullback
          (eqToHom (congrArg Over.left h).symm ≫ y.obj.of.obj.curve.marking i)).obj
          Ω(y.obj.of.obj.curve.toBase ≫ eqToHom (congrArg Over.left h)) := by
    intro B h y
    subst h
    exact eqToIso (by simp)
  refine ⟨e_line ≪≫ ?_⟩
  rw [Stack.gwMarkedSectionCotangentLine_eq_pullback]
  refine ((Scheme.Modules.pullback _).mapIso (Stack.gwCotangentΩIsoRelativeDifferentials _)) ≪≫ ?_
  exact key (SliceExtension.base_eq zv) zv.1.fiber

end HodgeAtoms
