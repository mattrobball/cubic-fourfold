module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.general_etale_ideal.coefficient_map_sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.truncation_base_change
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_conormal_generators
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_point_ring
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_conormal_class.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.etale_zariski_ringed_topos_morphism.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2_ring_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.api
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.comparison_functor.api
import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation.api.representedGlobalSectionsEvaluation_transport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.section_models.chart_transport.api
public noncomputable section
open HodgeAtoms.Nodes.«def».c.square_zero_thickening
set_option autoImplicit false

open scoped AlgebraicGeometry
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false
local notation "Ring(" U ")" => structureSheafCommRing (schemeStack U).toSchPseudofunctor

set_option quotPrecheck false
local notation "EtaleRing" P:arg =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))

set_option quotPrecheck false
local notation "OpenAt" P:arg W:arg =>
  let Y := (schemeStack P).toSchPseudofunctor
  let chart := ((schemeEtaleComparisonFunctor P).obj (Scheme.Etale.mk (𝟙 P))).object
  (zariskiRestrictionSiteFunctor Y P chart.v chart.isEtale).obj W

set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency false

attribute [local irreducible] inducedEtaleRingedToposMorphism Sheaf.modulePullback
  Sheaf.modulePullbackDirectImageAdjunction


open HodgeAtoms.SchemeEtaleZariski
local notation "SDM" T => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)


local notation "Charts" X => InducedCategory
  (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
  (fun Q : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => Q.object)

/-- A morphism between the representing spaces of two charts induces a section pair
on the top opens compatible with both canonical chart section pairs. -/
theorem traceKernel_chart_top_pairs {X X' : AlgSpace.{u}}
    (A : Charts X) (B : Charts X') (c : A.object.V ⟶ B.object.V) :
    let k := AlgSpace.ofScheme.preimage (A.chart.inv ≫ c ≫ B.chart.hom)
    ∃ p : (sectionPairPresheaf (schemeStackMap k) (OpenAt B.U ⊤)
      (SDM B.U) (SDM A.U)).obj (op (OpenAt A.U ⊤)),
      (chartTopSectionPair X A).1 ≫ c = p.1 ≫ (chartTopSectionPair X' B).1 := by
  intro k
  let l := (⊤ : A.U.Opens).ι ≫ k ≫ B.U.topIso.inv
  have hl : l ≫ (⊤ : B.U.Opens).ι = (⊤ : A.U.Opens).ι ≫ k := by
    unfold l
    rw [← Scheme.topIso_hom B.U, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  refine ⟨⟨AlgSpace.ofScheme.map l, eqToIso ?_⟩, ?_⟩
  · have hv (Y : Scheme.{u}) :
        homOfStrongTrans (OpenAt Y ⊤).v = yoneda.map (⊤ : Y.Opens).ι := by
      rw [show (OpenAt Y ⊤).v = (ofPresheafHom (yoneda.map (⊤ : Y.Opens).ι)).vcomp
          ((schemeEtaleComparisonFunctor Y).obj (Scheme.Etale.mk (𝟙 Y))).object.v from
          zariskiRestrictionObj_comparison_id_v Y ⊤, schemeEtaleComparisonFunctor_id_obj_v]
      ext T x
      rfl
    apply strongTrans_eq_of_pt
    intro T x
    have he : (AlgSpace.ofScheme.map l).hom ≫ homOfStrongTrans (OpenAt B.U ⊤).v =
        homOfStrongTrans (OpenAt A.U ⊤).v ≫ yoneda.map k := by
      rw [hv, hv, AlgSpace.ofScheme_map_hom, ← Functor.map_comp, hl, Functor.map_comp]
    exact congrArg (fun a => a.app (op T) (Pseudofunctor.ofPresheaf.objEquiv (op T) x)) he
  · rw [chartTopSectionPair_fst, chartTopSectionPair_fst]
    change (AlgSpace.ofScheme.map (⊤ : A.U.Opens).ι ≫ A.chart.inv) ≫ c =
      AlgSpace.ofScheme.map l ≫ AlgSpace.ofScheme.map (⊤ : B.U.Opens).ι ≫ B.chart.inv
    have hk : AlgSpace.ofScheme.map k = A.chart.inv ≫ c ≫ B.chart.hom := AlgSpace.ofScheme.map_preimage _
    rw [← Category.assoc (AlgSpace.ofScheme.map l), ← Functor.map_comp, hl, Functor.map_comp, hk]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]

end HodgeAtoms.Stack
