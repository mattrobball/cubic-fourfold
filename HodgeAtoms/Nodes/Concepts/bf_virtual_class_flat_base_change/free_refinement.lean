module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.global_two_term_presentation

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.conormal_frame


public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.etale_frame_splitting
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.frame_sieve
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.refined_chart
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_hom_is_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.finite_simultaneous_subproduct_refinement.etale_fibre_cover
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.stack_finite_locally_free_of_affine_chart_sections_finite_projective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.scheme_point_injective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
public section

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces MonoidalCategory
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)
open HomologicalComplex

namespace HodgeAtoms.Stack

set_option quotPrecheck false in
local notation "Mod(" X ")" => SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing X))

attribute [local instance] smallEtaleHasDerivedCategory etaleSite_hasPullbacks

variable {X S : StackInGroupoids.{0}} {p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}

/-- An étale covering sieve at an embedding chart contains a chart square
through any specified point, over the identity on the base and source stacks. -/
theorem exists_chartSquare_in_sieve (hX : IsDeligneMumford X)
    (c : RelativeConeEmbeddingChart p) (x : c.U)
    {S₀ : Sieve (normalSheafChartEtaleObject c).object}
    (hS₀ : S₀ ∈ etaleTopology X.toSchPseudofunctor (normalSheafChartEtaleObject c).object) :
    ∃ (b : RelativeConeEmbeddingChart p) (θ : b.point ⟶ c.point)
      (sq : RelativeChartSquare (p := p) (p' := p) (g := 𝟙 X.toSchPseudofunctor)
        (i := 𝟙 S.toSchPseudofunctor) ((Bicategory.leftUnitor p) ≪≫ (Bicategory.rightUnitor p).symm) c b)
      (f : (normalSheafChartEtaleObject b).object ⟶ (normalSheafChartEtaleObject c).object),
      Etale θ.base ∧ x ∈ Set.range θ.base ∧ θ.base = sq.h ∧
      EtaleSiteHom.φ f = AlgSpace.ofScheme.map sq.h ∧ S₀ f := by
  let chart := (normalSheafChartEtaleObject c).object
  obtain ⟨Z, r, hrS, y, hy⟩ :=
    etaleTopology_pointSurj_of_mem X hX hS₀ (schemePoint c.U x)
  obtain ⟨V, a, bMap, hab, haEt, hlift⟩ :=
    exists_scheme_refinement_of_etale (𝟙 chart.V) (EtaleSiteHom.φ r)
      (etaleSiteHom_isEtale X hX r)
  let t : V ⟶ c.U := yoneda.preimage a.hom
  have ht_map : yoneda.map t = a.hom := Functor.map_preimage yoneda a.hom
  have hat : AlgSpace.ofScheme.map t = a := by
    apply ObjectProperty.hom_ext
    exact ht_map
  have ht_etale : Etale t := by
    have hpre : MorphismProperty.presheaf @Etale (yoneda.map t) := by
      rw [ht_map]
      exact presheafEtale_of_isEtaleSpaceHom_ofScheme a haEt
    exact MorphismProperty.of_relative_map hpre
  obtain ⟨q, hq⟩ := hlift (schemePoint c.U x) y (by
    rw [ObjectProperty.FullSubcategory.id_hom]
    change Points.map (𝟙 (yoneda.obj c.U)) (schemePoint c.U x) = Points.map (EtaleSiteHom.φ r).hom y
    have hid : Points.map (𝟙 (yoneda.obj c.U)) (schemePoint c.U x) = schemePoint c.U x := by
      obtain ⟨rep, hrep⟩ := Points.exists_rep (schemePoint c.U x)
      rw [← hrep, Points.map_mk]
      rfl
    rw [hid]
    exact hy.symm)
  obtain ⟨v, hvq⟩ := exists_schemePoint_eq V q
  have hv : t v = x := by
    apply schemePoint_injective c.U
    rw [← schemePoint_map t v, ht_map, hvq]
    exact hq
  obtain ⟨b, u, hu_open, ⟨w, hw⟩, sq, hsq⟩ := exists_refinedEmbeddingChart p c t v
  have : IsOpenImmersion u := hu_open
  let srcB : (schemeStack b.U).toSchPseudofunctor ⟶ X.toSchPseudofunctor := b.toSource
  let srcC : (schemeStack c.U).toSchPseudofunctor ⟶ X.toSchPseudofunctor := c.toSource
  let isoBC : @Iso ((ofAlgSpace (AlgSpace.ofScheme.obj b.U)).toSchPseudofunctor ⟶
      X.toSchPseudofunctor) _ srcB
      (CategoryTheory.Pseudofunctor.ofPresheafMap (AlgSpace.ofScheme.map sq.h).hom ≫
        srcC) :=
    (Bicategory.rightUnitor srcB).symm ≪≫ sq.c₁ ≪≫
      Bicategory.whiskerRightIso (eqToIso (HodgeAtoms.schemeStackMap_def sq.h)) srcC
  let f_bc : (normalSheafChartEtaleObject b).object ⟶ (normalSheafChartEtaleObject c).object :=
    (⟨AlgSpace.ofScheme.map sq.h, isoBC⟩ :
      EtaleSiteHom (normalSheafChartEtaleObject b).object (normalSheafChartEtaleObject c).object)
  have hfac : (AlgSpace.ofScheme.map u ≫ bMap) ≫ EtaleSiteHom.φ r = EtaleSiteHom.φ f_bc := by
    calc
      (AlgSpace.ofScheme.map u ≫ bMap) ≫ EtaleSiteHom.φ r
          = AlgSpace.ofScheme.map u ≫ (bMap ≫ EtaleSiteHom.φ r) := Category.assoc _ _ _
      _ = AlgSpace.ofScheme.map u ≫ (a ≫ 𝟙 chart.V) := by rw [hab]
      _ = AlgSpace.ofScheme.map u ≫ a := by rw [Category.comp_id]
      _ = AlgSpace.ofScheme.map u ≫ AlgSpace.ofScheme.map t := by rw [hat]
      _ = AlgSpace.ofScheme.map (u ≫ t) := (AlgSpace.ofScheme.map_comp u t).symm
      _ = AlgSpace.ofScheme.map sq.h := by rw [hsq]
      _ = EtaleSiteHom.φ f_bc := rfl
  obtain ⟨l, hl⟩ := etaleSiteHom_exists_lift f_bc r (AlgSpace.ofScheme.map u ≫ bMap) hfac
  have hf_mem : S₀ f_bc := by
    rw [← hl]
    exact S₀.downward_closed hrS l
  let θ : b.point ⟶ c.point :=
    ⟨sq.h, (isoBC.hom.as.app ⟨op b.U⟩).toNatTrans.app (ULift.up (Discrete.mk (𝟙 b.U))) ≫
      (c.toSource.app ⟨op b.U⟩).toFunctor.map (eqToHom (congrArg (fun q => ULift.up (Discrete.mk q))
        ((Category.id_comp sq.h).trans (Category.comp_id sq.h).symm))) ≫
      (c.toSource.naturality sq.h.op.toLoc).hom.toNatTrans.app (ULift.up (Discrete.mk (𝟙 c.U)))⟩
  have hθ_etale : Etale θ.base := by
    change Etale sq.h
    rw [hsq]
    infer_instance
  have hθ_range : x ∈ Set.range θ.base := by
    refine ⟨w, ?_⟩
    change sq.h w = x
    rw [hsq]
    change t (u w) = x
    rw [hw, hv]
  exact ⟨b, θ, sq, f_bc, hθ_etale, hθ_range, rfl, rfl, hf_mem⟩

/-- Given a global two-term presentation on a Deligne–Mumford stack, a relative embedding chart and a point of its source, there is another embedding chart mapping to the original stack point over an étale map hitting the chosen point. Both terms restrict to finite free modules on the new chart object. -/
theorem exists_chartFrameRefinement (hX : IsDeligneMumford X)
    {K : DerivedCategory Mod(X.toSchPseudofunctor)} (P : GlobalTwoTermPresentation X hX K)
    (c : RelativeConeEmbeddingChart p) (x : c.U) :
    ∃ (b : RelativeConeEmbeddingChart p) (θ : b.point ⟶ c.point),
    Etale θ.base ∧ x ∈ Set.range θ.base ∧
    Stacks.SheafOfModules.IsFiniteFree
      ((ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)).over (normalSheafChartEtaleObject b).object)
      (P.neg.over (normalSheafChartEtaleObject b).object) ∧
    Stacks.SheafOfModules.IsFiniteFree
      ((ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)).over (normalSheafChartEtaleObject b).object)
      (P.zero.over (normalSheafChartEtaleObject b).object) := by
  let chart := (normalSheafChartEtaleObject c).object
  obtain ⟨S₀, hS₀, hfree⟩ :=
    exists_double_finiteFree P.neg_locallyFree P.zero_locallyFree chart
  obtain ⟨b, θ, _, f, hθ_etale, hθ_range, _, _, hf_mem⟩ :=
    exists_chartSquare_in_sieve hX c x hS₀
  have hfree_b := hfree f hf_mem
  exact ⟨b, θ, hθ_etale, hθ_range, hfree_b.1, hfree_b.2⟩

end HodgeAtoms.Stack
