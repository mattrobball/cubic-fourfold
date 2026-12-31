module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dense_open_etale_subcategory
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_topology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.etale_chart_isOpenMap
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_embedding
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map.api
import HodgeAtoms.Nodes.«def».chow.pointed_etale_chart_refinement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_sieve_mem_of_point_surj
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_hom_is_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.dense_open_dimension_helpers.etaleAtlas_points_surjective
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofScheme_precomp
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement
import HodgeAtoms.Nodes.«def».stack_layer.nonempty_modification_symm_stack
import HodgeAtoms.Nodes.«def».stack_layer.nonempty_modification_trans
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map
import HodgeAtoms.Nodes.«def».stack_layer.points.map
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_modification_ofAlgSpace

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A scheme chart covers every site object whose image is contained in the chart image. -/
@[blueprint "etale_chart_sieve_of_range"]
theorem etaleChart_sieve_of_range {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (D : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack D) X)
    (ht : IsRepresentableWith (HoldsViaSome @Etale) t) :
      ∀ Q : AlgebraicSpaceEtaleObject X.toSchPseudofunctor,
        (∀ (T : Scheme.{u}) (g : AlgSpace.ofScheme.obj T ⟶ Q.V) (s : T),
          dmFiniteTypeProperStacks.pointOfScheme X T
            (Pseudofunctor.StrongTrans.vcomp (ofPresheafHom g.hom) Q.v) s ∈ Set.range (dmFiniteTypeProperStacks.pointOfScheme X D t)) →
        Sieve.generate (fun {Y : AlgebraicSpaceEtaleObject X.toSchPseudofunctor} (_f : Y ⟶ Q) =>
          Nonempty (Y ⟶ (⟨AlgSpace.ofScheme.obj D, t, ht⟩ :
            AlgebraicSpaceEtaleObject X.toSchPseudofunctor))) ∈
          etaleTopology X.toSchPseudofunctor Q := by
  intro Q hQ
  apply etaleTopology_sieve_mem_of_pointSurj
  · intro W f _hf
    exact etaleSiteHom_isEtale X hX f
  · intro x
    obtain ⟨U, aU, haU⟩ := Q.V.2.exists_etaleAtlas
    obtain ⟨u, hu⟩ := etaleAtlas_points_surjective aU haU x
    let φU : AlgSpace.ofScheme.obj U ⟶ Q.V := ⟨aU⟩
    let pU : StackInGroupoids.Hom (schemeStack U) X :=
      (ofPresheafHom aU).vcomp Q.v
    have hpUrep : IsRepresentableWith (HoldsViaSome @Etale) pU := by
      have hatlas : IsEtaleSpaceHom φU := isEtaleSpaceHom_of_etaleAtlas φU haU
      have hrepU : IsRepresentableWith (HoldsViaSome @Etale) (ofPresheafHom aU) :=
        (isEtaleSpaceHom_iff φU).1 hatlas
      exact compositionRepresentableEtale _ _ hrepU Q.isEtale
    have hmem : StackPoints.ofScheme pU u ∈ Set.range (StackPoints.ofScheme t) := by
      have h1 := hQ U φU u
      rw [dmFiniteTypeProperStacks_pointOfScheme] at h1
      exact h1
    obtain ⟨d0, hd0⟩ := hmem
    obtain ⟨W, a_sch, b_sch, w, r, haEt, hbEt, haw, hbw, ⟨m1⟩, ⟨m2⟩⟩ :=
      pointedEtaleChartRefinement pU t hpUrep ht u d0 hd0.symm
    have haCompRep : IsRepresentableWith (HoldsViaSome @Etale)
        ((ofPresheafHom (yoneda.map a_sch)).vcomp pU) :=
      compositionRepresentableEtale _ _ (schemeMap_isRepresentableWith a_sch haEt) hpUrep
    let Sobj : AlgebraicSpaceEtaleObject X.toSchPseudofunctor :=
      ⟨AlgSpace.ofScheme.obj W, (ofPresheafHom (yoneda.map a_sch)).vcomp pU, haCompRep⟩
    have mkSiteHom : ∀ (Tobj : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
        (φ : AlgSpace.ofScheme.obj W ⟶ Tobj.V),
        Pseudofunctor.StrongTrans.Modification Sobj.v
          (CategoryTheory.Pseudofunctor.ofPresheafMap φ.hom ≫ Tobj.v) →
        ∃ f : EtaleSiteHom Sobj Tobj, EtaleSiteHom.φ f = φ := by
      intro Tobj φ m
      have : ∀ s, IsGroupoid ↥(X.toSchPseudofunctor.obj s) :=
        fun s => X.isGroupoid_obj s
      have : ∀ s, IsIso (m.app s) := fun s => Cat.Hom₂.isIso_of_isIso_app (m.app s)
      exact ⟨⟨φ, Pseudofunctor.StrongTrans.isoMk (fun s => asIso (m.app s))
        (fun f => m.naturality f)⟩, rfl⟩
    obtain ⟨m1s⟩ := nonempty_modification_symm_stack ⟨m1⟩
    obtain ⟨mg⟩ := nonempty_modification_trans ⟨m1s⟩ ⟨m2⟩
    obtain ⟨g, _hgφ⟩ := mkSiteHom (⟨AlgSpace.ofScheme.obj D, t, ht⟩ :
        AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (AlgSpace.ofScheme.map b_sch) mg
    let φf : AlgSpace.ofScheme.obj W ⟶ Q.V := AlgSpace.ofScheme.map a_sch ≫ φU
    have hφfhom : φf.hom = yoneda.map a_sch ≫ aU := rfl
    obtain ⟨massoc⟩ : Nonempty (Pseudofunctor.StrongTrans.Modification
        (((ofPresheafHom (yoneda.map a_sch)).vcomp (ofPresheafHom aU)).vcomp Q.v)
        ((ofPresheafHom (yoneda.map a_sch)).vcomp ((ofPresheafHom aU).vcomp Q.v))) :=
      ⟨(Pseudofunctor.StrongTrans.associator _ _ _).hom.as⟩
    obtain ⟨massocs⟩ := nonempty_modification_symm_stack ⟨massoc⟩
    obtain ⟨mf1⟩ := nonempty_modification_trans ⟨m1⟩ ⟨massocs⟩
    obtain ⟨mf2⟩ := nonempty_modification_trans ⟨m1s⟩ ⟨mf1⟩
    have mf : Pseudofunctor.StrongTrans.Modification Sobj.v
        (CategoryTheory.Pseudofunctor.ofPresheafMap φf.hom ≫ Q.v) := by
      have hφfhom' : φf.hom =
          (AlgSpace.ofScheme.map a_sch).hom ≫ φU.hom := rfl
      have e2 : CategoryTheory.Pseudofunctor.ofPresheafMap
            ((AlgSpace.ofScheme.map a_sch).hom ≫ φU.hom) =
          (ofPresheafHom (AlgSpace.ofScheme.map a_sch).hom).vcomp
            (ofPresheafHom φU.hom) :=
        strongTrans_eq_of_modification_ofAlgSpace
          ⟨(CategoryTheory.Pseudofunctor.ofPresheafMapComp _ _).hom.as⟩
      have mf2' : Pseudofunctor.StrongTrans.Modification Sobj.v
          (((ofPresheafHom (AlgSpace.ofScheme.map a_sch).hom).vcomp
            (ofPresheafHom φU.hom)).vcomp Q.v) := mf2
      rw [← e2, ← hφfhom'] at mf2'
      exact mf2'
    obtain ⟨f, hfφ⟩ := mkSiteHom Q φf mf
    refine ⟨Sobj, f, ⟨Sobj, 𝟙 Sobj, f, ⟨g⟩, by simp⟩, schemePoint W w, ?_⟩
    have hpt : Points.map φf.hom (schemePoint W w) =
        Points.map aU (schemePoint U u) := by
      calc Points.map φf.hom (schemePoint W w)
          = Points.map (yoneda.map a_sch ≫ aU) (schemePoint W w) :=
            congrArg (fun α => Points.map α (schemePoint W w)) hφfhom
        _ = Points.map aU (Points.map (yoneda.map a_sch) (schemePoint W w)) :=
            pointsMap_comp _ _ _
        _ = Points.map aU (schemePoint U u) := by rw [schemePoint_map, haw]
    exact (congrArg (fun ψ => Points.map ψ.hom (schemePoint W w)) hfφ).trans
      (hpt.trans hu)

end HodgeAtoms.Stack
