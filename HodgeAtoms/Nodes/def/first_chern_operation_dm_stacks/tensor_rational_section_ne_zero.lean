module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.tensor_section
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.tensor_power_rational_section_ne_zero
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.tensor_section.api
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_zero_germ_open_vanish
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.rational_section_representative.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.tensor_power_rational_section_exists_child1.rational_section_nonzero_affine_chart
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.tensor_power_rational_section_exists_child1.dense_open_framed_chart
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.tensor_power_rational_section_exists_child1.dense_open_frame_scalar
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.tensor_power_rational_section_exists_child1.dense_open_scalar_unit
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.tensor_power_rational_section_exists_child1.dense_open_chart_reduced
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.tensor_power_rational_section_exists_child1.generic_nonzero_rational_section.dense_open_chart_coverage
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.RestrictScalarsEssentialImage
import StacksFrontier.CategoryTheory.Sites.Cohomology.Torsors.PicardGroupOfARingedSite
import StacksFrontier.CategoryTheory.Sites.Cohomology.Torsors.TensorPowerOfATensorProduct
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PullbackTensorSectionsSite
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.MonoidalLocalizedSections
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dense_open_etale_hom_closed
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.tensor_power_rational_section_exists_child1.generic_nonzero_rational_section.structure_sheaf_detection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.etale_chart_isOpenMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_sieve_mem_of_point_surj
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.etale_differentials_slice_derivations
import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_hom_is_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.dense_open_dimension_helpers.etaleAtlas_points_surjective
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle
import HodgeAtoms.Nodes.«def».chow.pointed_etale_chart_refinement
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_topology
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofScheme_precomp
import HodgeAtoms.Nodes.«def».stack_layer.nonempty_modification_symm_stack
import HodgeAtoms.Nodes.«def».stack_layer.nonempty_modification_trans
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map
import HodgeAtoms.Nodes.«def».stack_layer.points.map
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_modification_ofAlgSpace
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry MonoidalCategory
open TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- On an integral Deligne–Mumford stack with irreducible point space and reduced étale scheme
charts, the tensor of two nonzero rational sections of invertible modules is nonzero. -/
@[blueprint "tensor_rational_section_ne_zero"]
theorem tensorRationalSection_ne_zero
    {B : Scheme.{u}} {T : StackOver B}
    (hTdm : IsDeligneMumford T.X)
    (hTred : ∀ (D : Scheme.{u}) (p : StackInGroupoids.Hom (schemeStack D) T.X),
      IsRepresentableWith (HoldsViaSome @Etale) p → IsReduced D)
    (hTirr : @IrreducibleSpace (dmFiniteTypeProperStacks.points T.X)
      (dmFiniteTypeProperStacks.pointsTopology T.X))
    (A C : SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf
      (structureSheafCommRing T.X.toSchPseudofunctor)))
    (hA : TauCeti.SheafOfModules.IsInvertible
      (R := TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing T.X.toSchPseudofunctor)) A)
    (hC : TauCeti.SheafOfModules.IsInvertible
      (R := TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing T.X.toSchPseudofunctor)) C)
    (s : rationalSection T.X ((SheafOfModules.restrictScalars.{u + 1}
      (structureSheafComparison T.X).inv).obj A))
    (hs : s ≠ zeroRationalSection T.X _)
    (t : rationalSection T.X ((SheafOfModules.restrictScalars.{u + 1}
      (structureSheafComparison T.X).inv).obj C))
    (ht : t ≠ zeroRationalSection T.X _) :
    tensorRationalSection hTdm A C s t ≠
      zeroRationalSection T.X _ := by
  classical
  revert hs ht
  refine rationalSection.inductionOn s fun r => ?_
  refine rationalSection.inductionOn t fun q => ?_
  intro hr hq hz
  rw [tensorRationalSection_mk] at hz
  obtain ⟨D, hD, hzero⟩ := rationalSection_mk_eq_zero_gives_dense_open_vanish _ _ hz
  rw [tensorRepresentative_denseOpen] at hD
  have hDr : D.val ⊆ r.denseOpen.val := fun x hx => (hD hx).1
  have hDq : D.val ⊆ q.denseOpen.val := fun x hx => (hD hx).2
  have hrD : rationalSection.mk (r.restrict D hDr) ≠ zeroRationalSection T.X _ := by
    intro hcon
    apply hr
    rw [← hcon]
    apply rationalSection.sound
    refine ⟨D, ?_, fun V =>
      (rationalSectionRepresentative.restrict_apply r D hDr V.unop).symm⟩
    rw [rationalSectionRepresentative.restrict_denseOpen]
    exact Set.subset_inter hDr subset_rfl
  have hqD : rationalSection.mk (q.restrict D hDq) ≠ zeroRationalSection T.X _ := by
    intro hcon
    apply hq
    rw [← hcon]
    apply rationalSection.sound
    refine ⟨D, ?_, fun V =>
      (rationalSectionRepresentative.restrict_apply q D hDq V.unop).symm⟩
    rw [rationalSectionRepresentative.restrict_denseOpen]
    exact Set.subset_inter hDq subset_rfl
  haveI : TauCeti.SheafOfModules.IsInvertible
      (R := TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing T.X.toSchPseudofunctor)) A := hA
  obtain ⟨W0, -, hxW0⟩ := exists_affine_value_ne_zero_of_mk_ne_zero hTdm _
    (r.restrict D hDr) hrD
  let x : A.val.obj (op W0.obj) := (r.restrict D hDr).sectionData.val (op W0)
  have hx : x ≠ 0 := hxW0
  obtain ⟨Z, p, hp, g, hy, ⟨e⟩⟩ :=
    exists_framedSchemeChart_sectionRestrict_ne_zero T.X hTdm A W0.obj x hx
  obtain ⟨c, hc, hgen⟩ := exists_frameScalar_existsUnique_smul A _ e _ hy
  haveI : IsReduced Z := hTred Z p hp
  obtain ⟨U, hU, f, -, hUne, hunit⟩ :=
    exists_isUnit_restrict_of_ne_zero_reducedChart T.X hTdm Z p hp c hc
  have hcoverage :
      ∀ (D : Scheme.{u}) (hD : Nonempty D)
        (p : StackInGroupoids.Hom (schemeStack D) T.X)
        (hp : IsRepresentableWith (HoldsViaSome @Etale) p),
        ∃ A : {s : Set (dmFiniteTypeProperStacks.points T.X) //
            @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology T.X) s ∧
              @Dense _ (dmFiniteTypeProperStacks.pointsTopology T.X) s},
          ∀ Q : AlgebraicSpaceEtaleObject T.X.toSchPseudofunctor,
            (∀ (S : Scheme.{u}) (g : AlgSpace.ofScheme.obj S ⟶ Q.V) (s : S),
              dmFiniteTypeProperStacks.pointOfScheme T.X S
                (Pseudofunctor.StrongTrans.vcomp (ofPresheafHom g.hom) Q.v) s ∈ A.1) →
            Sieve.generate
              (fun {Y : AlgebraicSpaceEtaleObject T.X.toSchPseudofunctor} (_f : Y ⟶ Q) =>
                Nonempty (Y ⟶ (⟨AlgSpace.ofScheme.obj D, p, hp⟩ :
                  AlgebraicSpaceEtaleObject T.X.toSchPseudofunctor))) ∈
              etaleTopology T.X.toSchPseudofunctor Q := by
    intro D hD p hp
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points T.X) :=
      dmFiniteTypeProperStacks.pointsTopology T.X
    haveI : IrreducibleSpace (dmFiniteTypeProperStacks.points T.X) := hTirr
    have hopenTop : @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology T.X)
        (Set.range (StackPoints.ofScheme p)) := by
      have h1 : @IsOpen (StackPoints T.X) (StackPoints.instTopologicalSpace T.X)
          (Set.range (StackPoints.ofScheme p)) := by
        rw [← Set.image_univ]
        exact etaleChart_isOpenMap p hp Set.univ isOpen_univ
      exact h1
    have hdenseTop : @Dense _ (dmFiniteTypeProperStacks.pointsTopology T.X)
        (Set.range (StackPoints.ofScheme p)) := by
      obtain ⟨d0⟩ := hD
      have hne : (Set.range (StackPoints.ofScheme p)).Nonempty :=
        ⟨StackPoints.ofScheme p d0, ⟨d0, rfl⟩⟩
      exact @IsOpen.dense _ (dmFiniteTypeProperStacks.pointsTopology T.X) _ inferInstance
        hopenTop hne
    refine ⟨⟨Set.range (StackPoints.ofScheme p), hopenTop, hdenseTop⟩, ?_⟩
    intro Q hQ
    apply etaleTopology_sieve_mem_of_pointSurj
    · intro W f _hf
      exact etaleSiteHom_isEtale T.X hTdm f
    · intro x
      obtain ⟨U, aU, haU⟩ := Q.V.2.exists_etaleAtlas
      obtain ⟨u, hu⟩ := etaleAtlas_points_surjective aU haU x
      let φU : AlgSpace.ofScheme.obj U ⟶ Q.V := ⟨aU⟩
      let pU : StackInGroupoids.Hom (schemeStack U) T.X :=
        (ofPresheafHom aU).vcomp Q.v
      have hpUrep : IsRepresentableWith (HoldsViaSome @Etale) pU := by
        have hatlas : IsEtaleSpaceHom φU := isEtaleSpaceHom_of_etaleAtlas φU haU
        have hrepU : IsRepresentableWith (HoldsViaSome @Etale) (ofPresheafHom aU) :=
          (isEtaleSpaceHom_iff φU).1 hatlas
        exact compositionRepresentableEtale _ _ hrepU Q.isEtale
      have hmem : StackPoints.ofScheme pU u ∈ Set.range (StackPoints.ofScheme p) := by
        have h1 := hQ U φU u
        rw [dmFiniteTypeProperStacks_pointOfScheme] at h1
        exact h1
      obtain ⟨d0, hd0⟩ := hmem
      obtain ⟨W, a_sch, b_sch, w, r, haEt, hbEt, haw, hbw, ⟨m1⟩, ⟨m2⟩⟩ :=
        pointedEtaleChartRefinement pU p hpUrep hp u d0 hd0.symm
      have haCompRep : IsRepresentableWith (HoldsViaSome @Etale)
          ((ofPresheafHom (yoneda.map a_sch)).vcomp pU) :=
        compositionRepresentableEtale _ _ (schemeMap_isRepresentableWith a_sch haEt) hpUrep
      let Sobj : AlgebraicSpaceEtaleObject T.X.toSchPseudofunctor :=
        ⟨AlgSpace.ofScheme.obj W, (ofPresheafHom (yoneda.map a_sch)).vcomp pU, haCompRep⟩
      have mkSiteHom : ∀ (Tobj : AlgebraicSpaceEtaleObject T.X.toSchPseudofunctor)
          (φ : AlgSpace.ofScheme.obj W ⟶ Tobj.V),
          Pseudofunctor.StrongTrans.Modification Sobj.v
            (CategoryTheory.Pseudofunctor.ofPresheafMap φ.hom ≫ Tobj.v) →
          ∃ f : EtaleSiteHom Sobj Tobj, EtaleSiteHom.φ f = φ := by
        intro Tobj φ m
        haveI : ∀ s, IsGroupoid ↥(T.X.toSchPseudofunctor.obj s) :=
          fun s => T.X.isGroupoid_obj s
        haveI : ∀ s, IsIso (m.app s) := fun s => Cat.Hom₂.isIso_of_isIso_app (m.app s)
        exact ⟨⟨φ, Pseudofunctor.StrongTrans.isoMk (fun s => asIso (m.app s))
          (fun f => m.naturality f)⟩, rfl⟩
      obtain ⟨m1s⟩ := nonempty_modification_symm_stack ⟨m1⟩
      obtain ⟨mg⟩ := nonempty_modification_trans ⟨m1s⟩ ⟨m2⟩
      obtain ⟨g, _hgφ⟩ := mkSiteHom (⟨AlgSpace.ofScheme.obj D, p, hp⟩ :
          AlgebraicSpaceEtaleObject T.X.toSchPseudofunctor) (AlgSpace.ofScheme.map b_sch) mg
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
  obtain ⟨E, hcover⟩ := hcoverage U.toScheme hUne _ hU
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points T.X) :=
    dmFiniteTypeProperStacks.pointsTopology T.X
  let F : {z : Set (dmFiniteTypeProperStacks.points T.X) //
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology T.X) z ∧
        @Dense _ (dmFiniteTypeProperStacks.pointsTopology T.X) z} :=
    ⟨D.val ∩ E.val, D.property.1.inter E.property.1,
      D.property.2.inter_of_isOpen_right E.property.2 E.property.1⟩
  have hFq : F.val ⊆ q.denseOpen.val := fun z hz => hDq hz.1
  have hqF : rationalSection.mk (q.restrict F hFq) ≠ zeroRationalSection T.X _ := by
    intro hcon
    apply hq
    rw [← hcon]
    apply rationalSection.sound
    refine ⟨F, ?_, fun W =>
      (rationalSectionRepresentative.restrict_apply q F hFq W.unop).symm⟩
    rw [rationalSectionRepresentative.restrict_denseOpen]
    exact Set.subset_inter hFq subset_rfl
  obtain ⟨W1, -, hy1⟩ := exists_affine_value_ne_zero_of_mk_ne_zero hTdm _
    (q.restrict F hFq) hqF
  have hW1E : ∀ (S : Scheme.{u}) (g' : AlgSpace.ofScheme.obj S ⟶ W1.obj.V) (z : S),
      dmFiniteTypeProperStacks.pointOfScheme T.X S
        (Pseudofunctor.StrongTrans.vcomp (ofPresheafHom g'.hom) W1.obj.v) z ∈ E.val := by
    intro S g' z
    have hval : (q.restrict F hFq).denseOpen.val = F.val :=
      congrArg Subtype.val (rationalSectionRepresentative.restrict_denseOpen q F hFq)
    have hmem : dmFiniteTypeProperStacks.pointOfScheme T.X S
        (Pseudofunctor.StrongTrans.vcomp (ofPresheafHom g'.hom) W1.obj.v) z ∈ F.val := by
      rw [← hval]
      exact W1.property S g' z
    exact hmem.2
  let y : C.val.obj (op W1.obj) := (q.restrict F hFq).sectionData.val (op W1)
  have hy : y ≠ 0 := hy1
  have hcW1 := hcover W1.obj hW1E
  have hsome : ∃ (Y : AlgebraicSpaceEtaleObject T.X.toSchPseudofunctor)
      (a : Y ⟶ W1.obj),
      (Sieve.generate (fun {Y : AlgebraicSpaceEtaleObject T.X.toSchPseudofunctor}
        (_ : Y ⟶ W1.obj) => Nonempty (Y ⟶
          (⟨AlgSpace.ofScheme.obj U.toScheme,
            (ofPresheafHom (yoneda.map U.ι)).vcomp p, hU⟩ :
              AlgebraicSpaceEtaleObject T.X.toSchPseudofunctor)))).arrows a ∧
        Stacks.SheafOfModules.ChangeOfRings.sectionRestrict C y a ≠ 0 := by
    by_contra hnone
    apply hy
    apply Stacks.SheafOfModules.ChangeOfRings.sections_ext C hcW1
    intro Y a ha
    have hzero' : Stacks.SheafOfModules.ChangeOfRings.sectionRestrict C y a = 0 := by
      by_contra hne
      exact hnone ⟨Y, a, ha, hne⟩
    refine hzero'.trans ?_
    symm
    rw [← Stacks.SheafOfModules.ChangeOfRings.coe_map_sectionRestrict]
    exact map_zero (C.val.presheaf.map a.op).hom
  obtain ⟨Y, a, ⟨Y', b, d, ⟨v⟩, hfac⟩, hyY⟩ := hsome
  let vY : Y ⟶ (⟨AlgSpace.ofScheme.obj U.toScheme,
      (ofPresheafHom (yoneda.map U.ι)).vcomp p, hU⟩ :
        AlgebraicSpaceEtaleObject T.X.toSchPseudofunctor) := b ≫ v
  haveI : TauCeti.SheafOfModules.IsInvertible
      (R := TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing T.X.toSchPseudofunctor)) C := hC
  obtain ⟨Z2, p2, hp2, g2, hy2, ⟨e2⟩⟩ :=
    exists_framedSchemeChart_sectionRestrict_ne_zero T.X hTdm C Y
      (Stacks.SheafOfModules.ChangeOfRings.sectionRestrict C y a) hyY
  obtain ⟨c2, hc2, hgen2⟩ := exists_frameScalar_existsUnique_smul C _ e2 _ hy2
  haveI : IsReduced Z2 := hTred Z2 p2 hp2
  obtain ⟨U2, hU2, f2, -, hU2ne, hunit2⟩ :=
    exists_isUnit_restrict_of_ne_zero_reducedChart T.X hTdm Z2 p2 hp2 c2 hc2
  let U2obj : AlgebraicSpaceEtaleObject T.X.toSchPseudofunctor :=
    ⟨AlgSpace.ofScheme.obj U2.toScheme, (ofPresheafHom (yoneda.map U2.ι)).vcomp p2, hU2⟩
  let aQ : U2obj ⟶ W1.obj := f2 ≫ g2 ≫ a
  have hW1F : ∀ (S : Scheme.{u}) (g' : AlgSpace.ofScheme.obj S ⟶ W1.obj.V) (z : S),
      dmFiniteTypeProperStacks.pointOfScheme T.X S
        (Pseudofunctor.StrongTrans.vcomp (ofPresheafHom g'.hom) W1.obj.v) z ∈ F.val := by
    intro S g' z
    have hval : (q.restrict F hFq).denseOpen.val = F.val :=
      congrArg Subtype.val (rationalSectionRepresentative.restrict_denseOpen q F hFq)
    rw [← hval]
    exact W1.property S g' z
  have hU2F := denseOpenEtale_mem_of_hom F.val aQ hW1F
  have hU2D : ∀ (S : Scheme.{u}) (g' : AlgSpace.ofScheme.obj S ⟶ U2obj.V) (z : S),
      dmFiniteTypeProperStacks.pointOfScheme T.X S
        (Pseudofunctor.StrongTrans.vcomp (ofPresheafHom g'.hom) U2obj.v) z ∈ D.val :=
    fun S g' z => (hU2F S g' z).1
  have hU2r : ∀ (S : Scheme.{u}) (g' : AlgSpace.ofScheme.obj S ⟶ U2obj.V) (z : S),
      dmFiniteTypeProperStacks.pointOfScheme T.X S
        (Pseudofunctor.StrongTrans.vcomp (ofPresheafHom g'.hom) U2obj.v) z ∈ r.denseOpen.val :=
    fun S g' z => hDr (hU2D S g' z)
  have hU2q : ∀ (S : Scheme.{u}) (g' : AlgSpace.ofScheme.obj S ⟶ U2obj.V) (z : S),
      dmFiniteTypeProperStacks.pointOfScheme T.X S
        (Pseudofunctor.StrongTrans.vcomp (ofPresheafHom g'.hom) U2obj.v) z ∈ q.denseOpen.val :=
    fun S g' z => hDq (hU2D S g' z)
  have hU2t : ∀ (S : Scheme.{u}) (g' : AlgSpace.ofScheme.obj S ⟶ U2obj.V) (z : S),
      dmFiniteTypeProperStacks.pointOfScheme T.X S
        (Pseudofunctor.StrongTrans.vcomp (ofPresheafHom g'.hom) U2obj.v) z ∈
          (tensorRepresentative hTdm A C r q).denseOpen.val := by
    intro S g' z
    rw [tensorRepresentative_denseOpen]
    exact ⟨hU2r S g' z, hU2q S g' z⟩
  have hpure0 : tensorSectionValue (structureSheafCommRing T.X.toSchPseudofunctor) A C (op U2obj)
      (r.sectionData.val (op ⟨U2obj, hU2r⟩)) (q.sectionData.val (op ⟨U2obj, hU2q⟩)) = 0 := by
    rw [← tensorRepresentative_sectionData_val_apply hTdm A C r q U2obj hU2r hU2q hU2t]
    exact hzero U2obj hU2D
  let aR : U2obj ⟶ W0.obj := f2 ≫ g2 ≫ vY ≫ f ≫ g
  let U2r : denseOpenEtaleSubcategory T.X (r.restrict D hDr).denseOpen :=
    ⟨U2obj, fun S g' z => by
      rw [rationalSectionRepresentative.restrict_denseOpen]
      exact hU2D S g' z⟩
  have hxU : (A.val.map aR.op).hom x = r.sectionData.val (op ⟨U2obj, hU2r⟩) := by
    have hsec := Functor.sections_property (r.restrict D hDr).sectionData
      (j := op W0) (j' := op U2r) ((ObjectProperty.homMk aR).op)
    change (A.val.map aR.op).hom x = (r.restrict D hDr).sectionData.val (op U2r) at hsec
    exact hsec.trans (rationalSectionRepresentative.restrict_apply r D hDr ⟨U2obj, hU2D⟩)
  let U2q : denseOpenEtaleSubcategory T.X (q.restrict F hFq).denseOpen :=
    ⟨U2obj, fun S g' z => by
      rw [rationalSectionRepresentative.restrict_denseOpen]
      exact hU2F S g' z⟩
  have hyU : (C.val.map aQ.op).hom y = q.sectionData.val (op ⟨U2obj, hU2q⟩) := by
    have hsec := Functor.sections_property (q.restrict F hFq).sectionData
      (j := op W1) (j' := op U2q) ((ObjectProperty.homMk aQ).op)
    change (C.val.map aQ.op).hom y = (q.restrict F hFq).sectionData.val (op U2q) at hsec
    exact hsec.trans (rationalSectionRepresentative.restrict_apply q F hFq ⟨U2obj, hU2F⟩)
  letI : Nonempty U2.toScheme := hU2ne
  haveI : Nontrivial ((structureSheafCommRing T.X.toSchPseudofunctor).obj.obj (op U2obj)) := by
    have hF : Presheaf.IsSheaf (etaleTopology T.X.toSchPseudofunctor)
        (structurePresheaf T.X.toSchPseudofunctor) :=
      EtaleDiffLF.structurePresheaf_isSheaf_commRing T.X hTdm
    haveI : IsIso (toSheafify (etaleTopology T.X.toSchPseudofunctor)
        (structurePresheaf T.X.toSchPseudofunctor)) :=
      isIso_toSheafify _ hF
    let φ : (((presheafToSheaf (etaleTopology T.X.toSchPseudofunctor)
          CommRingCat.{u + 1}).obj (structurePresheaf T.X.toSchPseudofunctor)).obj.obj
            (op U2obj)) →+* Γ(U2.toScheme, ⊤) :=
      (representedGlobalSectionsEvaluation U2.toScheme).toRingHom.comp
        (((inv (toSheafify (etaleTopology T.X.toSchPseudofunctor)
          (structurePresheaf T.X.toSchPseudofunctor))).app (op U2obj)).hom)
    have h01 : (0 : (((presheafToSheaf (etaleTopology T.X.toSchPseudofunctor)
          CommRingCat.{u + 1}).obj (structurePresheaf T.X.toSchPseudofunctor)).obj.obj
            (op U2obj))) ≠ 1 := by
      intro h
      have h2 := congrArg φ h
      simp only [map_zero, map_one] at h2
      exact zero_ne_one h2
    exact nontrivial_of_ne _ _ h01
  let site : Stacks.AlgebraicGeometry.RingedSite.{u + 1, u + 1, u + 1} :=
    { C := AlgebraicSpaceEtaleObject T.X.toSchPseudofunctor
      J := etaleTopology T.X.toSchPseudofunctor
      O := structureSheafCommRing T.X.toSchPseudofunctor }
  let sr : A.val.obj (op U2obj) := r.sectionData.val (op ⟨U2obj, hU2r⟩)
  let sq : C.val.obj (op U2obj) := q.sectionData.val (op ⟨U2obj, hU2q⟩)
  have hsGen : ∀ (Q : site.C) (k : Q ⟶ U2obj),
      Function.Bijective (fun z : (Stacks.SheafOfModules.Tensor.ringSheaf site.O).obj.obj (op Q) =>
        z • A.val.restrictₛₗ k.op sr) := by
    intro Q k
    apply (Function.bijective_iff_existsUnique _).2
    intro m
    let kA := k ≫ f2 ≫ g2 ≫ vY ≫ f
    have hkunit : IsUnit (((TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing T.X.toSchPseudofunctor)).obj.map kA.op).hom c) := by
      have hbase : IsUnit (((TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing T.X.toSchPseudofunctor)).obj.map f.op).hom c) := hunit
      have heq : kA = (k ≫ f2 ≫ g2 ≫ vY) ≫ f := by simp [kA, Category.assoc]
      rw [heq, op_comp, Functor.map_comp, RingCat.hom_comp, RingHom.comp_apply]
      exact hbase.map (((TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing T.X.toSchPseudofunctor)).obj.map
          (k ≫ f2 ≫ g2 ≫ vY).op).hom)
    have hkEq : (A.val.map kA.op).hom
        (Stacks.SheafOfModules.ChangeOfRings.sectionRestrict A x g) =
          A.val.restrictₛₗ k.op sr := by
      change (A.val.map kA.op).hom ((A.val.map g.op).hom x) =
        (A.val.map k.op).hom (r.sectionData.val (op ⟨U2obj, hU2r⟩))
      have hpath : kA ≫ g = k ≫ aR := by simp [kA, aR, Category.assoc]
      rw [← hxU, ← PresheafOfModules.map_comp_apply, ← PresheafOfModules.map_comp_apply,
        ← op_comp, ← op_comp, hpath]
    have hg := hgen kA hkunit m
    rw [hkEq] at hg
    exact hg
  have htGen : ∀ (Q : site.C) (k : Q ⟶ U2obj),
      Function.Bijective (fun z : (Stacks.SheafOfModules.Tensor.ringSheaf site.O).obj.obj (op Q) =>
        z • C.val.restrictₛₗ k.op sq) := by
    intro Q k
    apply (Function.bijective_iff_existsUnique _).2
    intro m
    let kC := k ≫ f2
    have hkunit : IsUnit (((TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing T.X.toSchPseudofunctor)).obj.map kC.op).hom c2) := by
      have hbase : IsUnit (((TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing T.X.toSchPseudofunctor)).obj.map f2.op).hom c2) := hunit2
      rw [show kC = k ≫ f2 from rfl, op_comp, Functor.map_comp,
        RingCat.hom_comp, RingHom.comp_apply]
      exact hbase.map (((TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing T.X.toSchPseudofunctor)).obj.map k.op).hom)
    have hkEq : (C.val.map kC.op).hom
        (Stacks.SheafOfModules.ChangeOfRings.sectionRestrict C
          (Stacks.SheafOfModules.ChangeOfRings.sectionRestrict C y a) g2) =
          C.val.restrictₛₗ k.op sq := by
      change (C.val.map kC.op).hom ((C.val.map g2.op).hom ((C.val.map a.op).hom y)) =
        (C.val.map k.op).hom (q.sectionData.val (op ⟨U2obj, hU2q⟩))
      have hpath : kC ≫ g2 ≫ a = k ≫ aQ := by simp [kC, aQ, Category.assoc]
      rw [← hyU]
      simp only [← PresheafOfModules.map_comp_apply, ← op_comp]
      exact congrArg (fun l : Q ⟶ W1.obj => (C.val.presheaf.map l.op).hom y) hpath
    have hg := hgen2 kC hkunit m
    rw [hkEq] at hg
    exact hg
  have hgenTensor := tensorSectionValue_generator_bijective
    (structureSheafCommRing T.X.toSchPseudofunctor) A C U2obj sr sq hsGen htGen
  have h10 : (1 : (structureSheafCommRing T.X.toSchPseudofunctor).obj.obj (op U2obj)) = 0 := by
    apply hgenTensor.injective
    simp [show tensorSectionValue (structureSheafCommRing T.X.toSchPseudofunctor)
      A C (op U2obj) sr sq = 0 from hpure0]
  exact one_ne_zero h10

end HodgeAtoms.Stack
