module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.chart_fibre_vanishing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.etale_direct_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.first_projection_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.scheme_direct_image
public import HodgeAtoms.Nodes.Concepts.scheme_stack_pullback_pair
public import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.proper_direct_image_upper_bound.proper_stack_direct_image_preserves_sums_space_rep_chart_pair.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_source_descent_cover_finite.space_rep_of_atlas.comp_scheme_map
public import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.representable_nodal_duality_descent.etaleSchemeChartPullbackSliceIsoGeneral
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.singlePullbackIsIsoOfFiniteLocallyFree
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.of_scheme_charts.derived_chart_homology
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_derived_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_module_lift_exact
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.acyclic_pushforward_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.two_term_index_complex.lift
public import StacksFrontier.Algebra.Homology.DerivedCategory.SingleDegree
public import StacksFrontier.AlgebraicGeometry.Morphisms.Projective.Composition
public import StacksFrontier.AlgebraicGeometry.Perfect.SingleDegreeRankOpen
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.etale_chart_hom_underlying_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.slice_module_restriction_exact
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps_public.normalChartSliceModules_isEquivalence_general
public import HodgeAtoms.Nodes.def.stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.section_pair_presheaf_restriction.api
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.hom_comp.api
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.scheme_etale_case_universe_bridge
public import HodgeAtoms.Nodes.def.stack_layer.of_alg_space.api
public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans CategoryTheory.Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open HodgeAtoms.SchemeEtaleZariski

namespace HodgeAtoms.Stack

attribute [local instance 10000] HasDerivedCategory.standard _root_.Child1
attribute [local instance 20000] HodgeAtoms.SchemeEtaleZariski.zariskiHasDerivedCategory
attribute [local instance] CategoryTheory.uliftCategory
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
local notation "ZL[" X "]" => (zariskiLiftedCommRingSheaf.{0, 1} X).1

private theorem pullback_iso_probe {C M : StackOver.{0} ℂₛ} (π : StackOver.Hom C M)
    {U : Scheme.{0}} {p : StackInGroupoids.Hom (schemeStack U) M.X}
    (R0 : SpaceRep π.left p)
    {X0 : Scheme.{0}} (w : X0 ⟶ U) {Z : Scheme.{0}} (z : Z ⟶ X0)
    (b : yoneda.obj Z ⟶ R0.space)
    (hb : IsPullback b (yoneda.map z) R0.toBase (yoneda.map w))
    (Vop : X0.Opens) :
    ∃ (ePull : pullback R0.toBase (yoneda.map (Vop.ι ≫ w)) ≅
        yoneda.obj (pullback z Vop.ι)),
      ePull.hom ≫ yoneda.map (pullback.snd z Vop.ι) =
        pullback.snd R0.toBase (yoneda.map (Vop.ι ≫ w)) ∧
      ePull.inv ≫ pullback.fst R0.toBase (yoneda.map (Vop.ι ≫ w)) =
        yoneda.map (pullback.fst z Vop.ι) ≫ b := by
  classical
  let w_k : Vop.toScheme ⟶ U := Vop.ι ≫ w
  let Y := pullback z Vop.ι
  let bW : yoneda.obj Y ⟶ R0.space := yoneda.map (pullback.fst z Vop.ι) ≫ b
  have hS : IsPullback (yoneda.map (pullback.fst z Vop.ι))
      (yoneda.map (pullback.snd z Vop.ι)) (yoneda.map z) (yoneda.map Vop.ι) :=
    (IsPullback.of_hasPullback z Vop.ι).map yoneda
  have hbW : IsPullback bW (yoneda.map (pullback.snd z Vop.ι))
      R0.toBase (yoneda.map w_k) := by
    have h := hS.paste_horiz hb
    simpa [bW, w_k, yoneda.map_comp] using h
  let e : yoneda.obj Y ≅ pullback R0.toBase (yoneda.map w_k) :=
    IsLimit.conePointUniqueUpToIso hbW.isLimit
      (limit.isLimit (cospan R0.toBase (yoneda.map w_k)))
  have hfe : e.hom ≫ pullback.fst R0.toBase (yoneda.map w_k) = bW := by
    have h2 := IsLimit.conePointUniqueUpToIso_hom_comp hbW.isLimit
      (limit.isLimit (cospan R0.toBase (yoneda.map w_k))) WalkingCospan.left
    simp [e, h2]
  have hse : e.hom ≫ pullback.snd R0.toBase (yoneda.map w_k) =
      yoneda.map (pullback.snd z Vop.ι) := by
    have h2 := IsLimit.conePointUniqueUpToIso_hom_comp hbW.isLimit
      (limit.isLimit (cospan R0.toBase (yoneda.map w_k))) WalkingCospan.right
    simp [e, h2]
  let ePull : pullback R0.toBase (yoneda.map w_k) ≅ yoneda.obj Y := e.symm
  refine ⟨ePull, ?_, ?_⟩
  · rw [Iso.symm_hom]
    calc e.inv ≫ yoneda.map (pullback.snd z Vop.ι)
        = e.inv ≫ (e.hom ≫ pullback.snd R0.toBase (yoneda.map w_k)) := by rw [hse]
      _ = (e.inv ≫ e.hom) ≫ pullback.snd R0.toBase (yoneda.map w_k) :=
          (Category.assoc _ _ _).symm
      _ = pullback.snd R0.toBase (yoneda.map w_k) := by rw [Iso.inv_hom_id, Category.id_comp]
  · rw [Iso.symm_inv]
    simpa [bW] using hfe

private lemma ofPresheafMap_isEquivalence_of_iso' {P Q : SchemePresheaf.{0}} (e : P ≅ Q)
    (b : Scheme.{0}ᵒᵖ) :
    ((Pseudofunctor.ofPresheafMap.{1} e.hom).app ⟨b⟩).toFunctor.IsEquivalence := by
  refine { faithful := ⟨fun _ ↦ Subsingleton.elim _ _⟩
           full := ⟨fun {x y} f ↦ ?_⟩
           essSurj := ⟨fun y ↦ ?_⟩ }
  · obtain ⟨⟨x⟩⟩ := x
    obtain ⟨⟨y⟩⟩ := y
    have hxy : e.hom.app b x = e.hom.app b y := Discrete.eq_of_hom f
    have heq : x = y := by
      calc x = (e.hom.app b ≫ e.inv.app b) x := by rw [e.hom_inv_id_app]; rfl
        _ = (e.hom.app b ≫ e.inv.app b) y := congrArg (e.inv.app b) hxy
        _ = y := by rw [e.hom_inv_id_app]; rfl
    subst heq
    exact ⟨𝟙 _, Subsingleton.elim _ _⟩
  · obtain ⟨⟨y⟩⟩ := y
    refine ⟨⟨⟨e.inv.app b y⟩⟩, ⟨eqToIso ?_⟩⟩
    change ULift.up (Discrete.mk ((e.inv.app b ≫ e.hom.app b) y)) = ULift.up (Discrete.mk y)
    rw [e.inv_hom_id_app]; rfl

private noncomputable def spaceRepOfSpaceIso' {F G : SchPseudofunctor.{0}} {f : F.StrongTrans G}
    {T : Scheme.{0}} {t : (schemeStack T).toSchPseudofunctor.StrongTrans G} (R : SpaceRep f t)
    {P : SchemePresheaf.{0}} (hP : IsAlgebraicSpace P) (e : P ≅ R.space) : SpaceRep f t where
  space := P
  isAlgebraicSpace := hP
  equiv b := ((Pseudofunctor.ofPresheafMap.{1} e.hom).app ⟨b⟩).toFunctor ⋙ R.equiv b
  isEquivalence b := by
    haveI : ((Pseudofunctor.ofPresheafMap.{1} e.hom).app ⟨b⟩).toFunctor.IsEquivalence :=
      ofPresheafMap_isEquivalence_of_iso' e b
    haveI := R.isEquivalence b
    infer_instance
  naturality {b b'} u :=
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight
        (Cat.Hom.toNatIso ((Pseudofunctor.ofPresheafMap.{1} e.hom).naturality u.toLoc))
        (R.equiv b') ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (R.naturality u) ≪≫
      (Functor.associator _ _ _).symm

private theorem spaceRepOfSpaceIso'_bicat_hom_eq {F G : SchPseudofunctor.{0}} {f : F.StrongTrans G}
    {T : Scheme.{0}} {t : (schemeStack T).toSchPseudofunctor.StrongTrans G} (R : SpaceRep f t)
    {P : SchemePresheaf.{0}} (hP : IsAlgebraicSpace P) (e : P ≅ R.space) :
    (spaceRepOfSpaceIso' R hP e).bicategoricalEquivalence.hom =
      (HodgeAtoms.Stack.ofPresheafHom e.hom).vcomp R.bicategoricalEquivalence.hom := by
  classical
  apply _root_.HodgeAtoms.cat_strongTrans_ext
  · intro V; rfl
  · intros; rfl

/-- Over an open `Vop` of a chart of the base, the family is represented by the scheme
`pullback z Vop.ι`: it is an étale chart of the source carrying a cartesian section pair, and its
map to the source is the one through the representation of the atlas. -/
theorem exists_chartMap_cartesianPair {C M : StackOver.{0} ℂₛ} (π : StackOver.Hom C M)
    (hC : IsDeligneMumford C.X) (hM : IsDeligneMumford M.X)
    {U : Scheme.{0}} {p : StackInGroupoids.Hom (schemeStack U) M.X}
    (R0 : SpaceRep π.left p)
    {X0 : Scheme.{0}} (w : X0 ⟶ U) {Z : Scheme.{0}} (z : Z ⟶ X0)
    (b : yoneda.obj Z ⟶ R0.space)
    (hb : IsPullback b (yoneda.map z) R0.toBase (yoneda.map w))
    (Vop : X0.Opens) :
    let w_k : Vop.toScheme ⟶ U := Vop.ι ≫ w
    let t : StackInGroupoids.Hom (schemeStack Vop.toScheme) M.X :=
      (HodgeAtoms.schemeStackMap w_k).vcomp p
    ∀ (ht : IsRepresentableWith (HoldsViaSome @Etale) t),
    let Y := pullback z Vop.ι
    ∃ (vY : (schemeStack Y).toSchPseudofunctor ⟶ C.X.toSchPseudofunctor)
      (hvY : IsRepresentableWith (HoldsViaSome @Etale) vY)
      (sY : (sectionPairPresheaf π.left
        ⟨AlgSpace.ofScheme.obj Vop.toScheme, t, ht⟩ hM hC).obj
        (op ⟨AlgSpace.ofScheme.obj Y, vY, hvY⟩)),
      (∀ W' : AlgebraicSpaceEtaleObject C.X.toSchPseudofunctor,
          Function.Bijective
            (fun a : W' ⟶ ⟨AlgSpace.ofScheme.obj Y, vY, hvY⟩ =>
              (sectionPairPresheaf π.left
                ⟨AlgSpace.ofScheme.obj Vop.toScheme, t, ht⟩ hM hC).map a.op sY)) ∧
      sY.1 = AlgSpace.ofScheme.map (pullback.snd z Vop.ι) ∧
      Nonempty (vY ≅
        (HodgeAtoms.schemeStackMap (pullback.fst z Vop.ι)) ≫
          ((HodgeAtoms.Stack.ofPresheafHom b) ≫
            (R0.bicategoricalEquivalence.hom ≫
              (TauCeti.Stack.twoFiberProduct.fst.{1, 0} π.left p)))) := by
  intro w_k t ht
  classical
  obtain ⟨Rc, eRc, heRc, hfRc, hnatRc⟩ :=
    spaceRep_comp_schemeStackMap_fst π.left p R0 w_k
  obtain ⟨ePull, hePull_snd, hePull_fst⟩ :=
    pullback_iso_probe (p := p) π R0 w z b hb Vop
  let Y := pullback z Vop.ι
  let e : Rc.space ≅ yoneda.obj Y := eRc ≪≫ ePull
  let R' : SpaceRep π.left t :=
    spaceRepOfSpaceIso' Rc (IsAlgebraicSpace.yoneda_obj Y) e.symm
  have hR'toBase : R'.toBase = yoneda.map (pullback.snd z Vop.ι) := by
    ext B q
    change (e.symm.hom ≫ Rc.toBase).app B q = (yoneda.map (pullback.snd z Vop.ι)).app B q
    rw [← heRc]
    change ((ePull.inv ≫ eRc.inv) ≫ (eRc.hom ≫ pullback.snd R0.toBase (yoneda.map w_k))).app B q =
      (yoneda.map (pullback.snd z Vop.ι)).app B q
    have h1 : (ePull.inv ≫ eRc.inv) ≫ (eRc.hom ≫ pullback.snd R0.toBase (yoneda.map w_k)) =
        ePull.inv ≫ pullback.snd R0.toBase (yoneda.map w_k) := by
      simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id,
        Category.id_comp]
    rw [h1]
    have h2 : ePull.inv ≫ pullback.snd R0.toBase (yoneda.map w_k) =
        yoneda.map (pullback.snd z Vop.ι) := by
      have := congrArg (fun z => ePull.inv ≫ z) hePull_snd
      simpa [Iso.inv_hom_id_assoc] using this.symm
    rw [h2]
  let vY : (schemeStack Y).toSchPseudofunctor ⟶ C.X.toSchPseudofunctor :=
    (spaceRepOfSpaceIso' Rc (IsAlgebraicSpace.yoneda_obj Y) e.symm).bicategoricalEquivalence.hom ≫
      (TauCeti.Stack.twoFiberProduct.fst.{1, 0} π.left t)
  have hvY : IsRepresentableWith (HoldsViaSome @Etale) vY :=
    R'.firstProjection_isRepresentableWith C.X.isGroupoid ht
  let Uobj : AlgebraicSpaceEtaleObject C.X.toSchPseudofunctor :=
    ⟨AlgSpace.ofScheme.obj Y, vY, hvY⟩
  let Vobj : AlgebraicSpaceEtaleObject M.X.toSchPseudofunctor :=
    ⟨AlgSpace.ofScheme.obj Vop.toScheme, t, ht⟩
  obtain ⟨hvY', cY, hcartY⟩ :=
    stackProperDirectImageSpaceRepChartPair_projection hC hM π.left t ht R'
  let sY : (sectionPairPresheaf π.left Vobj hM hC).obj (op Uobj) :=
    ⟨ObjectProperty.homMk R'.toBase, cY⟩
  refine ⟨vY, hvY, sY, ?_, ?_, ?_⟩
  · intro W'
    exact hcartY W'
  · -- identify the first component of the section pair
    calc
      sY.1 = ObjectProperty.homMk R'.toBase := rfl
      _ = ObjectProperty.homMk (AlgSpace.ofScheme.map (pullback.snd z Vop.ι)).hom := by
            rw [AlgSpace.ofScheme_map_hom, hR'toBase]
      _ = AlgSpace.ofScheme.map (pullback.snd z Vop.ι) :=
            CategoryTheory.ObjectProperty.homMk_eta _
  · -- compare vY with the explicit chart map
    have hR'hom := spaceRepOfSpaceIso'_bicat_hom_eq Rc (IsAlgebraicSpace.yoneda_obj Y) e.symm
    have hvY_eq : vY =
        (HodgeAtoms.Stack.ofPresheafHom e.symm.hom) ≫
          ((Rc.bicategoricalEquivalence.hom) ≫
            (TauCeti.Stack.twoFiberProduct.fst.{1, 0} π.left t)) := by
      change ((spaceRepOfSpaceIso' Rc (IsAlgebraicSpace.yoneda_obj Y) e.symm).bicategoricalEquivalence.hom) ≫
          (TauCeti.Stack.twoFiberProduct.fst.{1, 0} π.left t) = _
      rw [hR'hom]
      exact HodgeAtoms.Stack.strongTrans_vcomp_assoc (𝔅 := LocallyDiscrete Scheme.{0}ᵒᵖ) _ _ _
    obtain ⟨eProj⟩ := firstProjection_pullback_iso π.left p R0 w_k Rc eRc hfRc hnatRc
    let fst0 := pullback.fst R0.toBase (yoneda.map w_k)
    let fstY := pullback.fst z Vop.ι
    let R0rest := R0.bicategoricalEquivalence.hom ≫
      (TauCeti.Stack.twoFiberProduct.fst.{1, 0} π.left p)
    let Rest := (HodgeAtoms.Stack.ofPresheafHom fst0) ≫ R0rest
    let rW : (schemeStack Y).toSchPseudofunctor ⟶ C.X.toSchPseudofunctor :=
      (HodgeAtoms.schemeStackMap fstY) ≫
        ((HodgeAtoms.Stack.ofPresheafHom b) ≫ R0rest)
    -- Step 1: undo the transport from `Rc` to `R'`.
    have step1 : vY ≅
        (HodgeAtoms.Stack.ofPresheafHom e.symm.hom) ≫
          ((HodgeAtoms.Stack.ofPresheafHom eRc.hom) ≫ Rest) := by
      refine eqToIso hvY_eq ≪≫ ?_
      exact Bicategory.whiskerLeftIso
        (HodgeAtoms.Stack.ofPresheafHom e.symm.hom) eProj.symm
    -- Step 2: combine `e.symm.hom ≫ eRc.hom ≫ fst0` into one presheaf map.
    have hpres : (e.symm.hom ≫ eRc.hom) ≫ fst0 = yoneda.map fstY ≫ b := by
      classical
      let D := pullback.fst R0.toBase (yoneda.map (Vop.ι ≫ w))
      change (((ePull.inv ≫ eRc.inv) ≫ eRc.hom) ≫ D) =
        yoneda.map (pullback.fst z Vop.ι) ≫ b
      calc
        (((ePull.inv ≫ eRc.inv) ≫ eRc.hom) ≫ D)
            = (ePull.inv ≫ (eRc.inv ≫ eRc.hom)) ≫ D :=
              congrArg (fun f => f ≫ D) (Category.assoc ePull.inv eRc.inv eRc.hom)
        _ = (ePull.inv ≫ 𝟙 (pullback R0.toBase (yoneda.map w_k))) ≫ D :=
              congrArg (fun f => f ≫ D)
                (congrArg (fun f => ePull.inv ≫ f) eRc.inv_hom_id)
        _ = ePull.inv ≫ D :=
              congrArg (fun f => f ≫ D) (Category.comp_id ePull.inv)
        _ = yoneda.map (pullback.fst z Vop.ι) ≫ b := hePull_fst
    have hcombine : (HodgeAtoms.Stack.ofPresheafHom e.symm.hom) ≫
          ((HodgeAtoms.Stack.ofPresheafHom eRc.hom) ≫ Rest) ≅
        (((HodgeAtoms.Stack.ofPresheafHom e.symm.hom) ≫
          (HodgeAtoms.Stack.ofPresheafHom eRc.hom)) ≫ Rest) :=
      eqToIso (HodgeAtoms.Stack.strongTrans_vcomp_assoc (𝔅 := LocallyDiscrete Scheme.{0}ᵒᵖ) _ _ _).symm
    have hsplit : ((HodgeAtoms.Stack.ofPresheafHom e.symm.hom) ≫
        (HodgeAtoms.Stack.ofPresheafHom eRc.hom)) ≅
        HodgeAtoms.Stack.ofPresheafHom (e.symm.hom ≫ eRc.hom) :=
      (Pseudofunctor.ofPresheafMapComp e.symm.hom eRc.hom).symm
    have hstep2a : ((HodgeAtoms.Stack.ofPresheafHom e.symm.hom) ≫
          (HodgeAtoms.Stack.ofPresheafHom eRc.hom)) ≫ Rest ≅
        (HodgeAtoms.Stack.ofPresheafHom (e.symm.hom ≫ eRc.hom)) ≫ Rest :=
      Bicategory.whiskerRightIso hsplit Rest
    have hassocRest : (HodgeAtoms.Stack.ofPresheafHom (e.symm.hom ≫ eRc.hom)) ≫ Rest =
        ((HodgeAtoms.Stack.ofPresheafHom (e.symm.hom ≫ eRc.hom)) ≫
          (HodgeAtoms.Stack.ofPresheafHom fst0)) ≫ R0rest := by
      change (HodgeAtoms.Stack.ofPresheafHom (e.symm.hom ≫ eRc.hom)) ≫
          ((HodgeAtoms.Stack.ofPresheafHom fst0) ≫ R0rest) = _
      exact (HodgeAtoms.Stack.strongTrans_vcomp_assoc (𝔅 := LocallyDiscrete Scheme.{0}ᵒᵖ) _ _ _).symm
    have hproj : ((HodgeAtoms.Stack.ofPresheafHom (e.symm.hom ≫ eRc.hom)) ≫
          (HodgeAtoms.Stack.ofPresheafHom fst0)) ≅
        ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map fstY)) ≫
          (HodgeAtoms.Stack.ofPresheafHom b)) :=
      Pseudofunctor.ofPresheafMapCompIsoOfEq hpres
    have hstep2b : ((HodgeAtoms.Stack.ofPresheafHom (e.symm.hom ≫ eRc.hom)) ≫
          (HodgeAtoms.Stack.ofPresheafHom fst0)) ≫ R0rest ≅
        rW := by
      refine Bicategory.whiskerRightIso hproj R0rest ≪≫ ?_
      exact eqToIso (HodgeAtoms.Stack.strongTrans_vcomp_assoc
        (𝔅 := LocallyDiscrete Scheme.{0}ᵒᵖ)
        (HodgeAtoms.schemeStackMap fstY) (HodgeAtoms.Stack.ofPresheafHom b) R0rest)
    refine ⟨step1 ≪≫ hcombine ≪≫ hstep2a ≪≫ eqToIso hassocRest ≪≫ hstep2b⟩



theorem chartPushforwardAt
    {C M : StackOver.{0} ℂₛ} (π : StackOver.Hom C M)
    (hC : IsDeligneMumford C.X) (hM : IsDeligneMumford M.X)
    (hFibre : ∀ (k : Type) [Field k] [IsAlgClosed k]
      (s : StackInGroupoids.Hom (schemeStack (Spec (.of k))) M.X),
      ∃ (R : SpaceRep π.left s) (D : Scheme.{0}) (d : D ⟶ Spec (.of k))
        (e : R.space ≅ yoneda.obj D),
        e.hom ≫ yoneda.map d = R.toBase ∧ IsProper d ∧ topologicalKrullDim D ≤ 1 ∧
          IsZero ((Scheme.Modules.cohomologyFunctor D 1).obj (SheafOfModules.unit D.ringCatSheaf)))
    {U : Scheme.{0}} {p : StackInGroupoids.Hom (schemeStack U) M.X}
    (hpEt : IsRepresentableWith (HoldsViaSome @Etale) p)
    (R0 : SpaceRep π.left p)
    {X0 : Scheme.{0}} (w : X0 ⟶ U) {Z : Scheme.{0}} (z : Z ⟶ X0)
    (b : yoneda.obj Z ⟶ R0.space)
    (hb : IsPullback b (yoneda.map z) R0.toBase (yoneda.map w))
    (hzProper : IsProper z) (hzFlat : Flat z) (hzLFP : LocallyOfFinitePresentation z)
    (F : ModEt[C.X]) (hFfin : SheafOfModules.isFiniteLocallyFree (Oet[C.X]) F)
    (hFV : StackFibreAcyclic π hC hM F)
    (Vop : X0.affineOpens)
    (ht : IsRepresentableWith (HoldsViaSome @Etale)
        ((HodgeAtoms.schemeStackMap (Vop.1.ι ≫ w)).vcomp p)) :
    let Vobj : AlgebraicSpaceEtaleObject M.X.toSchPseudofunctor :=
      ⟨AlgSpace.ofScheme.obj Vop.1.toScheme,
        (HodgeAtoms.schemeStackMap (Vop.1.ι ≫ w)).vcomp p, ht⟩
    let φ := inducedEtaleRingedToposMorphism π.left hM hC
    (∀ q : ℤ, q ≠ 0 → Limits.IsZero
      (((HomologicalComplexUpToQuasiIso.homologyFunctor (ModEt[M.X]) (ComplexShape.up ℤ) q).obj
        ((unboundedTotalDirectImage φ).obj ((single₀[C.X]).obj F))).over Vobj)) ∧
    SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing (ofAlgSpace Vobj.V).toSchPseudofunctor))
      ((normalChartSliceModules hM Vobj).obj
        (((HomologicalComplexUpToQuasiIso.homologyFunctor (ModEt[M.X]) (ComplexShape.up ℤ) 0).obj
          ((unboundedTotalDirectImage φ).obj ((single₀[C.X]).obj F))).over Vobj)) := by
  classical
  let w_k : Vop.1.toScheme ⟶ U := Vop.1.ι ≫ w
  let t : (schemeStack Vop.1.toScheme).toSchPseudofunctor ⟶ M.X.toSchPseudofunctor :=
    (HodgeAtoms.schemeStackMap w_k).vcomp p
  let Vobj : AlgebraicSpaceEtaleObject M.X.toSchPseudofunctor :=
    ⟨AlgSpace.ofScheme.obj Vop.1.toScheme, t, ht⟩
  let Y : Scheme.{0} := pullback z Vop.1.ι
  let fY : Y ⟶ Vop.1.toScheme := pullback.snd z Vop.1.ι
  let rW : (schemeStack Y).toSchPseudofunctor ⟶ C.X.toSchPseudofunctor :=
    (HodgeAtoms.schemeStackMap (pullback.fst z Vop.1.ι)) ≫
      ((HodgeAtoms.Stack.ofPresheafHom b) ≫
        (R0.bicategoricalEquivalence.hom ≫
          (TauCeti.Stack.twoFiberProduct.fst.{1, 0} π.left p)))
  obtain ⟨vY, hvY, sY, hcartY, hφY, hIsoVY⟩ :=
    exists_chartMap_cartesianPair π hC hM R0 w z b hb Vop.1 ht
  let eMod : vY ≅ rW := Classical.choice hIsoVY
  have hvW : IsRepresentableWith (HoldsViaSome @Etale) rW :=
    isRepresentableWith_of_iso eMod hvY
  let UobjY : AlgebraicSpaceEtaleObject C.X.toSchPseudofunctor :=
    ⟨AlgSpace.ofScheme.obj Y, vY, hvY⟩
  let UobjW : AlgebraicSpaceEtaleObject C.X.toSchPseudofunctor :=
    ⟨AlgSpace.ofScheme.obj Y, rW, hvW⟩
  let idY : AlgSpace.ofScheme.obj Y ⟶ AlgSpace.ofScheme.obj Y :=
    AlgSpace.ofScheme.map (𝟙 Y)
  have hidY : idY.hom = 𝟙 (yoneda.obj Y) := by
    change yoneda.map (𝟙 Y) = 𝟙 (yoneda.obj Y)
    simp
  have hOfId :
      HodgeAtoms.Stack.ofPresheafHom idY.hom ≅
        Pseudofunctor.StrongTrans.id (schemeStack Y).toSchPseudofunctor := by
    rw [hidY]
    exact Pseudofunctor.ofPresheafMapId (yoneda.obj Y)
  have rwIso :
      (HodgeAtoms.Stack.ofPresheafHom idY.hom) ≫ rW ≅ rW :=
    Bicategory.whiskerRightIso hOfId rW ≪≫ Bicategory.leftUnitor rW
  let jIso : vY ≅
      HodgeAtoms.Stack.ofPresheafHom idY.hom ≫ rW :=
    eMod ≪≫ rwIso.symm
  let j : UobjY ⟶ UobjW :=
    ⟨idY, jIso⟩
  haveI : IsIso j := etaleSiteHom_isIso_of_underlying_isIso j
  let eSite : UobjY ≅ UobjW := asIso j
  have hidY_one : idY = 𝟙 (AlgSpace.ofScheme.obj Y) := by simp [idY]
  have hInvPhi : eSite.inv.φ = idY := by
    have h := congrArg EtaleSiteHom.φ eSite.inv_hom_id
    rw [EtaleSiteHom.comp_φ] at h
    change eSite.inv.φ ≫ eSite.hom.φ = 𝟙 (AlgSpace.ofScheme.obj Y) at h
    have hhomφ : eSite.hom.φ = idY := rfl
    rw [hhomφ] at h
    rw [hidY_one] at h
    rw [Category.comp_id] at h
    rw [hidY_one]
    exact h
  let sW : (sectionPairPresheaf π.left Vobj hM hC).obj (op UobjW) :=
    (sectionPairPresheaf π.left Vobj hM hC).map eSite.inv.op sY
  have hsW_fst : sW.1 = AlgSpace.ofScheme.map fY := by
    have hmap := HodgeAtoms.Stack.sectionPairPresheaf_map_fst (f := eSite.inv) (s := sY)
    calc
      sW.1 = eSite.inv.φ ≫ sY.1 := hmap
      _ = idY ≫ AlgSpace.ofScheme.map fY := by rw [hInvPhi, hφY]
      _ = AlgSpace.ofScheme.map fY := by simp [idY]
  have hγmap : HodgeAtoms.Stack.algebraicSpaceStackMap sW.1 = HodgeAtoms.schemeStackMap fY := by
    change Pseudofunctor.ofPresheafMap sW.1.hom =
      Pseudofunctor.ofPresheafMap (yoneda.map fY)
    rw [hsW_fst, AlgSpace.ofScheme_map_hom]
  have hcartW : ∀ W' : AlgebraicSpaceEtaleObject C.X.toSchPseudofunctor,
      Function.Bijective
        (fun a : W' ⟶ UobjW =>
          (sectionPairPresheaf π.left Vobj hM hC).map a.op sW) := by
    intro W'
    have hpost : Function.Bijective (fun a : W' ⟶ UobjW => a ≫ eSite.inv) := by
      constructor
      · intro a b h
        have h2 := congrArg (fun f => f ≫ eSite.hom) h
        simpa [Category.assoc, eSite.inv_hom_id, Category.comp_id] using h2
      · intro b
        refine ⟨b ≫ eSite.hom, ?_⟩
        simp [Category.assoc, eSite.hom_inv_id, Category.comp_id]
    have hfun : (fun a : W' ⟶ UobjW =>
          (sectionPairPresheaf π.left Vobj hM hC).map a.op sW) =
        (fun b : W' ⟶ UobjY =>
          (sectionPairPresheaf π.left Vobj hM hC).map b.op sY) ∘
        (fun a : W' ⟶ UobjW => a ≫ eSite.inv) := by
      funext a
      change (sectionPairPresheaf π.left Vobj hM hC).map a.op
          ((sectionPairPresheaf π.left Vobj hM hC).map eSite.inv.op sY) =
        (sectionPairPresheaf π.left Vobj hM hC).map (a ≫ eSite.inv).op sY
      have hcomp_op : eSite.inv.op ≫ a.op = (a ≫ eSite.inv).op := rfl
      rw [← hcomp_op]
      exact (congrArg (fun g => g sY)
        (CategoryTheory.Functor.map_comp (sectionPairPresheaf π.left Vobj hM hC)
          eSite.inv.op a.op)).symm
    rw [hfun]
    exact (hcartY W').comp hpost
  obtain ⟨E, hEfin, ⟨eE⟩, hEvan⟩ :=
    chartFibreVanishing π hC hM hFibre R0 w z b hb hzProper F hFfin hFV Vop.1
  haveI hzP : IsProper z := hzProper
  haveI hzF : Flat z := hzFlat
  haveI hzL : LocallyOfFinitePresentation z := hzLFP
  haveI hfP : IsProper fY := inferInstance
  haveI hfF : Flat fY := inferInstance
  haveI hfL : LocallyOfFinitePresentation fY := inferInstance
  haveI hWaff : IsAffine Vop.1.toScheme := Vop.2
  haveI : CompactSpace Vop.1.toScheme := inferInstance
  haveI : QuasiSeparatedSpace Vop.1.toScheme := inferInstance
  haveI : CompactSpace Y := Stacks.AlgebraicGeometry.compactSpace_of_isProper fY
  haveI : QuasiSeparatedSpace Y := Stacks.AlgebraicGeometry.quasiSeparatedSpace_of_isProper fY
  obtain ⟨eScheme⟩ :=
    etaleSchemeDerivedPushforward_concentrated fY E hEfin hEvan
  have hPushFin : Scheme.Modules.isFiniteLocallyFree Vop.1.toScheme
      ((Scheme.Modules.pushforward fY).obj E) :=
    (HodgeAtoms.acyclicPushforwardBaseChange fY E hEfin hEvan).1
  have hPushFinZL : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (ZL[Vop.1.toScheme]))
      ((nativeZariskiModuleLift Vop.1.toScheme).obj
        ((Scheme.Modules.pushforward fY).obj E)) :=
    nativeZariskiModuleLift_isFiniteLocallyFree _ hPushFin
  have hTargetFin : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (RingEt[schemeStack Vop.1.toScheme]))
      ((Sheaf.modulePullback (ZL[Vop.1.toScheme])
        (RingEt[schemeStack Vop.1.toScheme])
        (etaleZariskiRingedToposMorphism Vop.1.toScheme)).obj
        ((nativeZariskiModuleLift Vop.1.toScheme).obj
          ((Scheme.Modules.pushforward fY).obj E))) :=
    chartModulePullbackFiniteLocallyFree _ _ _ hPushFinZL
  let M0 := (single₀[C.X]).obj F
  obtain ⟨M', hHc, hHpush⟩ :=
    derivedChartHomology π.left hM hC Vobj UobjW sW hcartW M0
  have hM'zero : ∀ j : ℤ, j ≠ 0 →
      Limits.IsZero ((DerivedCategory.homologyFunctor (ModEt[schemeStack Y]) j).obj M') := by
    intro j hj
    obtain ⟨eHj⟩ := hHc j
    have hM0j : Limits.IsZero
        ((HomologicalComplexUpToQuasiIso.homologyFunctor (ModEt[C.X])
          (ComplexShape.up ℤ) j).obj M0) :=
      Stacks.AlgebraicGeometry.Scheme.Modules.isZero_homologyFunctor_singleFunctor_obj
        (C := ModEt[C.X]) F (i := 0) (j := j) hj
    let Fover := SheafOfModules.overFunctor (ringCatSheaf (RingEt[C.X])) UobjW
    haveI : Fover.Additive :=
      preservesFiniteColimits_le_additiveFunctor _ _ _ (sliceModuleRestriction_exact _ UobjW).1.2
    haveI : Fover.PreservesZeroMorphisms := Functor.preservesZeroMorphisms_of_additive _
    have hOverZero : Limits.IsZero
        (((HomologicalComplexUpToQuasiIso.homologyFunctor (ModEt[C.X])
          (ComplexShape.up ℤ) j).obj M0).over UobjW) :=
      Fover.map_isZero hM0j
    let Fnorm := normalChartSliceModules hC UobjW
    haveI : Fnorm.IsEquivalence := normalChartSliceModules_isEquivalence_general hC UobjW
    haveI : Fnorm.Additive :=
      preservesFiniteColimits_le_additiveFunctor _ _ _ inferInstance
    haveI : Fnorm.PreservesZeroMorphisms := Functor.preservesZeroMorphisms_of_additive _
    have hNormalZero : Limits.IsZero
        (Fnorm.obj (((HomologicalComplexUpToQuasiIso.homologyFunctor (ModEt[C.X])
          (ComplexShape.up ℤ) j).obj M0).over UobjW)) :=
      Fnorm.map_isZero hOverZero
    exact eHj.isZero_iff.mpr hNormalZero
  let h0M0iso :
      (HomologicalComplexUpToQuasiIso.homologyFunctor (ModEt[C.X])
        (ComplexShape.up ℤ) 0).obj M0 ≅ F :=
    (DerivedCategory.singleFunctorCompHomologyFunctorIso (ModEt[C.X]) 0).app F
  let FoverC := SheafOfModules.overFunctor (ringCatSheaf (RingEt[C.X])) UobjW
  let h0over := FoverC.mapIso h0M0iso
  let hNorm0 := (normalChartSliceModules hC UobjW).mapIso h0over
  obtain ⟨eHc0⟩ := hHc 0
  let eH0Norm : (DerivedCategory.homologyFunctor (ModEt[schemeStack Y]) 0).obj M' ≅
      (normalChartSliceModules hC UobjW).obj (F.over UobjW) :=
    eHc0 ≪≫ hNorm0
  obtain ⟨eChart⟩ :=
    HodgeAtoms.etaleSchemeChartPullbackSliceIsoGeneral hC rW hvW
  let eChartF :
      (Sheaf.modulePullback (RingEt[C.X]) (RingEt[schemeStack Y])
        (inducedEtaleRingedToposMorphism rW hC
          (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Y)))).obj F ≅
      (normalChartSliceModules hC UobjW).obj (F.over UobjW) :=
    eChart.app F
  let eH0E : (DerivedCategory.homologyFunctor (ModEt[schemeStack Y]) 0).obj M' ≅
      (Sheaf.modulePullback (ZL[Y]) (RingEt[schemeStack Y])
        (etaleZariskiRingedToposMorphism Y)).obj ((nativeZariskiModuleLift Y).obj E) :=
    eH0Norm ≪≫ eChartF.symm ≪≫ eE.symm
  obtain ⟨eM'single⟩ :=
    Stacks.DerivedCategory.nonempty_iso_singleFunctor_homologyFunctor_of_isZero M' 0 hM'zero
  let LεYmod :=
    (Sheaf.modulePullback (ZL[Y]) (RingEt[schemeStack Y])
      (etaleZariskiRingedToposMorphism Y)).obj ((nativeZariskiModuleLift Y).obj E)
  let eM'toSingle : M' ≅ (single₀[schemeStack Y]).obj LεYmod :=
    eM'single ≪≫ ((DerivedCategory.singleFunctor (ModEt[schemeStack Y]) 0).mapIso eH0E)
  have hExactY := nativeZariskiModuleLift_exact Y
  let FY := nativeZariskiModuleLift Y
  letI : FY.Additive := hExactY.1
  letI : PreservesFiniteLimits FY := hExactY.2.1
  letI : PreservesFiniteColimits FY := hExactY.2.2
  let εY := etaleZariskiRingedToposMorphism Y
  let hY1 : HasDerivedCategory.{1} (ModEt[schemeStack Y]) :=
    smallEtaleHasDerivedCategory (schemeStack Y)
  letI : HasDerivedCategory.{1} (ModEt[schemeStack Y]) := hY1
  let singleY1 := @DerivedCategory.singleFunctor (ModEt[schemeStack Y]) _ _ hY1 0
  let LεY := ringedToposTotalLeftPullback (ZL[Y]) (RingEt[schemeStack Y]) εY
  let Nc := LεY.obj ((nativeZariskiDerivedLift Y).obj
    ((DerivedCategory.singleFunctor Y.Modules 0).obj E))
  let eLiftSingle : (nativeZariskiDerivedLift Y).obj
        ((DerivedCategory.singleFunctor Y.Modules 0).obj E) ≅
      (DerivedCategory.singleFunctor
        (SheafOfModules.{1} (ringCatSheaf (ZL[Y]))) 0).obj (FY.obj E) :=
    (Functor.mapDerivedCategorySingleFunctor FY 0).app E
  have hFYfin : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (ZL[Y])) (FY.obj E) :=
    nativeZariskiModuleLift_isFiniteLocallyFree E hEfin
  have hSingleY : IsIso (ringedToposSinglePullbackComparison εY 0 (FY.obj E)) :=
    singlePullbackIsIsoOfFiniteLocallyFree (ZL[Y]) (RingEt[schemeStack Y]) εY
      (FY.obj E) hFYfin
  letI : IsIso (ringedToposSinglePullbackComparison εY 0 (FY.obj E)) := hSingleY
  let eSingle := asIso (ringedToposSinglePullbackComparison εY 0 (FY.obj E))
  let eNcSingle := LεY.mapIso eLiftSingle ≪≫ eSingle
  let W := Vop.1.toScheme
  let hW1 : HasDerivedCategory.{1} (ModEt[schemeStack W]) :=
    smallEtaleHasDerivedCategory (schemeStack W)
  let jY2 : HasDerivedCategory.{2} (ModEt[schemeStack Y]) := HasDerivedCategory.standard _
  let CatW := SheafOfModules.{1}
    (ringCatSheaf (structureSheafCommRing (ofAlgSpace Vobj.V).toSchPseudofunctor))
  letI jW2 : HasDerivedCategory.{2} CatW := HasDerivedCategory.standard _
  letI jW2sch : HasDerivedCategory.{2} (ModEt[schemeStack W]) :=
    HasDerivedCategory.standard _
  letI catY2 : Category.{2,2} (DerivedCategory (ModEt[schemeStack Y])) :=
    @instCategoryDerivedCategory _ _ _ jY2
  letI catW2 : Category.{2,2} (DerivedCategory (ModEt[schemeStack W])) :=
    @instCategoryDerivedCategory _ _ _ jW2sch
  let Tmod :=
    (Sheaf.modulePullback (ZL[W]) (RingEt[schemeStack W])
      (etaleZariskiRingedToposMorphism W)).obj
      ((nativeZariskiModuleLift W).obj ((Scheme.Modules.pushforward fY).obj E))
  have hTargetFin' :
      SheafOfModules.isFiniteLocallyFree (ringCatSheaf (RingEt[schemeStack W])) Tmod :=
    hTargetFin
  let φs := inducedEtaleRingedToposMorphism (HodgeAtoms.schemeStackMap fY)
    (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj W))
    (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj Y))
  let Rbig := @unboundedTotalDirectImage _ _ _ _ _ _ _ _ φs jY2 jW2 _
  let Rsmall :=
    @unboundedTotalDirectImage _ _ _ _ _ _ _ _ φs hY1 hW1 _
  let singleBigY := @DerivedCategory.singleFunctor (ModEt[schemeStack Y]) _ _ jY2 0
  let singleSmallY := @DerivedCategory.singleFunctor (ModEt[schemeStack Y]) _ _ hY1 0
  let singleSmallW := @DerivedCategory.singleFunctor (ModEt[schemeStack W]) _ _ hW1 0
  let Hstd := fun q : ℤ =>
    @DerivedCategory.homologyFunctor CatW _ _ jW2 q
  let Hsmall := fun q : ℤ =>
    @DerivedCategory.homologyFunctor (ModEt[schemeStack W]) _ _ hW1 q
  have eM'toBig : M' ≅ singleBigY.obj LεYmod := by
    change M' ≅ (DerivedCategory.singleFunctor (ModEt[schemeStack Y]) 0).obj LεYmod
    exact eM'toSingle
  have eNcSmall : Nc ≅ singleSmallY.obj LεYmod := by
    exact eNcSingle
  have eScheme' : Rsmall.obj Nc ≅ singleSmallW.obj Tmod := by
    exact eScheme
  have hBridge : ∀ q : ℤ, Nonempty
      ((Hstd q).obj (Rbig.obj (singleBigY.obj LεYmod)) ≅
        (Hsmall q).obj (Rsmall.obj (singleSmallY.obj LεYmod))) := by
    intro q
    let Xsingle : CochainComplex (ModEt[schemeStack Y]) ℤ :=
      (CochainComplex.singleFunctor (ModEt[schemeStack Y]) 0).obj LεYmod
    obtain ⟨e⟩ := HodgeAtoms.Stack.unboundedTotalDirectImage_homology_Q_obj_iso
      φs hY1 hW1 jY2 jW2 Xsingle q
    exact ⟨e⟩
  have hγeq :
      inducedEtaleRingedToposMorphism (HodgeAtoms.Stack.algebraicSpaceStackMap sW.1)
        (algebraicSpace_isDeligneMumford Vobj.V)
        (algebraicSpace_isDeligneMumford UobjW.V) = φs := by
    rw [hγmap]
  let φπ := inducedEtaleRingedToposMorphism π.left hM hC
  let Hmod := fun q : ℤ =>
    (HomologicalComplexUpToQuasiIso.homologyFunctor (ModEt[M.toOver.left])
      (ComplexShape.up ℤ) q).obj ((unboundedTotalDirectImage φπ).obj M0)
  have hNormToTarget : ∀ q : ℤ,
      (normalChartSliceModules hM Vobj).obj ((Hmod q).over Vobj) ≅
        (Hsmall q).obj (singleSmallW.obj Tmod) := by
    intro q
    let ePush := Classical.choice (hHpush q)
    have hMover : M.toOver.left = M.X := rfl
    have ePush' : (normalChartSliceModules hM Vobj).obj ((Hmod q).over Vobj) ≅
        (Hstd q).obj (Rbig.obj M') := by
      let ePush0 := ePush
      rw [hγeq] at ePush0
      simpa only [Hmod, Hstd, Rbig, φπ, CatW, jW2, jY2, Vobj] using ePush0
    have eBigH : (Hstd q).obj (Rbig.obj M') ≅
        (Hstd q).obj (Rbig.obj (singleBigY.obj LεYmod)) :=
      (Hstd q).mapIso (Rbig.mapIso eM'toBig)
    have eBridge := Classical.choice (hBridge q)
    have eW1 : (Hsmall q).obj (Rsmall.obj (singleSmallY.obj LεYmod)) ≅
        (Hsmall q).obj (singleSmallW.obj Tmod) :=
      (Hsmall q).mapIso (Rsmall.mapIso eNcSmall.symm ≪≫ eScheme')
    exact ePush' ≪≫ eBigH ≪≫ eBridge ≪≫ eW1
  have hNormZero : ∀ q : ℤ, q ≠ 0 → Limits.IsZero
      ((normalChartSliceModules hM Vobj).obj ((Hmod q).over Vobj)) := by
    intro q hq
    have hW1Z : Limits.IsZero ((Hsmall q).obj (singleSmallW.obj Tmod)) :=
      @Stacks.AlgebraicGeometry.Scheme.Modules.isZero_homologyFunctor_singleFunctor_obj
        (ModEt[schemeStack W]) _ _ hW1 Tmod (i := 0) (j := q) hq
    exact (hNormToTarget q).isZero_iff.mpr hW1Z
  have hPos : ∀ q : ℤ, q ≠ 0 → Limits.IsZero ((Hmod q).over Vobj) := by
    intro q hq
    have hZnorm := hNormZero q hq
    let Fnorm := normalChartSliceModules hM Vobj
    haveI : Fnorm.IsEquivalence := normalChartSliceModules_isEquivalence_general hM Vobj
    haveI : Fnorm.Additive :=
      preservesFiniteColimits_le_additiveFunctor _ _ _ inferInstance
    let Eeq := Fnorm.asEquivalence
    haveI : Eeq.functor.Additive := by
      dsimp [Eeq]
      infer_instance
    haveI : Eeq.inverse.Additive := Equivalence.inverse_additive Eeq
    haveI : Eeq.inverse.PreservesZeroMorphisms :=
      Functor.preservesZeroMorphisms_of_additive _
    have hZi : Limits.IsZero (Eeq.inverse.obj (Fnorm.obj ((Hmod q).over Vobj))) :=
      Eeq.inverse.map_isZero hZnorm
    have hIso : ((Hmod q).over Vobj) ≅
        Eeq.inverse.obj (Fnorm.obj ((Hmod q).over Vobj)) :=
      Eeq.unitIso.app _
    exact hIso.isZero_iff.mpr hZi
  have hFinNorm : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing (ofAlgSpace Vobj.V).toSchPseudofunctor))
      ((normalChartSliceModules hM Vobj).obj ((Hmod 0).over Vobj)) := by
    let eH0W : (Hsmall 0).obj (singleSmallW.obj Tmod) ≅ Tmod :=
      (@DerivedCategory.singleFunctorCompHomologyFunctorIso
        (ModEt[schemeStack W]) _ _ hW1 0).app Tmod
    have hSmallFin : SheafOfModules.isFiniteLocallyFree
        (ringCatSheaf (RingEt[schemeStack W]))
        ((Hsmall 0).obj (singleSmallW.obj Tmod)) :=
      ObjectProperty.prop_of_iso
        (P := SheafOfModules.isFiniteLocallyFree (ringCatSheaf (RingEt[schemeStack W])))
        eH0W.symm hTargetFin'
    have eHT : (normalChartSliceModules hM Vobj).obj ((Hmod 0).over Vobj) ≅ Tmod :=
      hNormToTarget 0 ≪≫ eH0W
    exact ObjectProperty.prop_of_iso
      (P := SheafOfModules.isFiniteLocallyFree
        (ringCatSheaf (structureSheafCommRing (ofAlgSpace Vobj.V).toSchPseudofunctor)))
      eHT.symm hTargetFin' 
  exact ⟨hPos, hFinNorm⟩

end HodgeAtoms.Stack
