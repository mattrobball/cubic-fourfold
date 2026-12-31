module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.pot_hasRanks_stabilization_partition.pot_piece_pullback_exact
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_cartesian_of_pointwise
public import HodgeAtoms.Nodes.Concepts.two_fibre_product_change_of_base_cartesian
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.etale_chart_hom_underlying_iso
public import StacksFrontier.AlgebraicGeometry.Morphisms.Birational.GenericStalkCriterion
public import StacksFrontier.AlgebraicGeometry.Spaces.RelativeProjPoint.ZariskiBaseChangeModule
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.FreeTrivialisationSections
public import StacksFrontier.AlgebraicGeometry.Crystalline.SheafComparison
public import StacksFrontier.AlgebraicGeometry.Spaces.ChartSchemeModuleSemilinear
public import StacksFrontier.AlgebraicGeometry.Stacks.RestrictionToAlgebraicSpaceFlat
public import StacksFrontier.CategoryTheory.Sites.CoproductUniversality
public import StacksFrontier.CategoryTheory.Sites.Cocontinuous.EmptyPresheaf
public import StacksFrontier.AlgebraicGeometry.Stacks.Quasicoherent.BigSiteColimits.FiniteDisjointSections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_sieve_mem_of_point_surj
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.geometric_morphism.api
public import HodgeAtoms.Nodes.def.stack_layer.points.basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.smooth_virtual_class.behrend_fantechi_open_restriction_datum.etale_postcomp_pullback_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.chart_section_pullback.laws
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.relative_cech_augmentation_pullback_face_cartesian.point_ext
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.affine_pullback_sections.direct_image_adjoint_evaluation
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.affine_pullback_sections.section_pair_evaluation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.direct_image_evaluation_linear
public import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.etale_test_pullback_initial_sections_restrict
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_fiber_degree_reduced_image_representable.representation_finite.representation_finite_transport.sup_fully_faithful
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.qc_uc
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.smoothRestrictionAutomorphismAux
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image_adjunction_public.moduleDirectImage_comp_underlying
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections.api

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A representable open immersion of stacks is étale. -/
theorem pot_piece_etale_of_isOpenImmersion {X Y : StackInGroupoids.{u}}
    (j : StackInGroupoids.Hom Y X)
    (hj : representableOpenImmersion X.toSchPseudofunctor Y.toSchPseudofunctor j) :
    IsRepresentableWith (HoldsViaSome @Etale) j :=
  isRepresentableWith_holdsViaSome_of_isRepresentableOpenImmersion
    (pot_piece_openImmersionPresentation _ hj) (fun _ _ => inferInstance)

/-- The postcomposition of an étale chart along a representable étale morphism, written
explicitly. -/
noncomputable def pot_piece_postcompChart
    {X Y : StackInGroupoids.{u}} (g : StackInGroupoids.Hom Y X)
    (hg : IsRepresentableWith (HoldsViaSome @Etale) g)
    (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) :
    AlgebraicSpaceEtaleObject X.toSchPseudofunctor :=
  ⟨U.V, U.v.vcomp g, compositionRepresentableEtale U.v g U.isEtale hg⟩

/-- The identity section pair at the postcomposition of a chart. -/
noncomputable def pot_piece_identitySectionPair
    {X Y : StackInGroupoids.{u}} (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (g : StackInGroupoids.Hom Y X) (hg : IsRepresentableWith (HoldsViaSome @Etale) g)
    (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) :
    (sectionPairPresheaf g (pot_piece_postcompChart g hg U) hX hY).obj (op U) :=
  ⟨𝟙 U.V, (EtaleSiteHom.iso (𝟙 (pot_piece_postcompChart g hg U))).symm⟩

set_option backward.isDefEq.respectTransparency false in
/-- The identity section pair at the postcomposition of a closed-substack inclusion is
cartesian. -/
theorem pot_piece_sectionPairId_cartesian
    {S : Scheme.{u}} {X : StackOver S} (hX : IsDeligneMumford X.X)
    (W : ClosedSubstack X.X) (hW : IsDeligneMumford (W.toStackOver X).X)
    (hg : IsRepresentableWith (HoldsViaSome @Etale) (W.inclusionOver X).left)
    (U : AlgebraicSpaceEtaleObject (W.toStackOver X).X.toSchPseudofunctor) :
    ∀ T : AlgebraicSpaceEtaleObject (W.toStackOver X).X.toSchPseudofunctor,
      Function.Bijective (fun a : T ⟶ U =>
        (sectionPairPresheaf (W.inclusionOver X).left
          (pot_piece_postcompChart (W.inclusionOver X).left hg U) hX hW).map a.op
          (pot_piece_identitySectionPair hX hW (W.inclusionOver X).left hg U)) := by
  intro T
  let g := (W.inclusionOver X).left
  let V := pot_piece_postcompChart g hg U
  let s := pot_piece_identitySectionPair hX hW g hg U
  change Function.Bijective (fun a : T ⟶ U =>
    (sectionPairPresheaf g V hX hW).map a.op s)
  refine sectionPair_cartesian_of_pointwise g hX hW V U s ?_ T
  dsimp only [s, pot_piece_identitySectionPair, V, pot_piece_postcompChart] at *
  intro T' τ B x
  classical
  let q0 : U.V.obj.obj B := τ.1.hom.app B x
  let yW : (W.toStackOver X).X.toSchPseudofunctor.obj ⟨B⟩ :=
    (T'.v.app ⟨B⟩).toFunctor.obj (ULift.up (Discrete.mk x))
  let yU : (W.toStackOver X).X.toSchPseudofunctor.obj ⟨B⟩ :=
    (U.v.app ⟨B⟩).toFunctor.obj (ULift.up (Discrete.mk q0))
  let ητ := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp τ.2 ⟨B⟩)).app
    (ULift.up (Discrete.mk x))
  let s2i := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp s.2 ⟨B⟩)).app
    (ULift.up (Discrete.mk q0))
  let hFF := closedSubstack_inclusionOver_fullyFaithful X W B
  let η1 : (g.app ⟨B⟩).toFunctor.obj yU ≅ (g.app ⟨B⟩).toFunctor.obj yW := ητ
  let s2e : (g.app ⟨B⟩).toFunctor.obj yU ≅ (g.app ⟨B⟩).toFunctor.obj yU := s2i
  let p2 : yW ≅ yU := (hFF.preimageIso (s2e.symm.trans η1)).symm
  have h1 : s.1.hom.app B q0 = τ.1.hom.app B x := by
    exact CategoryTheory.ConcreteCategory.id_apply _
  have hp2 : (g.app ⟨B⟩).toFunctor.map p2.inv = (s2e.symm.trans η1).hom := by
    change (g.app ⟨B⟩).toFunctor.map (hFF.preimage (s2e.symm.trans η1).hom) = _
    exact hFF.map_preimage _
  have hη : ητ.hom = (τ.2.hom.as.app ⟨B⟩).toNatTrans.app (ULift.up (Discrete.mk x)) := by
    change ((CategoryTheory.Cat.Hom.toNatIso
      (Pseudofunctor.StrongTrans.isoApp τ.2 ⟨B⟩)).app (ULift.up (Discrete.mk x))).hom = _
    exact toNatIso_isoApp_hom_app τ.2 ⟨B⟩ (ULift.up (Discrete.mk x))
  have hs2 : s2e.hom = (s.2.hom.as.app ⟨B⟩).toNatTrans.app (ULift.up (Discrete.mk q0)) := by
    dsimp [s2e, s2i]
    change ((CategoryTheory.Cat.Hom.toNatIso
      (Pseudofunctor.StrongTrans.isoApp s.2 ⟨B⟩)).app (ULift.up (Discrete.mk q0))).hom = _
    exact toNatIso_isoApp_hom_app s.2 ⟨B⟩ (ULift.up (Discrete.mk q0))
  refine ⟨⟨q0, p2⟩, ⟨h1, ?_⟩, ?_⟩
  · change ((V.v.app ⟨B⟩).toFunctor.map (eqToHom _)) ≫
        (τ.2.hom.as.app ⟨B⟩).toNatTrans.app (ULift.up (Discrete.mk x)) =
      (s.2.hom.as.app ⟨B⟩).toNatTrans.app (ULift.up (Discrete.mk q0)) ≫
        (g.app ⟨B⟩).toFunctor.map p2.inv
    rw [← hη, ← hs2]
    change ((V.v.app ⟨B⟩).toFunctor.map (eqToHom _)) ≫ ητ.hom =
      s2e.hom ≫ (g.app ⟨B⟩).toFunctor.map p2.inv
    rw [hp2]
    change ((V.v.app ⟨B⟩).toFunctor.map (eqToHom _)) ≫ ητ.hom =
      s2e.hom ≫ (s2e.symm.trans η1).hom
    rw [Iso.trans_hom, Iso.symm_hom, Iso.hom_inv_id_assoc]
    change ((V.v.app ⟨B⟩).toFunctor.map (eqToHom _)) ≫ ητ.hom = ητ.hom
    rw [CategoryTheory.eqToHom_map]
    simp
  · intro p' hp'
    rcases p' with ⟨q', p2'⟩
    obtain ⟨h1', h2'⟩ := hp'
    have hq : q' = q0 := by
      have h := h1'
      change (ConcreteCategory.hom (𝟙 ((U.V).obj.obj B))) q' = q0 at h
      rw [CategoryTheory.ConcreteCategory.id_apply] at h
      exact h
    subst hq
    have hEq' : (τ.2.hom.as.app ⟨B⟩).toNatTrans.app (ULift.up (Discrete.mk x)) =
        (s.2.hom.as.app ⟨B⟩).toNatTrans.app (ULift.up (Discrete.mk q0)) ≫
          (g.app ⟨B⟩).toFunctor.map p2'.inv := by
      simpa [s, q0, pot_piece_identitySectionPair, pot_piece_postcompChart] using h2'
    rw [← hη, ← hs2] at hEq'
    have hθ' : (g.app ⟨B⟩).toFunctor.map p2'.inv = (s2e.symm.trans η1).hom := by
      rw [Iso.trans_hom, Iso.symm_hom]
      have hz := congrArg (fun z => s2e.inv ≫ z) hEq'
      rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp] at hz
      change (g.app ⟨B⟩).toFunctor.map p2'.inv = s2e.inv ≫ ητ.hom
      exact hz.symm
    have hinv : p2'.inv = p2.inv := by
      apply hFF.map_injective
      rw [hθ', hp2]
    have hsymm : p2'.symm = p2.symm := Iso.ext hinv
    have hp2eq : p2' = p2 := by
      simpa using congrArg Iso.symm hsymm
    exact congrArg (Sigma.mk q0) hp2eq

/-- The hom-set equivalence of an adjunction sends the counit to the identity. -/
theorem pot_piece_adj_homEquiv_counit_eq_id
    {C D : Type*} [Category C] [Category D] {L : C ⥤ D} {R : D ⥤ C}
    (adj : L ⊣ R) (N : D) :
    adj.homEquiv (R.obj N) N (adj.counit.app N) = 𝟙 (R.obj N) := by
  rw [Adjunction.homEquiv_unit]
  exact adj.right_triangle_components N

/-- The section pullback along the identity section pair at a postcomposed chart is bijective. -/
theorem pot_piece_sectionPullback_bijective_general
    {X Y : StackInGroupoids.{u}} (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (g : StackInGroupoids.Hom Y X) (hg : IsRepresentableWith (HoldsViaSome @Etale) g)
    (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (N : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing Y.toSchPseudofunctor))) :
    let V0 := pot_piece_postcompChart g hg U
    let s0 := pot_piece_identitySectionPair hX hY g hg U
    let M := (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism g hX hY)).obj N
    Function.Bijective (fun x : M.val.obj (op V0) =>
      etaleSectionPullbackPub g hX hY M V0 U s0 x) := by
  classical
  let V0 := pot_piece_postcompChart g hg U
  let s0 := pot_piece_identitySectionPair hX hY g hg U
  let φ := inducedEtaleRingedToposMorphism g hX hY
  let M := (Sheaf.moduleDirectImage φ).obj N
  let O_X := structureSheafCommRing X.toSchPseudofunctor
  let O_Y := structureSheafCommRing Y.toSchPseudofunctor
  let P := Sheaf.modulePullback O_X O_Y φ
  let Sfun : M.val.obj (op V0) → (P.obj M).val.obj (op U) :=
    fun x => etaleSectionPullbackPub g hX hY M V0 U s0 x
  letI : (etalePostcompFunctor g hg).IsContinuous (etaleTopology Y.toSchPseudofunctor)
      (etaleTopology X.toSchPseudofunctor) :=
    etalePostcomp_isContinuous hX hY g hg
  obtain ⟨C, hC⟩ := etalePostcompPullbackIso_exists_evalForm hX hY g hg
    (etalePostcomp_isContinuous hX hY g hg)
  let arrow : (etalePostcompFunctor g hg).obj U ⟶ V0 :=
    etalePostcompSectionPairToHom hX hY g hg s0
  have hPub : ∀ x : M.val.obj (op V0),
      Sfun x = etaleSectionPullback g hX hY M V0 U s0 x := by
    intro x
    change etaleSectionPullbackPub g hX hY M V0 U s0 x = _
    rw [etaleSectionPullback_apply, etaleSectionPullback_eq_eval,
      etaleEvalPub_apply, etaleEval_apply]
  have hC_S : ∀ x : M.val.obj (op V0),
      (C.hom.app M).val.app (op U) (Sfun x) = M.val.map arrow.op x := by
    intro x
    rw [hPub x]
    exact hC M V0 U s0 x
  have hφheq : HEq arrow.φ (𝟙 U.V) := by
    have h := etalePostcompSectionPairToHom_φ_heq hX hY g hg s0
    simpa [arrow, s0, pot_piece_identitySectionPair, V0, pot_piece_postcompChart] using h
  have hφiso : IsIso arrow.φ := by
    exact Stacks.AlgebraicGeometry.isIso_of_heq_of_eq
      (f := 𝟙 U.V) (g := arrow.φ)
      (etalePostcompFunctor_obj_underlying g hg U) rfl hφheq.symm
  haveI : IsIso arrow := etaleSiteHom_isIso_of_underlying_isIso arrow
  haveI : IsIso arrow.op := inferInstance
  have harrowMbij : Function.Bijective (fun x : M.val.obj (op V0) => M.val.map arrow.op x) :=
    Stacks.PresheafOfModules.bijective_map_of_isIso M.val arrow.op
  haveI : IsIso (C.hom.app M) := inferInstance
  have hCbij : Function.Bijective (fun y : (P.obj M).val.obj (op U) =>
      (C.hom.app M).val.app (op U) y) :=
    Stacks.SheafOfModules.bijective_val_app_of_isIso (C.hom.app M) (op U)
  show Function.Bijective Sfun
  constructor
  · intro x y hxy
    apply harrowMbij.1
    change M.val.map arrow.op x = M.val.map arrow.op y
    rw [← hC_S x, ← hC_S y]
    exact congrArg (fun z => (C.hom.app M).val.app (op U) z) hxy
  · intro y
    obtain ⟨x, hx⟩ := harrowMbij.2 ((C.hom.app M).val.app (op U) y)
    refine ⟨x, ?_⟩
    apply hCbij.1
    change (C.hom.app M).val.app (op U) (Sfun x) =
      (C.hom.app M).val.app (op U) y
    exact (hC_S x).trans hx

/-- A map whose composite with bijective maps is bijective, up to precomposition, is bijective. -/
theorem pot_piece_bijective_of_comp
    {A B D : Type*} [Add A] [Add D] (Sfun : A → B) (Tfun : A → A) (cU : B → D)
    (ev : A ≃+ D)
    (hS : Function.Bijective Sfun) (hT : Function.Bijective Tfun)
    (hcomp : ∀ x, ev (Tfun x) = cU (Sfun x)) :
    Function.Bijective cU := by
  have hcinj : Function.Injective cU := by
    intro y₁ y₂ hy
    obtain ⟨x₁, rfl⟩ := hS.2 y₁
    obtain ⟨x₂, rfl⟩ := hS.2 y₂
    have hy' : ev (Tfun x₁) = ev (Tfun x₂) :=
      (hcomp x₁).trans (hy.trans (hcomp x₂).symm)
    have hTx : Tfun x₁ = Tfun x₂ := ev.injective hy'
    have hx : x₁ = x₂ := hT.1 hTx
    cases hx
    rfl
  refine ⟨hcinj, ?_⟩
  intro y
  obtain ⟨z, hz⟩ := ev.surjective y
  obtain ⟨x, hx⟩ := hT.2 z
  refine ⟨Sfun x, ?_⟩
  rw [← hcomp x, hx]
  exact hz

/-- The identity morphism of sheaves of modules acts as the identity on sections. -/
theorem pot_piece_sheafModule_id_app_apply
    {C : Type*} [Category C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
    (M : SheafOfModules.{u} R) (V : Cᵒᵖ) (x : M.val.obj V) :
    ((𝟙 M : M ⟶ M).val.app V).hom x = x := rfl

/-- Equal morphisms of sheaves of modules induce equal maps on sections. -/
theorem pot_piece_sheafModule_app_fun_congr
    {C : Type*} [Category C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
    {M N : SheafOfModules.{u} R} {f g : M ⟶ N} (h : f = g) (V : Cᵒᵖ) :
    (fun x : M.val.obj V => (f.val.app V).hom x) =
      (fun x : M.val.obj V => (g.val.app V).hom x) :=
  congrArg (fun k : M ⟶ N => fun x : M.val.obj V => (k.val.app V).hom x) h

/-- The counit at a module on the source of an étale postcomposition adjunction, with target
written out as the source module itself. -/
noncomputable def pot_piece_postcompCounit
    {X Y : StackInGroupoids.{u}} (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (g : StackInGroupoids.Hom Y X) (hg : IsRepresentableWith (HoldsViaSome @Etale) g)
    (N : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing Y.toSchPseudofunctor))) :
    (Sheaf.modulePullback
      (structureSheafCommRing X.toSchPseudofunctor)
      (structureSheafCommRing Y.toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism g hX hY)).obj
        ((Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism g hX hY)).obj N) ⟶ N :=
  (Sheaf.modulePullbackDirectImageAdjunction
    (structureSheafCommRing X.toSchPseudofunctor)
    (structureSheafCommRing Y.toSchPseudofunctor)
    (inducedEtaleRingedToposMorphism g hX hY)).counit.app N

/-- Pulling back the direct image along a representable étale morphism gives the identity on
the source, at charts whose identity section pair is cartesian. -/
theorem pot_piece_counit_isIso_general
    {X Y : StackInGroupoids.{u}} (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (g : StackInGroupoids.Hom Y X) (hg : IsRepresentableWith (HoldsViaSome @Etale) g)
    (hcart : ∀ U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor,
      ∀ T : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor,
        Function.Bijective (fun a : T ⟶ U =>
          (sectionPairPresheaf g (pot_piece_postcompChart g hg U) hX hY).map a.op
            (pot_piece_identitySectionPair hX hY g hg U)))
    (N : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing Y.toSchPseudofunctor))) :
    IsIso ((Sheaf.modulePullbackDirectImageAdjunction
      (structureSheafCommRing X.toSchPseudofunctor)
      (structureSheafCommRing Y.toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism g hX hY)).counit.app N) := by
  classical
  change IsIso (pot_piece_postcompCounit hX hY g hg N)
  refine Stacks.SheafOfModules.isIso_of_bijective_val_app' (pot_piece_postcompCounit hX hY g hg N) ?_
  intro Uop
  let H : Sheaf (etaleTopology Y.toSchPseudofunctor) (Type (u + 1)) :=
    (SheafOfModules.toSheaf (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)) ⋙
      sheafCompose (etaleTopology Y.toSchPseudofunctor) (forget AddCommGrpCat.{u + 1})).obj N
  let p := (sectionPairsToEtaleInverseImage hX hY g (pot_piece_postcompChart g hg (Uop.unop))).hom.app (op (Uop.unop)) (pot_piece_identitySectionPair hX hY g hg (Uop.unop))
  let evFun : ((Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism g hX hY)).obj N).val.obj (op (pot_piece_postcompChart g hg (Uop.unop))) → N.val.obj (op (Uop.unop)) :=
    fun x => evaluateDirectImageSection (F := H) (inducedEtaleGeometricMorphism g hX hY) p x
  have hbij : Function.Bijective evFun :=
    evaluateDirectImageSection_sectionPair_bijective g hX hY (pot_piece_postcompChart g hg (Uop.unop)) (Uop.unop) (pot_piece_identitySectionPair hX hY g hg (Uop.unop)) (hcart (Uop.unop)) H
  have hadd : ∀ x y, evFun (x + y) = evFun x + evFun y :=
    (evaluateDirectImageSection_linear (inducedEtaleRingedToposMorphism g hX hY) N p).1
  let ev : ((Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism g hX hY)).obj N).val.obj (op (pot_piece_postcompChart g hg (Uop.unop))) ≃+ N.val.obj (op (Uop.unop)) :=
    AddEquiv.ofBijective (AddMonoidHom.mk' evFun hadd) hbij
  have hc_eq : (Sheaf.modulePullbackDirectImageAdjunction
        (structureSheafCommRing X.toSchPseudofunctor)
        (structureSheafCommRing Y.toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism g hX hY)).homEquiv ((Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism g hX hY)).obj N) N (pot_piece_postcompCounit hX hY g hg N) = 𝟙 ((Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism g hX hY)).obj N) :=
    pot_piece_adj_homEquiv_counit_eq_id (Sheaf.modulePullbackDirectImageAdjunction
        (structureSheafCommRing X.toSchPseudofunctor)
        (structureSheafCommRing Y.toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism g hX hY)) N
  have hSbij := pot_piece_sectionPullback_bijective_general hX hY g hg (Uop.unop) N
  have hfun := pot_piece_sheafModule_app_fun_congr hc_eq (op (pot_piece_postcompChart g hg (Uop.unop)))
  have hTfun : ∀ x : ((Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism g hX hY)).obj N).val.obj (op (pot_piece_postcompChart g hg (Uop.unop))), ((((Sheaf.modulePullbackDirectImageAdjunction
        (structureSheafCommRing X.toSchPseudofunctor)
        (structureSheafCommRing Y.toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism g hX hY)).homEquiv ((Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism g hX hY)).obj N) N (pot_piece_postcompCounit hX hY g hg N)).val.app (op (pot_piece_postcompChart g hg (Uop.unop))))).hom x = x := by
    intro x
    have hx := congrFun hfun x
    exact hx.trans (pot_piece_sheafModule_id_app_apply ((Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism g hX hY)).obj N) (op (pot_piece_postcompChart g hg (Uop.unop))) x)
  have hTbij : Function.Bijective (fun x : ((Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism g hX hY)).obj N).val.obj (op (pot_piece_postcompChart g hg (Uop.unop))) => ((((Sheaf.modulePullbackDirectImageAdjunction
        (structureSheafCommRing X.toSchPseudofunctor)
        (structureSheafCommRing Y.toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism g hX hY)).homEquiv ((Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism g hX hY)).obj N) N (pot_piece_postcompCounit hX hY g hg N)).val.app (op (pot_piece_postcompChart g hg (Uop.unop))))).hom x) := by
    refine ⟨fun a b h => ?_, fun a => ⟨a, hTfun a⟩⟩
    dsimp only at h
    exact (hTfun a).symm.trans (h.trans (hTfun b))
  have hcomp : ∀ x : ((Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism g hX hY)).obj N).val.obj (op (pot_piece_postcompChart g hg (Uop.unop))),
      ev (((((Sheaf.modulePullbackDirectImageAdjunction
        (structureSheafCommRing X.toSchPseudofunctor)
        (structureSheafCommRing Y.toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism g hX hY)).homEquiv ((Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism g hX hY)).obj N) N (pot_piece_postcompCounit hX hY g hg N)).val.app (op (pot_piece_postcompChart g hg (Uop.unop))))).hom x) =
      ((pot_piece_postcompCounit hX hY g hg N).val.app (op (Uop.unop))).hom
        (etaleSectionPullbackPub g hX hY ((Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism g hX hY)).obj N) (pot_piece_postcompChart g hg (Uop.unop)) (Uop.unop) (pot_piece_identitySectionPair hX hY g hg (Uop.unop)) x) := by
    intro x
    have h1 := evaluateDirectImageSection_homEquiv
      (inducedEtaleRingedToposMorphism g hX hY) ((Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism g hX hY)).obj N) N (pot_piece_postcompCounit hX hY g hg N) p x
    have h2 := congrArg ((pot_piece_postcompCounit hX hY g hg N).val.app (op (Uop.unop))).hom
      (etaleSectionPullbackPub_eq_pointValue (φ := g) (hX := hX) (hX' := hY)
        (M := ((Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism g hX hY)).obj N))
        (V := (pot_piece_postcompChart g hg (Uop.unop))) (W := (Uop.unop))
        (s := (pot_piece_identitySectionPair hX hY g hg (Uop.unop))) x).symm
    exact h1.trans h2
  exact pot_piece_bijective_of_comp
    (fun x => etaleSectionPullbackPub g hX hY ((Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism g hX hY)).obj N) (pot_piece_postcompChart g hg (Uop.unop)) (Uop.unop) (pot_piece_identitySectionPair hX hY g hg (Uop.unop)) x)
    (fun x => ((((Sheaf.modulePullbackDirectImageAdjunction
        (structureSheafCommRing X.toSchPseudofunctor)
        (structureSheafCommRing Y.toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism g hX hY)).homEquiv ((Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism g hX hY)).obj N) N (pot_piece_postcompCounit hX hY g hg N)).val.app (op (pot_piece_postcompChart g hg (Uop.unop))))).hom x)
    (fun y : (((Sheaf.modulePullback
        (structureSheafCommRing X.toSchPseudofunctor)
        (structureSheafCommRing Y.toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism g hX hY)).obj ((Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism g hX hY)).obj N))).val.obj (op (Uop.unop)) => ((pot_piece_postcompCounit hX hY g hg N).val.app (op (Uop.unop))).hom y)
    ev hSbij hTbij hcomp

/-- Sections of a module direct image are detected by evaluation at points. -/
theorem pot_piece_directImage_section_ext
    {X Y : StackInGroupoids.{u}} (g : StackInGroupoids.Hom Y X)
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (N : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)))
    {V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
    (x y : ((Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism g hX hY)).obj N).val.obj (op V))
    (h : ∀ (W : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
      (p : ((inducedEtaleGeometricMorphism g hX hY).L.obj
        ((presheafToSheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).obj
          (yoneda.obj V))).obj.obj (op W)),
      evaluateDirectImageSection
        (F := (SheafOfModules.toSheaf
          (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)) ⋙
          sheafCompose (etaleTopology Y.toSchPseudofunctor) (forget AddCommGrpCat.{u + 1})).obj N)
        (inducedEtaleGeometricMorphism g hX hY) p x =
      evaluateDirectImageSection
        (F := (SheafOfModules.toSheaf
          (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)) ⋙
          sheafCompose (etaleTopology Y.toSchPseudofunctor) (forget AddCommGrpCat.{u + 1})).obj N)
        (inducedEtaleGeometricMorphism g hX hY) p y) : x = y :=
  evaluateDirectImageSection_ext (inducedEtaleGeometricMorphism g hX hY) h

/-- A sheaf of types has subsingleton sections over a chart with no points. -/
theorem pot_piece_subsingleton_sheaf_sections_of_isEmpty_points
    {Y : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
    (F : Sheaf (etaleTopology Y.toSchPseudofunctor) (Type (u + 1)))
    (W : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (hW : IsEmpty (Points W.V.obj)) :
    Subsingleton (F.obj.obj (op W)) := by
  have hbot : (⊥ : Sieve W) ∈ etaleTopology Y.toSchPseudofunctor W := by
    refine etaleTopology_sieve_mem_of_pointSurj (X := Y.toSchPseudofunctor) ?_ ?_
    · intro Z f hf
      exact False.elim ((CategoryTheory.Sieve.bot_apply f).mp hf)
    · intro x
      exact isEmptyElim x
  exact (Stacks.StacksSheafTheoreticallyEmpty.subsingleton_and_nonempty_sections_of_bot_mem
    (etaleTopology Y.toSchPseudofunctor) hbot F).1

set_option backward.isDefEq.respectTransparency false in
/-- The composite of direct image and pullback for two distinct pieces is zero. -/
theorem pot_piece_cross_zero
    {S : Scheme.{u}} {X : StackOver S} {ι : Type}
    (hX : IsDeligneMumford X.X)
    (partition : ConePresentationPartition X ι)
    (hPiece : ∀ i : ι, IsDeligneMumford ((partition.piece i).toStackOver X).X)
    (i k : ι) (hik : i ≠ k)
    (N : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing ((partition.piece i).toStackOver X).X.toSchPseudofunctor))) :
    IsZero ((Sheaf.modulePullback
      (structureSheafCommRing X.X.toSchPseudofunctor)
      (structureSheafCommRing ((partition.piece k).toStackOver X).X.toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism ((partition.piece k).inclusionOver X).left hX
        (hPiece k))).obj
      ((Sheaf.moduleDirectImage
        (inducedEtaleRingedToposMorphism ((partition.piece i).inclusionOver X).left hX
          (hPiece i))).obj N)) := by
  classical
  let gi := ((partition.piece i).inclusionOver X).left
  let gk := ((partition.piece k).inclusionOver X).left
  have hgi : IsRepresentableWith (HoldsViaSome @Etale) gi :=
    pot_piece_etale_of_isOpenImmersion gi (partition.isOpen i)
  have hgk : IsRepresentableWith (HoldsViaSome @Etale) gk :=
    pot_piece_etale_of_isOpenImmersion gk (partition.isOpen k)
  let φi := inducedEtaleRingedToposMorphism gi hX (hPiece i)
  let φk := inducedEtaleRingedToposMorphism gk hX (hPiece k)
  let Mi := (Sheaf.moduleDirectImage φi).obj N
  let Mk := (Sheaf.modulePullback
    (structureSheafCommRing X.X.toSchPseudofunctor)
    (structureSheafCommRing ((partition.piece k).toStackOver X).X.toSchPseudofunctor)
    φk).obj Mi
  change IsZero Mk
  refine Stacks.SheafOfModules.isZero_of_subsingleton Mk ?_
  intro Uop
  let U := Uop.unop
  obtain ⟨C, hC⟩ := etalePostcompPullbackIso_exists_evalForm hX (hPiece k) gk hgk
    (etalePostcomp_isContinuous hX (hPiece k) gk hgk)
  haveI hChom : IsIso C.hom := inferInstance
  haveI : IsIso (C.hom.app Mi) := (CategoryTheory.NatTrans.isIso_iff_isIso_app C.hom).mp hChom Mi
  have hCbij := Stacks.SheafOfModules.bijective_val_app_of_isIso (C.hom.app Mi) Uop
  obtain ⟨ιi, heval_i, hinv_i⟩ := exists_sheafifiedRepresentableIso_inducedEtale gi hX (hPiece i)
  let V := pot_piece_postcompChart gk hgk U
  haveI hcontk := etalePostcomp_isContinuous hX (hPiece k) gk hgk
  have hSubV : Subsingleton (Mi.val.obj (op V)) := by
    constructor
    intro x y
    refine pot_piece_directImage_section_ext gi hX (hPiece i) N x y ?_
    intro W p
    by_cases hne : Nonempty (Points W.V.obj)
    · exfalso
      obtain ⟨pW⟩ := hne
      obtain ⟨a, ha⟩ := Points.exists_rep pW
      let Sf := a.S
      let hSf := a.isSpecOfField
      let x0 := a.x
      let u0 : ((ofAlgSpace W.V).toSchPseudofunctor.obj ⟨op Sf⟩) :=
        ULift.up (Discrete.mk x0)
      let xiY : ((partition.piece i).toStackOver X).X.toSchPseudofunctor.obj ⟨op Sf⟩ :=
        (W.v.app ⟨op Sf⟩).toFunctor.obj u0
      let xiX : X.X.toSchPseudofunctor.obj ⟨op Sf⟩ :=
        (gi.app ⟨op Sf⟩).toFunctor.obj xiY
      let sp : (sectionPairPresheaf gi V hX (hPiece i)).obj (op W) :=
        (ιi.hom.app V).hom.app (op W) p
      let u1 : ((ofAlgSpace V.V).toSchPseudofunctor.obj ⟨op Sf⟩) :=
        ULift.up (Discrete.mk (sp.1.hom.app (op Sf) x0))
      let xkX : X.X.toSchPseudofunctor.obj ⟨op Sf⟩ :=
        (V.v.app ⟨op Sf⟩).toFunctor.obj u1
      let esrc := ((Pseudofunctor.StrongTrans.vcomp (ofPresheafHom sp.1.hom) V.v).app ⟨op Sf⟩).toFunctor
      let etgt := ((Pseudofunctor.StrongTrans.vcomp W.v gi).app ⟨op Sf⟩).toFunctor
      let efield : esrc.obj u0 ≅ etgt.obj u0 :=
        (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp sp.2 ⟨op Sf⟩)).app u0
      have hmem_i : (Quot.mk _ ⟨Sf, hSf, xiX⟩ : StackPoints X.X) ∈
          Set.range (Classical.choose (points_map_continuous gi)) := by
        refine ⟨(Quot.mk _ ⟨Sf, hSf, xiY⟩ : StackPoints ((partition.piece i).toStackOver X).X), ?_⟩
        exact pointsMap_mk gi Sf hSf xiY
      have hkpt : (gi.app ⟨op Sf⟩).toFunctor.obj ((W.v.app ⟨op Sf⟩).toFunctor.obj u0) =
          etgt.obj u0 := rfl
      -- point via k from U.v applied to u1 (underlying U.V = V.V)
      let U1 : ((ofAlgSpace U.V).toSchPseudofunctor.obj ⟨op Sf⟩) := u1
      let ykY : ((partition.piece k).toStackOver X).X.toSchPseudofunctor.obj ⟨op Sf⟩ :=
        (U.v.app ⟨op Sf⟩).toFunctor.obj U1
      have hk_eq : (gk.app ⟨op Sf⟩).toFunctor.obj ykY = xkX := by
        dsimp [gk, xkX, V, pot_piece_postcompChart]
        rfl
      have hmem_k : (Quot.mk _ ⟨Sf, hSf, xkX⟩ : StackPoints X.X) ∈
          Set.range (Classical.choose (points_map_continuous gk)) := by
        refine ⟨(Quot.mk _ ⟨Sf, hSf, ykY⟩ : StackPoints ((partition.piece k).toStackOver X).X), ?_⟩
        exact (pointsMap_mk gk Sf hSf ykY).trans (by rw [hk_eq]; rfl)
      have hpt_eq : (Quot.mk _ ⟨Sf, hSf, xiX⟩ : StackPoints X.X) =
          (Quot.mk _ ⟨Sf, hSf, xkX⟩ : StackPoints X.X) := by
        have hsrc : esrc.obj u0 = xkX := by
          dsimp [esrc, xkX, u1]
          rfl
        have hetgt : etgt.obj u0 = xiX := by
          dsimp [etgt, xiX, xiY]
          rfl
        let hiso : xiX ≅ xkX := (eqToIso hetgt.symm).trans (efield.symm.trans (eqToIso hsrc))
        refine StackPoints.mk_eq_of_pullback_iso (X := X.X) hSf hSf hSf (𝟙 Sf) (𝟙 Sf) ?_
        have e1 := (Cat.Hom.toNatIso (X.X.toSchPseudofunctor.mapId ⟨op Sf⟩)).app xiX
        have e2 := (Cat.Hom.toNatIso (X.X.toSchPseudofunctor.mapId ⟨op Sf⟩)).app xkX
        exact e1.trans (hiso.trans e2.symm)
      have hdisj := Set.disjoint_left.mp (partition.disjoint hik) hmem_i
      exact hdisj (by rw [hpt_eq]; exact hmem_k)
    · haveI : IsEmpty (Points W.V.obj) := ⟨fun x => hne ⟨x⟩⟩
      let F0 : Sheaf (etaleTopology ((partition.piece i).toStackOver X).toOver.left.toSchPseudofunctor)
          (Type (u + 1)) :=
        (SheafOfModules.toSheaf (TauCeti.SheafOfModules.ringCatSheaf
            (structureSheafCommRing ((partition.piece i).toStackOver X).toOver.left.toSchPseudofunctor)) ⋙
          sheafCompose (etaleTopology ((partition.piece i).toStackOver X).toOver.left.toSchPseudofunctor)
            (forget AddCommGrpCat.{u + 1})).obj N
      have hsub := pot_piece_subsingleton_sheaf_sections_of_isEmpty_points (hPiece i) F0 W inferInstance
      haveI : Subsingleton (F0.obj.obj (op W)) := hsub
      exact Subsingleton.elim _ _
  have hVF : (etalePostcompFunctor gk hgk).obj U = V :=
    etalePostcompFunctor_obj gk hgk U
  let Gobj := (SheafOfModules.pushforward
    (etalePostcompRingCatIso hX (hPiece k) gk hgk).hom).obj Mi
  have hPushSub : Subsingleton (Gobj.val.obj Uop) := by
    change Subsingleton (Gobj.val.obj (op U))
    dsimp only [Gobj]
    have hEq := Stacks.SheafOfModules.pushforward_obj_val_obj
      (F := etalePostcompFunctor gk hgk)
      (φ := (etalePostcompRingCatIso hX (hPiece k) gk hgk).hom) (N := Mi) (A := U)
    rw [hEq]
    have hSubFU : Subsingleton (Mi.val.obj (op ((etalePostcompFunctor gk hgk).obj U))) :=
      hVF ▸ hSubV
    exact hSubFU
  haveI : Subsingleton (Gobj.val.obj Uop) := hPushSub
  exact ⟨fun a b => hCbij.1 (Subsingleton.elim _ _)⟩
