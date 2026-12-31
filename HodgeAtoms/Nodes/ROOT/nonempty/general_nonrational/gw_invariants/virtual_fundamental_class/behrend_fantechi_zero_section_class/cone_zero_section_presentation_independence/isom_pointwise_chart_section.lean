module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.cone_zero_section_presentation_independence.isom_pointwise_restrict
import HodgeAtoms.Nodes.«def».stack_layer.quasi_compact_space_hom
import TauCeti.CategoryTheory.Sites.Descent.Yoneda
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_every_etale_presentation.api
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.scheme_quotient_open_yoneda
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.section_pair_smooth_forward_etale_local_split_aux

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry Bicategory Pseudofunctor
open scoped Bicategory Pseudofunctor.StrongTrans BigOperators
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false

open Opposite MonoidalClosed Pseudofunctor.CoGrothendieck
attribute [local instance] CategoryTheory.uliftCategory

/-- An isomorphism between the values at the identity point of two strong transformations
out of the stack of a scheme is the component of an isomorphism of the transformations
(2-Yoneda fullness). -/
private theorem exists_iso_strongTransIsoCompAt_mapObj_id {G : SchPseudofunctor.{0}}
    {W : Scheme.{0}} (a b : (schemeStack W).toSchPseudofunctor ⟶ G)
    (j : (a.app ⟨op W⟩).toFunctor.obj (StacksBridge.mapObj (𝟙 W)) ≅
      (b.app ⟨op W⟩).toFunctor.obj (StacksBridge.mapObj (𝟙 W))) :
    ∃ Θ : a ≅ b, strongTransIsoCompAt Θ (StacksBridge.mapObj (𝟙 W)) = j := by
  revert j
  rw [StacksBridge.mapObj_eq]
  intro j
  have E := (CategoryTheory.Pseudofunctor.yonedaEquiv G W).fullyFaithfulFunctor
  refine ⟨E.preimageIso (X := a) (Y := b) j, Iso.ext ?_⟩
  rw [strongTransIsoCompAt_hom]
  exact E.map_preimage (X := a) (Y := b) j.hom

/-- Étale-locally on the test scheme, a map from the stack of a scheme to the target of an
étale surjective representable chart factors through the chart. -/
private theorem exists_etale_chart_lift {X : SchPseudofunctor.{0}} {U P Z : Scheme.{0}}
    (u : (schemeStack U).toSchPseudofunctor ⟶ X)
    (huEt : IsRepresentableWith (HoldsViaSome @Etale) u)
    (huSurj : IsRepresentableWith (HoldsViaSome @Surjective) u)
    (c : (schemeStack P).toSchPseudofunctor ⟶ X) (f : Z ⟶ P) :
    ∃ (W : Scheme.{0}) (e : W ⟶ Z) (s : W ⟶ U), Etale e ∧ Surjective e ∧
      Nonempty ((HodgeAtoms.schemeStackMap (e ≫ f)) ≫ c ≅
        (HodgeAtoms.schemeStackMap s) ≫ u) := by
  classical
  obtain ⟨R0, hR0Et⟩ := huEt.2.2 Z ((HodgeAtoms.schemeStackMap f).vcomp c)
  obtain ⟨πS, hπS⟩ := hR0Et
  set e₀ : πS.U ⟶ Z := CategoryTheory.yoneda.preimage (πS.a ≫ R0.toBase) with he₀def
  set s : πS.U ⟶ U := CategoryTheory.yoneda.preimage (πS.a ≫ R0.toSource) with hsdef
  haveI : Etale e₀ := hπS
  haveI : Smooth e₀ := inferInstance
  have he₀surj : Surjective e₀ := by
    obtain ⟨R0s, hR0sSurj⟩ := huSurj.2.2 Z
      ((HodgeAtoms.schemeStackMap f).vcomp c)
    have hsurj : HoldsViaSome @Surjective R0.toBase :=
      holdsViaSome_toBase_of_spaceRep_iso hR0sSurj
    exact (holdsViaEvery_iff_forall _).mp
      ((holdsViaSome_iff_holdsViaEvery (Or.inr (Or.inl rfl)) R0.isAlgebraicSpace _).mp
        hsurj) πS
  haveI : Surjective e₀ := he₀surj
  have hseq : ∀ {W C : Scheme.{0}} (w : W ⟶ C), schemePt w = StacksBridge.mapObj w := by
    intro W C w
    rw [schemePt_eq_mk, StacksBridge.mapObj_eq]
  have hpt_smap_mapObj : ∀ {W C U : Scheme.{0}} (w : W ⟶ C) (φ : C ⟶ U),
      ((HodgeAtoms.schemeStackMap φ).app ⟨op W⟩).toFunctor.obj (StacksBridge.mapObj w) =
        StacksBridge.mapObj (w ≫ φ) := by
    intro W C U w φ
    rw [StacksBridge.mapObj_eq, StacksBridge.mapObj_eq, HodgeAtoms.schemeStackMap_def]
    try rfl
  set pt : R0.space.obj (op πS.U) := πS.a.app (op πS.U) (𝟙 πS.U) with hptdef
  have hfst : (R0.objOf pt).fst = schemePt s := by
    rw [R0.objOf_fst]
    congr 1
    have hcomp : R0.toSource.app (op πS.U) pt =
        (πS.a ≫ R0.toSource).app (op πS.U) (𝟙 πS.U) := rfl
    rw [hcomp]
    have hmap : πS.a ≫ R0.toSource = CategoryTheory.yoneda.map s := by
      rw [hsdef, CategoryTheory.yoneda.map_preimage]
    rw [hmap]
    show (𝟙 πS.U) ≫ s = s
    rw [Category.id_comp]
  have hsnd : (R0.objOf pt).snd = schemePt e₀ := by
    rw [R0.objOf_snd]
    congr 1
    have hcomp : R0.toBase.app (op πS.U) pt =
        (πS.a ≫ R0.toBase).app (op πS.U) (𝟙 πS.U) := rfl
    rw [hcomp]
    have hmap : πS.a ≫ R0.toBase = CategoryTheory.yoneda.map e₀ := by
      rw [he₀def, CategoryTheory.yoneda.map_preimage]
    rw [hmap]
    show (𝟙 πS.U) ≫ e₀ = e₀
    rw [Category.id_comp]
  have hisoσpt : (u.app ⟨op πS.U⟩).toFunctor.obj (schemePt s) ≅
      (((HodgeAtoms.schemeStackMap f).vcomp c).app
        ⟨op πS.U⟩).toFunctor.obj (schemePt e₀) := by
    rw [← hfst, ← hsnd]
    exact (R0.objOf pt).iso
  have hisoσpt' : (u.app ⟨op πS.U⟩).toFunctor.obj (StacksBridge.mapObj s) ≅
      (((HodgeAtoms.schemeStackMap f).vcomp c).app
        ⟨op πS.U⟩).toFunctor.obj (StacksBridge.mapObj e₀) := by
    rw [← hseq s, ← hseq e₀]
    exact hisoσpt
  have hLHS : (((HodgeAtoms.schemeStackMap (e₀ ≫ f)).vcomp c).app
        ⟨op πS.U⟩).toFunctor.obj (StacksBridge.mapObj (𝟙 πS.U)) =
      (((HodgeAtoms.schemeStackMap f).vcomp c).app
        ⟨op πS.U⟩).toFunctor.obj (StacksBridge.mapObj e₀) := by
    show (c.app ⟨op πS.U⟩).toFunctor.obj
        (((HodgeAtoms.schemeStackMap (e₀ ≫ f)).app ⟨op πS.U⟩).toFunctor.obj
          (StacksBridge.mapObj (𝟙 πS.U))) =
      (c.app ⟨op πS.U⟩).toFunctor.obj
        (((HodgeAtoms.schemeStackMap f).app ⟨op πS.U⟩).toFunctor.obj
          (StacksBridge.mapObj e₀))
    rw [hpt_smap_mapObj, hpt_smap_mapObj, Category.id_comp]
  have hRHS : (((HodgeAtoms.schemeStackMap s) ≫ u).app
        ⟨op πS.U⟩).toFunctor.obj (StacksBridge.mapObj (𝟙 πS.U)) =
      (u.app ⟨op πS.U⟩).toFunctor.obj (StacksBridge.mapObj s) := by
    show (u.app ⟨op πS.U⟩).toFunctor.obj
        (((HodgeAtoms.schemeStackMap s).app ⟨op πS.U⟩).toFunctor.obj
          (StacksBridge.mapObj (𝟙 πS.U))) = _
    rw [hpt_smap_mapObj, Category.id_comp]
  obtain ⟨σ, -⟩ := exists_iso_strongTransIsoCompAt_mapObj_id
    ((HodgeAtoms.schemeStackMap (e₀ ≫ f)).vcomp c) ((HodgeAtoms.schemeStackMap s).vcomp u)
    (eqToIso hLHS ≪≫ hisoσpt'.symm ≪≫ (eqToIso hRHS).symm)
  exact ⟨πS.U, e₀, s, inferInstance, he₀surj, ⟨σ⟩⟩

/-- The section over `W` of the pointwise isomorphism presheaf given by an isomorphism of
two strong transformations out of the stack of `W`. -/
noncomputable def isomPointwisePoint {G : SchPseudofunctor.{0}} {W : Scheme.{0}}
    {a b : (schemeStack W).toSchPseudofunctor ⟶ G} (Θ : a ≅ b) :
    CategoryTheory.yoneda.obj W ⟶ StacksBridge.isomPointwise a b :=
  CategoryTheory.yonedaEquiv.symm
    ⟨𝟙 W, strongTransIsoCompAt Θ (StacksBridge.mapObj (𝟙 W))⟩

/-- The defining formula of `isomPointwisePoint`. -/
theorem isomPointwisePoint_def {G : SchPseudofunctor.{0}} {W : Scheme.{0}}
    {a b : (schemeStack W).toSchPseudofunctor ⟶ G} (Θ : a ≅ b) :
    isomPointwisePoint Θ = CategoryTheory.yonedaEquiv.symm
      (show (StacksBridge.isomPointwise a b).obj (op W) from
        ⟨𝟙 W, strongTransIsoCompAt Θ (StacksBridge.mapObj (𝟙 W))⟩) := by
  unfold isomPointwisePoint
  rfl

/-- Chart section for a point of the pointwise isomorphism presheaf of two composites: given
a morphism `z` from a scheme to `isomPointwise (a ≫ p) (b ≫ p)` and an étale surjective
representable `u` over the target of `p`, after base change along an étale surjection the
point lifts to the chart, giving `σ` comparing the first composite with the chart and `Θ`
comparing the two composites, such that the section defined by `Θ`, reassociated and
restricted along the chart lift, equals the base-changed `z`. -/
theorem isomPointwise_chart_section_exists {E X : SchPseudofunctor.{0}} {U P Z : Scheme.{0}}
    (p : E ⟶ X) (u : (schemeStack U).toSchPseudofunctor ⟶ X)
    (huEt : IsRepresentableWith (HoldsViaSome @Etale) u)
    (huSurj : IsRepresentableWith (HoldsViaSome @Surjective) u)
    (a b : (schemeStack P).toSchPseudofunctor ⟶ E)
    (z : CategoryTheory.yoneda.obj Z ⟶ StacksBridge.isomPointwise (a.vcomp p) (b.vcomp p)) :
    ∃ (W : Scheme.{0}) (e : W ⟶ Z) (g : W ⟶ P) (s : W ⟶ U),
      Etale e ∧ Surjective e ∧
      ∃ (σ : @Iso ((schemeStack W).toSchPseudofunctor ⟶ X) _
          (((HodgeAtoms.schemeStackMap g).vcomp a).vcomp p)
          ((HodgeAtoms.schemeStackMap s) ≫ u))
        (Θ : @Iso ((schemeStack W).toSchPseudofunctor ⟶ X) _
          (((HodgeAtoms.schemeStackMap g).vcomp a).vcomp p)
          (((HodgeAtoms.schemeStackMap g).vcomp b).vcomp p)),
        isomPointwisePoint Θ ≫
          (isomPointwiseIsoOfIso
            (eqToIso (strongTrans_vcomp_assoc (HodgeAtoms.schemeStackMap g) a p))
            (eqToIso (strongTrans_vcomp_assoc (HodgeAtoms.schemeStackMap g) b p))).hom ≫
          isomPointwiseRestrict g (a.vcomp p) (b.vcomp p) = CategoryTheory.yoneda.map e ≫ z := by
  classical
  set e := CategoryTheory.yonedaEquiv z with hedef
  obtain ⟨f, θ⟩ := e
  have hz : z = (CategoryTheory.yonedaEquiv (F := StacksBridge.isomPointwise (a.vcomp p) (b.vcomp p))).symm ⟨f, θ⟩ := by
    rw [hedef]
    exact (CategoryTheory.yonedaEquiv.symm_apply_apply z).symm
  have hz_app : ∀ {W : Scheme.{0}} (w : W ⟶ Z),
      z.app (op W) w =
        Sigma.mk (w ≫ f) (StacksBridge.transpIso (α := a.vcomp p)
          (β := b.vcomp p) w θ) := by
    intro W w
    rw [hz]
    rfl
  obtain ⟨W, e₀, s, hEt, he₀surj, ⟨σ0⟩⟩ :=
    exists_etale_chart_lift u huEt huSurj (a.vcomp p) f
  have σ : @Iso ((schemeStack W).toSchPseudofunctor ⟶ X) _
      (((HodgeAtoms.schemeStackMap (e₀ ≫ f)).vcomp a).vcomp p)
      ((HodgeAtoms.schemeStackMap s) ≫ u) :=
    eqToIso (strongTrans_vcomp_assoc (HodgeAtoms.schemeStackMap (e₀ ≫ f)) a p) ≪≫ σ0
  have hzf : z ≫ StacksBridge.isomPointwiseToBase (a.vcomp p) (b.vcomp p) =
      CategoryTheory.yoneda.map f := by
    apply CategoryTheory.yonedaEquiv.injective
    change (StacksBridge.isomPointwiseToBase (a.vcomp p) (b.vcomp p)).app (op Z)
      (z.app (op Z) (𝟙 Z)) = 𝟙 Z ≫ f
    rw [hz_app, StacksBridge.isomPointwiseToBase_app]
  have hP := isomPointwiseRestrict_isPullback (e₀ ≫ f) (a.vcomp p) (b.vcomp p)
  have hw : (CategoryTheory.yoneda.map e₀ ≫ z) ≫
      StacksBridge.isomPointwiseToBase (a.vcomp p) (b.vcomp p) =
      𝟙 (CategoryTheory.yoneda.obj W) ≫ CategoryTheory.yoneda.map (e₀ ≫ f) := by
    rw [Category.assoc, hzf, Category.id_comp, CategoryTheory.Functor.map_comp]
  set iso := isomPointwiseIsoOfIso
    (eqToIso (strongTrans_vcomp_assoc (HodgeAtoms.schemeStackMap (e₀ ≫ f)) a p))
    (eqToIso (strongTrans_vcomp_assoc (HodgeAtoms.schemeStackMap (e₀ ≫ f)) b p)) with hisodef
  have h1 : iso.hom ≫ StacksBridge.isomPointwiseToBase
        ((HodgeAtoms.schemeStackMap (e₀ ≫ f)).vcomp (a.vcomp p))
        ((HodgeAtoms.schemeStackMap (e₀ ≫ f)).vcomp (b.vcomp p)) =
      StacksBridge.isomPointwiseToBase
        (((HodgeAtoms.schemeStackMap (e₀ ≫ f)).vcomp a).vcomp p)
        (((HodgeAtoms.schemeStackMap (e₀ ≫ f)).vcomp b).vcomp p) := by
    ext V x
    obtain ⟨v, k⟩ := x
    show (StacksBridge.isomPointwiseToBase _ _).app V (iso.hom.app V ⟨v, k⟩) =
      (StacksBridge.isomPointwiseToBase _ _).app V ⟨v, k⟩
    rw [hisodef, isomPointwiseIsoOfIso_apply, StacksBridge.isomPointwiseToBase_app,
      StacksBridge.isomPointwiseToBase_app]
  set t := hP.lift (CategoryTheory.yoneda.map e₀ ≫ z) (𝟙 _) hw with htdef
  set t' := t ≫ iso.inv with ht'def
  have ht'base : t' ≫ StacksBridge.isomPointwiseToBase
      (((HodgeAtoms.schemeStackMap (e₀ ≫ f)).vcomp a).vcomp p)
      (((HodgeAtoms.schemeStackMap (e₀ ≫ f)).vcomp b).vcomp p) = 𝟙 _ := by
    rw [ht'def, Category.assoc, ← h1, Iso.inv_hom_id_assoc]
    exact hP.lift_snd _ _ hw
  obtain ⟨⟨q, k⟩, hx⟩ : ∃ x, CategoryTheory.yonedaEquiv t' = x := ⟨_, rfl⟩
  have hq : q = 𝟙 W := by
    have h2 := congrArg CategoryTheory.yonedaEquiv ht'base
    rw [CategoryTheory.yonedaEquiv_comp, hx, StacksBridge.isomPointwiseToBase_app] at h2
    exact h2
  subst hq
  obtain ⟨Θ, hΘ⟩ := exists_iso_strongTransIsoCompAt_mapObj_id _ _ k
  refine ⟨W, e₀, e₀ ≫ f, s, hEt, he₀surj, σ, Θ, ?_⟩
  have ht'' : isomPointwisePoint Θ = t' := by
    rw [isomPointwisePoint_def, hΘ, ← hx]
    exact CategoryTheory.yonedaEquiv.symm_apply_apply t'
  rw [ht'', ht'def, Category.assoc, Iso.inv_hom_id_assoc]
  exact hP.lift_fst _ _ hw

end HodgeAtoms.Stack
