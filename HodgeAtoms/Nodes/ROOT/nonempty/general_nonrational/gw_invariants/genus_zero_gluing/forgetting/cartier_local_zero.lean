module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.projective_bundle_test_point_arrow_public.projectiveBundlePoint
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.cartier_etale_ext
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_source_descent_cover_finite.atlas_local_lift
import HodgeAtoms.Nodes.«def».chow.stack_deformation_base_change.centre_ideal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_affine_chart_comparison_exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.chart_section_pullback.stack_coherence
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.cochain_transfer.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.quotient_chart.etale_chart
import TauCeti.AlgebraicGeometry.Sites.Etale.Subcanonical
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.PullbackCarrier

public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack


open TauCeti.SheafOfModules (ringCatSheaf)
set_option quotPrecheck false
local notation "Mod(" A ")" => SheafOfModules.{1} (ringCatSheaf
  (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor A)))

/-- For a closed immersion into a Deligne–Mumford stack, the assertion that a module morphism vanishes precisely on tests factoring through the immersion descends from étale neighbourhoods of scheme charts. -/
@[blueprint "HodgeAtoms.Stack.forgettingCartier_local_zero"]
theorem forgettingCartier_local_zero {X Y : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (j : StackInGroupoids.Hom Y X) (hj : IsClosedImmersion j)
    {M N : Mod(X)} (f : M ⟶ N)
    (h : ∀ (U : Scheme.{0}) (q : StackInGroupoids.Hom (schemeStack U) X),
      IsRepresentableWith (HoldsViaSome @Etale) q → ∀ u : U,
      ∃ (V : Scheme.{0}) (b : V ⟶ U), Etale b ∧ u ∈ Set.range b.base ∧
        let v := (schemeStackMap b).vcomp q
        ∀ (T : Scheme.{0}) (z : T ⟶ V),
          let w := (schemeStackMap z).vcomp v
          (dmModulePullback w hX (schemeStack_isDeligneMumford T)).map f = 0 ↔
            (j.app ⟨op T⟩).toFunctor.essImage
              ((w.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩)) :
    ∀ (T : Scheme.{0}) (x : X.toSchPseudofunctor.obj ⟨op T⟩),
      (dmModulePullback (projectiveBundlePoint
        (⟨T,x⟩ : X.toSchPseudofunctor.CoGrothendieck))
        hX (schemeStack_isDeligneMumford T)).map f = 0 ↔
        (j.app ⟨op T⟩).toFunctor.essImage x := by
  intro T x
  let tx : StackInGroupoids.Hom (schemeStack T) X :=
    projectiveBundlePoint (⟨T, x⟩ : X.toSchPseudofunctor.CoGrothendieck)
  -- Step 1: Identify `(tx.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩` with `x`.
  have htx_id : Nonempty ((tx.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩ ≅ x) :=
    ⟨(Cat.Hom.toNatIso (X.toSchPseudofunctor.mapId ⟨op T⟩)).app x⟩
  -- Step 2: Pull the closed immersion `j` back along `tx` to a closed subscheme `i : Z ⟶ T`.
  obtain ⟨Z, i, k, hi, hcart⟩ := exists_scheme_closed_chart j hj tx
  have hmono_i : Mono i := ((AlgebraicGeometry.IsClosedImmersion.iff_isFinite_and_mono i).mp hi).2
  have hfac_T : (∃ s : T ⟶ Z, s ≫ i = 𝟙 T) ↔ (j.app ⟨op T⟩).toFunctor.essImage x := by
    refine (chartFactors hcart (𝟙 T)).trans ?_
    obtain ⟨e⟩ := htx_id
    constructor
    · rintro ⟨y, ⟨ey⟩⟩
      exact ⟨y, ⟨ey ≪≫ e⟩⟩
    · rintro ⟨y, ⟨ey⟩⟩
      exact ⟨y, ⟨ey ≪≫ e.symm⟩⟩
  -- Step 3: For each point `t : T`, build an étale neighbourhood `r : W ⟶ T` over which
  -- pullback vanishing of `f` is equivalent to `r` factoring through `i : Z ⟶ T`.
  obtain ⟨U, q, hqEt, hqSurj⟩ := hX.exists_etale_atlas
  have hcover : ∀ t : T, ∃ (W : Scheme.{0}) (r : W ⟶ T),
      Etale r ∧ (∃ w₀ : W, r w₀ = t) ∧
      ((dmModulePullback (schemeStackMap r) (schemeStack_isDeligneMumford T)
          (schemeStack_isDeligneMumford W)).map
          ((dmModulePullback tx hX (schemeStack_isDeligneMumford T)).map f) = 0 ↔
        ∃ s : W ⟶ Z, s ≫ i = r) := by
    intro t
    obtain ⟨A, a, c, _, haEt, ⟨a₀, ha₀⟩, ⟨η⟩⟩ :=
      exists_affine_etale_lift_through_atlas q hqEt hqSurj tx t
    obtain ⟨V, b, hbEt, ⟨v₀, hv₀⟩, hV⟩ := h U q hqEt (c a₀)
    let W : Scheme.{0} := Limits.pullback c b
    let p₁ : W ⟶ A := Limits.pullback.fst c b
    let p₂ : W ⟶ V := Limits.pullback.snd c b
    have : Etale a := haEt
    have : Etale b := hbEt
    have : Etale p₁ := inferInstance
    let r : W ⟶ T := p₁ ≫ a
    have hrEt : Etale r := inferInstance
    obtain ⟨w₀, hw₁, _⟩ :=
      AlgebraicGeometry.Scheme.Pullback.exists_preimage_pullback (f := c) (g := b) a₀ v₀ hv₀.symm
    have hrw₀ : r w₀ = t := by
      change a (p₁ w₀) = t
      rw [hw₁, ha₀]
    let w : StackInGroupoids.Hom (schemeStack W) X :=
      (schemeStackMap p₂).vcomp ((schemeStackMap b).vcomp q)
    have hcomp_r : (schemeStackMap r).vcomp tx =
        ((schemeStackMap p₁).vcomp (schemeStackMap a)).vcomp tx :=
      congrArg (fun m => Pseudofunctor.StrongTrans.vcomp m tx) (schemeStackMap_comp_eq p₁ a)
    have hcomp_pb : ((schemeStackMap p₁).vcomp (schemeStackMap c)).vcomp q =
        ((schemeStackMap p₂).vcomp (schemeStackMap b)).vcomp q := by
      have h1 : (schemeStackMap p₁).vcomp (schemeStackMap c) = schemeStackMap (p₁ ≫ c) :=
        (schemeStackMap_comp_eq p₁ c).symm
      have h2 : (schemeStackMap p₂).vcomp (schemeStackMap b) = schemeStackMap (p₂ ≫ b) :=
        (schemeStackMap_comp_eq p₂ b).symm
      rw [h1, h2, Limits.pullback.condition]
    let α : @Iso ((schemeStack W).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory ((schemeStackMap r).vcomp tx) w :=
      eqToIso hcomp_r ≪≫
        Pseudofunctor.StrongTrans.associator (schemeStackMap p₁) (schemeStackMap a) tx ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) (schemeStackMap p₁) η ≪≫
        (Pseudofunctor.StrongTrans.associator (schemeStackMap p₁) (schemeStackMap c) q).symm ≪≫
        eqToIso hcomp_pb ≪≫
        Pseudofunctor.StrongTrans.associator (schemeStackMap p₂) (schemeStackMap b) q
    let eMod : dmModulePullback tx hX (schemeStack_isDeligneMumford T) ⋙
        dmModulePullback (schemeStackMap r) (schemeStack_isDeligneMumford T)
          (schemeStack_isDeligneMumford W) ≅
        dmModulePullback w hX (schemeStack_isDeligneMumford W) :=
      dmModulePullbackComp (schemeStackMap r) tx (schemeStack_isDeligneMumford W)
        (schemeStack_isDeligneMumford T) hX ≪≫
      etalePullbackTwoIso hX (schemeStack_isDeligneMumford W) α
    have hmod_iff :
        (dmModulePullback (schemeStackMap r) (schemeStack_isDeligneMumford T)
            (schemeStack_isDeligneMumford W)).map
            ((dmModulePullback tx hX (schemeStack_isDeligneMumford T)).map f) = 0 ↔
          (dmModulePullback w hX (schemeStack_isDeligneMumford W)).map f = 0 := by
      have hnat := eMod.hom.naturality f
      constructor
      · intro h0
        have h1 : eMod.hom.app M ≫
            (dmModulePullback w hX (schemeStack_isDeligneMumford W)).map f = 0 := by
          rw [← hnat]
          change (dmModulePullback (schemeStackMap r) (schemeStack_isDeligneMumford T)
              (schemeStack_isDeligneMumford W)).map
              ((dmModulePullback tx hX (schemeStack_isDeligneMumford T)).map f) ≫
            eMod.hom.app N = 0
          rw [h0, Limits.zero_comp]
        have h2 := congrArg (eMod.inv.app M ≫ ·) h1
        simpa [Category.assoc] using h2
      · intro h0
        have h1 : (dmModulePullback (schemeStackMap r) (schemeStack_isDeligneMumford T)
              (schemeStack_isDeligneMumford W)).map
              ((dmModulePullback tx hX (schemeStack_isDeligneMumford T)).map f) ≫
            eMod.hom.app N = 0 := by
          change (dmModulePullback tx hX (schemeStack_isDeligneMumford T) ⋙
              dmModulePullback (schemeStackMap r) (schemeStack_isDeligneMumford T)
                (schemeStack_isDeligneMumford W)).map f ≫ eMod.hom.app N = 0
          rw [hnat, h0, Limits.comp_zero]
        have h2 := congrArg (· ≫ eMod.inv.app N) h1
        simpa [Category.assoc] using h2
    have hess_iff :
        (j.app ⟨op W⟩).toFunctor.essImage ((w.app ⟨op W⟩).toFunctor.obj ⟨⟨𝟙 W⟩⟩) ↔
          (j.app ⟨op W⟩).toFunctor.essImage ((tx.app ⟨op W⟩).toFunctor.obj ⟨⟨r⟩⟩) := by
      let β := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp α ⟨op W⟩)).app ⟨⟨𝟙 W⟩⟩
      have hsrc : (((schemeStackMap r).vcomp tx).app ⟨op W⟩).toFunctor.obj ⟨⟨𝟙 W⟩⟩ =
          (tx.app ⟨op W⟩).toFunctor.obj ⟨⟨r⟩⟩ := by
        change (tx.app ⟨op W⟩).toFunctor.obj
          (((schemeStackMap r).app ⟨op W⟩).toFunctor.obj ⟨⟨𝟙 W⟩⟩) = _
        rw [schemeStackMap_app_id r]
      let β' : (tx.app ⟨op W⟩).toFunctor.obj ⟨⟨r⟩⟩ ≅ (w.app ⟨op W⟩).toFunctor.obj ⟨⟨𝟙 W⟩⟩ :=
        eqToIso hsrc.symm ≪≫ β
      constructor
      · rintro ⟨y, ⟨ey⟩⟩
        exact ⟨y, ⟨ey ≪≫ β'.symm⟩⟩
      · rintro ⟨y, ⟨ey⟩⟩
        exact ⟨y, ⟨ey ≪≫ β'⟩⟩
    refine ⟨W, r, hrEt, ⟨w₀, hrw₀⟩, ?_⟩
    exact hmod_iff.trans ((hV W p₂).trans (hess_iff.trans (chartFactors hcart r).symm))
  -- Extract the covering family over `T`.
  let W : T → Scheme.{0} := fun t => (hcover t).choose
  let r : ∀ t : T, W t ⟶ T := fun t => (hcover t).choose_spec.choose
  have hrEt : ∀ t : T, Etale (r t) := fun t => (hcover t).choose_spec.choose_spec.1
  let w₀ : ∀ t : T, W t := fun t => (hcover t).choose_spec.choose_spec.2.1.choose
  have hw₀ : ∀ t : T, r t (w₀ t) = t :=
    fun t => (hcover t).choose_spec.choose_spec.2.1.choose_spec
  have hiff : ∀ t : T,
      (dmModulePullback (schemeStackMap (r t)) (schemeStack_isDeligneMumford T)
          (schemeStack_isDeligneMumford (W t))).map
          ((dmModulePullback tx hX (schemeStack_isDeligneMumford T)).map f) = 0 ↔
        ∃ s : W t ⟶ Z, s ≫ i = r t :=
    fun t => (hcover t).choose_spec.choose_spec.2.2
  constructor
  · -- Forward direction: descend local factorizations `s_t : W t ⟶ Z` to `T ⟶ Z`.
    intro hzero
    have hloc : ∀ t : T, ∃ s : W t ⟶ Z, s ≫ i = r t := by
      intro t
      apply (hiff t).mp
      have := dmModulePullback_additive (schemeStackMap (r t))
        (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford (W t))
      rw [hzero, Functor.map_zero]
    let R : Presieve T := Presieve.ofArrows W r
    have hR_precov : R ∈ Scheme.precoverage @Etale T :=
      (Scheme.ofArrows_mem_precoverage_iff @Etale).mpr ⟨fun t => ⟨t, w₀ t, hw₀ t⟩, hrEt⟩
    have hR_top : Sieve.generate R ∈ Scheme.etaleTopology.{0} T :=
      Precoverage.generate_mem_toGrothendieck hR_precov
    have hshZ : Presieve.IsSheafFor (yoneda.obj Z) R :=
      (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable
        (J := Scheme.etaleTopology.{0}) (yoneda.obj Z)).isSheafFor R hR_top
    have hshT : Presieve.IsSheafFor (yoneda.obj T) R :=
      (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable
        (J := Scheme.etaleTopology.{0}) (yoneda.obj T)).isSheafFor R hR_top
    have hex : ∀ ⦃A : Scheme.{0}⦄ (g : A ⟶ T), R g → ∃ s : A ⟶ Z, s ≫ i = g := by
      rintro A g ⟨t⟩
      exact hloc t
    let fam : Presieve.FamilyOfElements (yoneda.obj Z) R :=
      fun _ g hg => (hex g hg).choose
    have hfam : ∀ ⦃A : Scheme.{0}⦄ (g : A ⟶ T) (hg : R g), fam g hg ≫ i = g :=
      fun _ g hg => (hex g hg).choose_spec
    have hcompat : fam.Compatible := by
      intro Y₁ Y₂ S' g₁ g₂ f₁ f₂ h₁ h₂ heq
      change g₁ ≫ fam f₁ h₁ = g₂ ≫ fam f₂ h₂
      apply (cancel_mono i).mp
      rw [Category.assoc, hfam f₁ h₁, Category.assoc, hfam f₂ h₂, heq]
    let s : T ⟶ Z := hshZ.amalgamate fam hcompat
    have hs : s ≫ i = 𝟙 T := by
      apply hshT.isSeparatedFor.ext
      intro A g hg
      change g ≫ (s ≫ i) = g ≫ 𝟙 T
      rw [← Category.assoc]
      have hglue : g ≫ s = fam g hg := hshZ.valid_glue hcompat g hg
      rw [hglue, hfam g hg, Category.comp_id]
    exact hfac_T.mp ⟨s, hs⟩
  · -- Backward direction: descend vanishing along the étale cover `r : W t ⟶ T`.
    intro hx
    obtain ⟨s, hs⟩ := hfac_T.mpr hx
    have hcov := relativeDmCotangentAffineChart_jointEtaleCharts_coversTop W r hrEt w₀ hw₀
    refine forgettingCartier_etale_ext (schemeStack_isDeligneMumford T)
      ((dmModulePullback tx hX (schemeStack_isDeligneMumford T)).map f) 0
      W (fun t => schemeStackMap (r t))
      (fun t => schemeMap_isRepresentableWith (r t) (hrEt t)) hcov (fun t => ?_)
    have := dmModulePullback_additive (schemeStackMap (r t))
      (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford (W t))
    have hzero_t : (dmModulePullback (schemeStackMap (r t)) (schemeStack_isDeligneMumford T)
        (schemeStack_isDeligneMumford (W t))).map
        ((dmModulePullback tx hX (schemeStack_isDeligneMumford T)).map f) = 0 :=
      (hiff t).mpr ⟨r t ≫ s, by rw [Category.assoc, hs, Category.comp_id]⟩
    change (dmModulePullback (schemeStackMap (r t)) (schemeStack_isDeligneMumford T)
        (schemeStack_isDeligneMumford (W t))).map
        ((dmModulePullback tx hX (schemeStack_isDeligneMumford T)).map f) =
      (dmModulePullback (schemeStackMap (r t)) (schemeStack_isDeligneMumford T)
        (schemeStack_isDeligneMumford (W t))).map 0
    rw [hzero_t, Functor.map_zero]

end HodgeAtoms.Stack
