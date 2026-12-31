module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.scheme_chart_to_big_flat
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.stack_big_flat_site
public import Mathlib.CategoryTheory.Sites.Sheaf
public import Mathlib.CategoryTheory.Sites.Limits
public import Mathlib.CategoryTheory.Limits.Types.Colimits
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_topology
import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
import Mathlib.CategoryTheory.Functor.KanExtension.Preserves
import Mathlib.CategoryTheory.Sites.LocallyBijective
import Mathlib.CategoryTheory.Sites.Localization
import Mathlib.CategoryTheory.Sites.Equivalence
import Mathlib.CategoryTheory.Sites.DenseSubsite.InducedTopology
import Mathlib.CategoryTheory.Limits.FunctorToTypes
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.CategoryTheory.Limits.Preserves.Basic
import Mathlib.CategoryTheory.Sites.Over
import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
import TauCeti.CategoryTheory.Sites.LocallyBijective
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_is_algebraic_space
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_fst_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_product
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.underlying_presheaf_overlap_pullback
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_is_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_projection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_small_site_top_fppf_char

noncomputable section

open CategoryTheory Opposite AlgebraicGeometry CategoryTheory.Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory

namespace HodgeAtoms.Stack

universe w

attribute [local instance] CategoryTheory.uliftCategory

set_option backward.isDefEq.respectTransparency false in
/-- If a presheaf-valued functor `H` preserves binary products and pullbacks, agrees with
representables on a full subcategory `p : E ⥤ C` via `θ : q ⋙ yoneda ≅ p ⋙ H`, and every
section of `H` lifts locally along `K` to a chart in `E`, then the sheafified left Kan
extension of `q ⋙ yoneda` along `p` preserves binary products and pullbacks. -/
private theorem lan_preserves_limits_of_local_lift {C D E : Type w}
    [Category.{w} C] [Category.{w} D] [Category.{w} E]
    (K : GrothendieckTopology D) (p : E ⥤ C) [p.Full] (q : E ⥤ D)
    (H : C ⥤ Dᵒᵖ ⥤ Type w)
    [HasBinaryProducts C] [HasPullbacks C]
    [PreservesLimitsOfShape (Discrete WalkingPair) H]
    [PreservesLimitsOfShape WalkingCospan H]
    (θ : q ⋙ yoneda ≅ p ⋙ H)
    (hLift : ∀ (W : C) (Y : D) (s : (H.obj W).obj (op Y)),
      ∃ R : Sieve Y, R ∈ K Y ∧
        ∀ (Y' : D) (g : Y' ⟶ Y), R.arrows g →
          ∃ (e : E) (a : p.obj e ⟶ W) (y : Y' ⟶ q.obj e),
            (H.map a).app (op Y') ((θ.hom.app e).app (op Y') y) = (H.obj W).map g.op s) :
    let u := p.leftKanExtension ((q ⋙ yoneda) ⋙ presheafToSheaf K (Type w))
    PreservesLimitsOfShape (Discrete WalkingPair) u ∧
      PreservesLimitsOfShape WalkingCospan u := by
  intro u
  let R := p.leftKanExtension (q ⋙ yoneda)
  let η : q ⋙ yoneda ⟶ p ⋙ R := p.leftKanExtensionUnit (q ⋙ yoneda)
  let Φ : R ⟶ H := R.descOfIsLeftKanExtension η H θ.hom
  have hΦ_fac : η ≫ Functor.whiskerLeft p Φ = θ.hom :=
    R.descOfIsLeftKanExtension_fac η H θ.hom
  have hΦ_app : ∀ (e : E) (Y : Dᵒᵖ) (y : (yoneda.obj (q.obj e)).obj Y),
      (Φ.app (p.obj e)).app Y ((η.app e).app Y y) = (θ.hom.app e).app Y y := by
    intro e Y y
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (NatTrans.congr_app hΦ_fac e) Y) y
  have hΦ_nat : ∀ {W₁ W₂ : C} (a : W₁ ⟶ W₂) (Y : Dᵒᵖ) (z : (R.obj W₁).obj Y),
      (Φ.app W₂).app Y ((R.map a).app Y z) = (H.map a).app Y ((Φ.app W₁).app Y z) := by
    intro W₁ W₂ a Y z
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (Φ.naturality a) Y) z
  have hLocIso : ∀ c : C, IsIso ((presheafToSheaf K (Type w)).map (Φ.app c)) := by
    intro c
    have : Presheaf.IsLocallySurjective K (Φ.app c) := by
      constructor
      intro Y s
      obtain ⟨S, hS, hs⟩ := hLift c Y s
      refine K.superset_covering ?_ hS
      intro Y' g hg
      obtain ⟨e, a, y, hay⟩ := hs Y' g hg
      refine ⟨(R.map a).app (op Y') ((η.app e).app (op Y') y), ?_⟩
      rw [hΦ_nat a (op Y'), hΦ_app e (op Y') y, hay]
    have : Presheaf.IsLocallyInjective K (Φ.app c) := by
      constructor
      intro Y x₁ x₂ hx
      rcases Y with ⟨Y⟩
      let B := CostructuredArrow.proj p c ⋙ q ⋙ yoneda
      let iso : R.obj c ≅ colimit B := p.leftKanExtensionObjIsoColimit (q ⋙ yoneda) c
      have hrep : ∀ x : (R.obj c).obj (op Y),
          ∃ (e : E) (a : p.obj e ⟶ c) (f : Y ⟶ q.obj e),
            (R.map a).app (op Y) ((η.app e).app (op Y) f) = x := by
        intro x
        obtain ⟨j, f, hf⟩ := FunctorToTypes.jointly_surjective' B (op Y) (iso.hom.app (op Y) x)
        refine ⟨j.left, j.hom, f, ?_⟩
        have hleg : η.app j.left ≫ R.map j.hom ≫ iso.hom = colimit.ι B j :=
          p.leftKanExtensionUnit_leftKanExtension_map_leftKanExtensionObjIsoColimit_hom
            (q ⋙ yoneda) c j
        have h1 : iso.hom.app (op Y) ((R.map j.hom).app (op Y) ((η.app j.left).app (op Y) f)) =
            iso.hom.app (op Y) x := by
          have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app hleg (op Y)) f
          simpa [Category.assoc] using h2.trans hf.symm
        have h3 := congrArg (iso.inv.app (op Y)) h1
        have hinv : ∀ z : (R.obj c).obj (op Y), iso.inv.app (op Y) (iso.hom.app (op Y) z) = z :=
          fun z => by simp
        rwa [hinv, hinv] at h3
      obtain ⟨e₁, a₁, f₁, hf₁⟩ := hrep x₁
      obtain ⟨e₂, a₂, f₂, hf₂⟩ := hrep x₂
      let s₁ : (H.obj (p.obj e₁)).obj (op Y) := (θ.hom.app e₁).app (op Y) f₁
      let s₂ : (H.obj (p.obj e₂)).obj (op Y) := (θ.hom.app e₂).app (op Y) f₂
      have hs_eq : (H.map a₁).app (op Y) s₁ = (H.map a₂).app (op Y) s₂ := by
        calc (H.map a₁).app (op Y) s₁
            = (Φ.app c).app (op Y) ((R.map a₁).app (op Y) ((η.app e₁).app (op Y) f₁)) := by
              rw [hΦ_nat, hΦ_app]
          _ = (Φ.app c).app (op Y) x₁ := by rw [hf₁]
          _ = (Φ.app c).app (op Y) x₂ := hx
          _ = (Φ.app c).app (op Y) ((R.map a₂).app (op Y) ((η.app e₂).app (op Y) f₂)) := by rw [hf₂]
          _ = (H.map a₂).app (op Y) s₂ := by rw [hΦ_nat, hΦ_app]
      let P := pullback a₁ a₂
      let π₁ : P ⟶ p.obj e₁ := pullback.fst a₁ a₂
      let π₂ : P ⟶ p.obj e₂ := pullback.snd a₁ a₂
      have hPbY : IsPullback ((H.map π₁).app (op Y)) ((H.map π₂).app (op Y))
          ((H.map a₁).app (op Y)) ((H.map a₂).app (op Y)) :=
        (IsPullback.of_hasPullback a₁ a₂).map (H ⋙ (evaluation Dᵒᵖ (Type w)).obj (op Y))
      obtain ⟨s₁₂, hs₁₂_1, hs₁₂_2⟩ := ((Types.isPullback_iff _ _ _ _).1 hPbY).2.2 s₁ s₂ hs_eq
      obtain ⟨S, hS, hSlift⟩ := hLift P Y s₁₂
      refine K.superset_covering ?_ hS
      intro Y' g hg
      obtain ⟨e₃, d, f₃, hd⟩ := hSlift Y' g hg
      let r₁ : e₃ ⟶ e₁ := p.preimage (d ≫ π₁)
      let r₂ : e₃ ⟶ e₂ := p.preimage (d ≫ π₂)
      have hr₁ : p.map r₁ = d ≫ π₁ := p.map_preimage _
      have hr₂ : p.map r₂ = d ≫ π₂ := p.map_preimage _
      have hcomm : p.map r₁ ≫ a₁ = p.map r₂ ≫ a₂ := by
        rw [hr₁, hr₂, Category.assoc, Category.assoc, pullback.condition]
      have hf₃_1 : f₃ ≫ q.map r₁ = g ≫ f₁ := by
        have hθ := ConcreteCategory.congr_hom
          (NatTrans.congr_app (θ.hom.naturality r₁) (op Y')) f₃
        have h1 : (θ.hom.app e₁).app (op Y') (f₃ ≫ q.map r₁) =
            (H.map (p.map r₁)).app (op Y') ((θ.hom.app e₃).app (op Y') f₃) := hθ
        have h2 : (H.map (p.map r₁)).app (op Y') ((θ.hom.app e₃).app (op Y') f₃) =
            (H.obj (p.obj e₁)).map g.op s₁ := by
          rw [hr₁, H.map_comp, NatTrans.comp_app, types_comp_apply, hd,
            NatTrans.naturality_apply (H.map π₁) g.op s₁₂, hs₁₂_1]
        have h3 : (H.obj (p.obj e₁)).map g.op s₁ =
            (θ.hom.app e₁).app (op Y') (g ≫ f₁) :=
          (NatTrans.naturality_apply (θ.hom.app e₁) g.op f₁).symm
        have heq := h1.trans (h2.trans h3)
        have hinv := congrArg ((θ.inv.app e₁).app (op Y')) heq
        have hcancel : ∀ z : Y' ⟶ q.obj e₁,
            (θ.inv.app e₁).app (op Y') ((θ.hom.app e₁).app (op Y') z) = z := fun z =>
          ConcreteCategory.congr_hom
            (NatTrans.congr_app (NatTrans.congr_app θ.hom_inv_id e₁) (op Y')) z
        rwa [hcancel, hcancel] at hinv
      have hf₃_2 : f₃ ≫ q.map r₂ = g ≫ f₂ := by
        have hθ := ConcreteCategory.congr_hom
          (NatTrans.congr_app (θ.hom.naturality r₂) (op Y')) f₃
        have h1 : (θ.hom.app e₂).app (op Y') (f₃ ≫ q.map r₂) =
            (H.map (p.map r₂)).app (op Y') ((θ.hom.app e₃).app (op Y') f₃) := hθ
        have h2 : (H.map (p.map r₂)).app (op Y') ((θ.hom.app e₃).app (op Y') f₃) =
            (H.obj (p.obj e₂)).map g.op s₂ := by
          rw [hr₂, H.map_comp, NatTrans.comp_app, types_comp_apply, hd,
            NatTrans.naturality_apply (H.map π₂) g.op s₁₂, hs₁₂_2]
        have h3 : (H.obj (p.obj e₂)).map g.op s₂ =
            (θ.hom.app e₂).app (op Y') (g ≫ f₂) :=
          (NatTrans.naturality_apply (θ.hom.app e₂) g.op f₂).symm
        have heq := h1.trans (h2.trans h3)
        have hinv := congrArg ((θ.inv.app e₂).app (op Y')) heq
        have hcancel : ∀ z : Y' ⟶ q.obj e₂,
            (θ.inv.app e₂).app (op Y') ((θ.hom.app e₂).app (op Y') z) = z := fun z =>
          ConcreteCategory.congr_hom
            (NatTrans.congr_app (NatTrans.congr_app θ.hom_inv_id e₂) (op Y')) z
        rwa [hcancel, hcancel] at hinv
      show (R.obj c).map g.op x₁ = (R.obj c).map g.op x₂
      have hη1 : (η.app e₁).app (op Y') (f₃ ≫ q.map r₁) =
          (R.map (p.map r₁)).app (op Y') ((η.app e₃).app (op Y') f₃) :=
        ConcreteCategory.congr_hom (NatTrans.congr_app (η.naturality r₁) (op Y')) f₃
      have hη2 : (η.app e₂).app (op Y') (f₃ ≫ q.map r₂) =
          (R.map (p.map r₂)).app (op Y') ((η.app e₃).app (op Y') f₃) :=
        ConcreteCategory.congr_hom (NatTrans.congr_app (η.naturality r₂) (op Y')) f₃
      have hηg1 : (R.obj (p.obj e₁)).map g.op ((η.app e₁).app (op Y) f₁) =
          (η.app e₁).app (op Y') (g ≫ f₁) :=
        (NatTrans.naturality_apply (η.app e₁) g.op f₁).symm
      have hηg2 : (η.app e₂).app (op Y') (g ≫ f₂) =
          (R.obj (p.obj e₂)).map g.op ((η.app e₂).app (op Y) f₂) :=
        NatTrans.naturality_apply (η.app e₂) g.op f₂
      calc (R.obj c).map g.op x₁
          = (R.obj c).map g.op ((R.map a₁).app (op Y) ((η.app e₁).app (op Y) f₁)) := by rw [hf₁]
        _ = (R.map a₁).app (op Y') ((R.obj (p.obj e₁)).map g.op ((η.app e₁).app (op Y) f₁)) :=
            (NatTrans.naturality_apply (R.map a₁) g.op _).symm
        _ = (R.map a₁).app (op Y') ((η.app e₁).app (op Y') (g ≫ f₁)) :=
            congrArg ((R.map a₁).app (op Y')) hηg1
        _ = (R.map a₁).app (op Y') ((η.app e₁).app (op Y') (f₃ ≫ q.map r₁)) := by rw [hf₃_1]
        _ = (R.map a₁).app (op Y') ((R.map (p.map r₁)).app (op Y') ((η.app e₃).app (op Y') f₃)) := by
            rw [hη1]
        _ = (R.map (p.map r₁ ≫ a₁)).app (op Y') ((η.app e₃).app (op Y') f₃) := by
            rw [R.map_comp, NatTrans.comp_app, types_comp_apply]
        _ = (R.map (p.map r₂ ≫ a₂)).app (op Y') ((η.app e₃).app (op Y') f₃) := by rw [hcomm]
        _ = (R.map a₂).app (op Y') ((R.map (p.map r₂)).app (op Y') ((η.app e₃).app (op Y') f₃)) := by
            rw [R.map_comp, NatTrans.comp_app, types_comp_apply]
        _ = (R.map a₂).app (op Y') ((η.app e₂).app (op Y') (f₃ ≫ q.map r₂)) := by rw [hη2]
        _ = (R.map a₂).app (op Y') ((η.app e₂).app (op Y') (g ≫ f₂)) := by rw [hf₃_2]
        _ = (R.map a₂).app (op Y') ((R.obj (p.obj e₂)).map g.op ((η.app e₂).app (op Y) f₂)) :=
            congrArg ((R.map a₂).app (op Y')) hηg2
        _ = (R.obj c).map g.op ((R.map a₂).app (op Y) ((η.app e₂).app (op Y) f₂)) :=
            NatTrans.naturality_apply (R.map a₂) g.op _
        _ = (R.obj c).map g.op x₂ := by rw [hf₂]
    have : K.WEqualsLocallyBijective (Type w) :=
      GrothendieckTopology.wEqualsLocallyBijective_type_max.{w, w, w} K
    exact (K.W_iff_isIso_map_of_adjunction (sheafificationAdjunction K (Type w)) (Φ.app c)).1
      (K.W_of_isLocallyBijective (Φ.app c))
  have : ∀ c : C, IsIso ((Functor.whiskerRight Φ (presheafToSheaf K (Type w))).app c) :=
    fun c => hLocIso c
  have : IsIso (Functor.whiskerRight Φ (presheafToSheaf K (Type w))) :=
    NatIso.isIso_of_isIso_app _
  let e₁ : R ⋙ presheafToSheaf K (Type w) ≅ u :=
    Functor.leftKanExtensionCompIsoOfPreserves (presheafToSheaf K (Type w)) (q ⋙ yoneda) p
  let e₂ : R ⋙ presheafToSheaf K (Type w) ≅ H ⋙ presheafToSheaf K (Type w) :=
    asIso (Functor.whiskerRight Φ (presheafToSheaf K (Type w)))
  let e : H ⋙ presheafToSheaf K (Type w) ≅ u := e₂.symm ≪≫ e₁
  have : PreservesLimitsOfShape (Discrete WalkingPair) (H ⋙ presheafToSheaf K (Type w)) :=
    comp_preservesLimitsOfShape H (presheafToSheaf K (Type w))
  have : PreservesLimitsOfShape WalkingCospan (H ⋙ presheafToSheaf K (Type w)) :=
    comp_preservesLimitsOfShape H (presheafToSheaf K (Type w))
  exact ⟨preservesLimitsOfShape_of_natIso e, preservesLimitsOfShape_of_natIso e⟩

set_option backward.isDefEq.respectTransparency false in
/-- Extensionality for dependent chart sections `(s, γ)` over `Z : CoGrothendieck G`. -/
private theorem chartSection_mk_eq
    {G : Pseudofunctor (LocallyDiscrete Scheme.{0}ᵒᵖ) Cat.{0, 1}}
    {c : AlgebraicSpaceEtaleObject G} {Z : Pseudofunctor.CoGrothendieck G}
    {s₁ s₂ : c.V.obj.obj (op Z.base)} (hs : s₁ = s₂)
    {γ₁ : Z.fiber ⟶ (c.v.app ⟨op Z.base⟩).toFunctor.obj (ULift.up (Discrete.mk s₁))}
    {γ₂ : Z.fiber ⟶ (c.v.app ⟨op Z.base⟩).toFunctor.obj (ULift.up (Discrete.mk s₂))}
    (hγ : γ₁ ≫ (c.v.app ⟨op Z.base⟩).toFunctor.map
      (⟨hs⟩ : ULift.up (Discrete.mk s₁) ⟶ ULift.up (Discrete.mk s₂)) = γ₂) :
    (ULift.up.{1} ⟨s₁, γ₁⟩ : ULift.{1} (Σ s : c.V.obj.obj (op Z.base),
      Z.fiber ⟶ (c.v.app ⟨op Z.base⟩).toFunctor.obj (ULift.up (Discrete.mk s)))) =
    ULift.up.{1} ⟨s₂, γ₂⟩ := by
  subst hs
  have hd : (⟨rfl⟩ : ULift.up.{1, 0} (Discrete.mk s₁) ⟶ ULift.up.{1, 0} (Discrete.mk s₁)) =
      𝟙 (ULift.up.{1, 0} (Discrete.mk s₁)) := Discrete.hom_eq
  rw [hd] at hγ
  erw [(c.v.app ⟨op Z.base⟩).toFunctor.map_id, Category.comp_id] at hγ
  subst hγ
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Projection of an equality of dependent chart sections `(s, γ)` to the fiber arrow. -/
private theorem chartSection_eq_snd
    {G : Pseudofunctor (LocallyDiscrete Scheme.{0}ᵒᵖ) Cat.{0, 1}}
    {c : AlgebraicSpaceEtaleObject G} {Z : Pseudofunctor.CoGrothendieck G}
    {s₁ s₂ : c.V.obj.obj (op Z.base)}
    {γ₁ : Z.fiber ⟶ (c.v.app ⟨op Z.base⟩).toFunctor.obj (ULift.up (Discrete.mk s₁))}
    {γ₂ : Z.fiber ⟶ (c.v.app ⟨op Z.base⟩).toFunctor.obj (ULift.up (Discrete.mk s₂))}
    (h : (ULift.up.{1} ⟨s₁, γ₁⟩ : ULift.{1} (Σ s : c.V.obj.obj (op Z.base),
      Z.fiber ⟶ (c.v.app ⟨op Z.base⟩).toFunctor.obj (ULift.up (Discrete.mk s)))) =
      ULift.up.{1} ⟨s₂, γ₂⟩) :
    γ₁ ≫ (c.v.app ⟨op Z.base⟩).toFunctor.map
      (⟨congrArg (fun u => u.down.1) h⟩ :
        ULift.up (Discrete.mk s₁) ⟶ ULift.up (Discrete.mk s₂)) = γ₂ := by
  cases h
  have hd : (⟨rfl⟩ : ULift.up.{1, 0} (Discrete.mk s₁) ⟶ ULift.up.{1, 0} (Discrete.mk s₁)) =
      𝟙 (ULift.up.{1, 0} (Discrete.mk s₁)) := Discrete.hom_eq
  rw [hd]
  erw [(c.v.app ⟨op Z.base⟩).toFunctor.map_id, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
/-- The functor sending an étale algebraic-space chart `(V, v)` of `G` to the presheaf on
`CoGrothendieck G` whose sections over `(U, y)` are pairs `(s ∈ V(U), γ : y ⟶ v(s))`. -/
private def chartSectionFunctor
    (G : Pseudofunctor (LocallyDiscrete Scheme.{0}ᵒᵖ) Cat.{0, 1}) :
    AlgebraicSpaceEtaleObject G ⥤ (Pseudofunctor.CoGrothendieck G)ᵒᵖ ⥤ Type 1 where
  obj c :=
    { obj := fun Z => ULift.{1} (Σ s : c.V.obj.obj (op Z.unop.base),
        Z.unop.fiber ⟶ (c.v.app ⟨op Z.unop.base⟩).toFunctor.obj (ULift.up (Discrete.mk s)))
      map := fun {Z Z'} f => TypeCat.ofHom fun x =>
        ULift.up ⟨c.V.obj.map f.unop.base.op x.down.1,
          f.unop.fiber ≫ (G.map f.unop.base.op.toLoc).toFunctor.map x.down.2 ≫
            (c.v.naturality f.unop.base.op.toLoc).inv.toNatTrans.app
              (ULift.up (Discrete.mk x.down.1))⟩
      map_id := fun Z => by
        apply ConcreteCategory.ext_apply
        rintro ⟨⟨s, γ⟩⟩
        refine chartSection_mk_eq (Functor.map_id_apply c.V.obj (op Z.unop.base) s) ?_
        let T : LocallyDiscrete Scheme.{0}ᵒᵖ := ⟨op Z.unop.base⟩
        change ((G.mapId T).inv.toNatTrans.app Z.unop.fiber ≫
            (G.map (𝟙 T)).toFunctor.map γ ≫
            (c.v.naturality (𝟙 T)).inv.toNatTrans.app
              (ULift.up (Discrete.mk s))) ≫
            (c.v.app T).toFunctor.map _ = γ
        rw [Pseudofunctor.StrongTrans.naturality_id_inv_app]
        have hnat := ((G.mapId T).hom.toNatTrans.naturality γ).symm
        have hcancel : (G.mapId T).inv.toNatTrans.app Z.unop.fiber ≫
            (G.map (𝟙 T)).toFunctor.map γ ≫
            (G.mapId T).hom.toNatTrans.app
              ((c.v.app T).toFunctor.obj (ULift.up (Discrete.mk s))) = γ := by
          rw [← hnat]
          simp
        erw [Category.assoc, Category.assoc, Category.assoc, ← Functor.map_comp]
        have hd : (((ofAlgSpace c.V).toSchPseudofunctor.mapId T).inv.toNatTrans.app
            (ULift.up (Discrete.mk s)) ≫
            (⟨Functor.map_id_apply c.V.obj (op Z.unop.base) s⟩ :
              ULift.up (Discrete.mk (c.V.obj.map (𝟙 (op Z.unop.base)) s)) ⟶
                ULift.up (Discrete.mk s))) =
            𝟙 (ULift.up.{1, 0} (Discrete.mk s)) := Discrete.hom_eq
        rw [hd]
        erw [(c.v.app T).toFunctor.map_id, Category.comp_id]
        exact hcancel
      map_comp := fun {Z Z' Z''} f g => by
        apply ConcreteCategory.ext_apply
        rintro ⟨⟨s, γ⟩⟩
        refine chartSection_mk_eq (Functor.map_comp_apply c.V.obj f.unop.base.op g.unop.base.op s) ?_
        change ((g.unop.fiber ≫
            (G.map g.unop.base.op.toLoc).toFunctor.map f.unop.fiber ≫
            (G.mapComp f.unop.base.op.toLoc g.unop.base.op.toLoc).inv.toNatTrans.app Z.unop.fiber) ≫
            (G.map (f.unop.base.op.toLoc ≫ g.unop.base.op.toLoc)).toFunctor.map γ ≫
            (c.v.naturality (f.unop.base.op.toLoc ≫ g.unop.base.op.toLoc)).inv.toNatTrans.app
              (ULift.up (Discrete.mk s))) ≫
            (c.v.app ⟨op Z''.unop.base⟩).toFunctor.map _ =
          g.unop.fiber ≫
            (G.map g.unop.base.op.toLoc).toFunctor.map
              (f.unop.fiber ≫ (G.map f.unop.base.op.toLoc).toFunctor.map γ ≫
                (c.v.naturality f.unop.base.op.toLoc).inv.toNatTrans.app
                  (ULift.up (Discrete.mk s))) ≫
            (c.v.naturality g.unop.base.op.toLoc).inv.toNatTrans.app
              (ULift.up (Discrete.mk (c.V.obj.map f.unop.base.op s)))
        rw [Pseudofunctor.StrongTrans.naturality_comp_inv_app]
        have hnat := ((G.mapComp f.unop.base.op.toLoc g.unop.base.op.toLoc).hom.toNatTrans.naturality γ).symm
        have hcancel :
            (G.mapComp f.unop.base.op.toLoc g.unop.base.op.toLoc).inv.toNatTrans.app Z.unop.fiber ≫
              (G.map (f.unop.base.op.toLoc ≫ g.unop.base.op.toLoc)).toFunctor.map γ ≫
              (G.mapComp f.unop.base.op.toLoc g.unop.base.op.toLoc).hom.toNatTrans.app
                ((c.v.app ⟨op Z.unop.base⟩).toFunctor.obj (ULift.up (Discrete.mk s))) =
            (G.map g.unop.base.op.toLoc).toFunctor.map
              ((G.map f.unop.base.op.toLoc).toFunctor.map γ) := by
          rw [← hnat]
          simp
        have hd : (((ofAlgSpace c.V).toSchPseudofunctor.mapComp f.unop.base.op.toLoc
              g.unop.base.op.toLoc).inv.toNatTrans.app (ULift.up (Discrete.mk s)) ≫
            (⟨Functor.map_comp_apply c.V.obj f.unop.base.op g.unop.base.op s⟩ :
              ULift.up (Discrete.mk (c.V.obj.map (f.unop.base.op ≫ g.unop.base.op) s)) ⟶
                ULift.up (Discrete.mk (c.V.obj.map g.unop.base.op (c.V.obj.map f.unop.base.op s))))) =
            𝟙 (ULift.up.{1, 0} (Discrete.mk (c.V.obj.map g.unop.base.op
              (c.V.obj.map f.unop.base.op s)))) := Discrete.hom_eq
        simp only [Category.assoc]
        rw [← Functor.map_comp, hd]
        erw [(c.v.app ⟨op Z''.unop.base⟩).toFunctor.map_id, Category.comp_id]
        rw [reassoc_of% hcancel]
        simp only [Functor.map_comp, Category.assoc]
        rfl }
  map {c₁ c₂} m :=
    { app := fun Z => TypeCat.ofHom fun x =>
        ULift.up ⟨m.φ.hom.app (op Z.unop.base) x.down.1,
          x.down.2 ≫ (m.α (op Z.unop.base) x.down.1).hom⟩
      naturality := fun {Z Z'} f => by
        apply ConcreteCategory.ext_apply
        rintro ⟨⟨s, γ⟩⟩
        refine chartSection_mk_eq (NatTrans.naturality_apply m.φ.hom f.unop.base.op s) ?_
        change ((f.unop.fiber ≫ (G.map f.unop.base.op.toLoc).toFunctor.map γ ≫
            (c₁.v.naturality f.unop.base.op.toLoc).inv.toNatTrans.app
              (ULift.up (Discrete.mk s))) ≫
            (m.α (op Z'.unop.base) (c₁.V.obj.map f.unop.base.op s)).hom) ≫
            (c₂.v.app ⟨op Z'.unop.base⟩).toFunctor.map _ =
          f.unop.fiber ≫ (G.map f.unop.base.op.toLoc).toFunctor.map
            (γ ≫ (m.α (op Z.unop.base) s).hom) ≫
            (c₂.v.naturality f.unop.base.op.toLoc).inv.toNatTrans.app
              (ULift.up (Discrete.mk (m.φ.hom.app (op Z.unop.base) s)))
        have hnat := m.α_naturality f.unop.base.op s
        have hinv : (c₁.v.naturality f.unop.base.op.toLoc).inv.toNatTrans.app
              (ULift.up (Discrete.mk s)) ≫
            (m.α (op Z'.unop.base) (c₁.V.obj.map f.unop.base.op s)).hom ≫
            (c₂.v.app ⟨op Z'.unop.base⟩).toFunctor.map
              (⟨NatTrans.naturality_apply m.φ.hom f.unop.base.op s⟩ :
                ULift.up (Discrete.mk (m.φ.hom.app (op Z'.unop.base)
                  (c₁.V.obj.map f.unop.base.op s))) ⟶
                ULift.up (Discrete.mk (c₂.V.obj.map f.unop.base.op
                  (m.φ.hom.app (op Z.unop.base) s)))) =
            (G.map f.unop.base.op.toLoc).toFunctor.map (m.α (op Z.unop.base) s).hom ≫
              (c₂.v.naturality f.unop.base.op.toLoc).inv.toNatTrans.app
                (ULift.up (Discrete.mk (m.φ.hom.app (op Z.unop.base) s))) := by
          apply (cancel_epi ((c₁.v.naturality f.unop.base.op.toLoc).hom.toNatTrans.app
            (ULift.up (Discrete.mk s)))).1
          apply (cancel_mono ((c₂.v.naturality f.unop.base.op.toLoc).hom.toNatTrans.app
            (ULift.up (Discrete.mk (m.φ.hom.app (op Z.unop.base) s))))).1
          have hc1 : (c₁.v.naturality f.unop.base.op.toLoc).hom.toNatTrans.app
                (ULift.up (Discrete.mk s)) ≫
              (c₁.v.naturality f.unop.base.op.toLoc).inv.toNatTrans.app
                (ULift.up (Discrete.mk s)) = 𝟙 _ := by
            simp [← Cat.Hom₂.comp_app]
          have hc2 : (c₂.v.naturality f.unop.base.op.toLoc).inv.toNatTrans.app
                (ULift.up (Discrete.mk (m.φ.hom.app (op Z.unop.base) s))) ≫
              (c₂.v.naturality f.unop.base.op.toLoc).hom.toNatTrans.app
                (ULift.up (Discrete.mk (m.φ.hom.app (op Z.unop.base) s))) = 𝟙 _ := by
            simp [← Cat.Hom₂.comp_app]
          simp only [Category.assoc]
          erw [reassoc_of% hc1, hc2, Category.comp_id]
          exact hnat.symm
        simp only [Functor.map_comp, Category.assoc, hinv] }
  map_id c := by
    apply NatTrans.ext
    funext Z
    apply ConcreteCategory.ext_apply
    rintro ⟨⟨s, γ⟩⟩
    refine chartSection_mk_eq rfl ?_
    have hα : ((𝟙 c : c ⟶ c).α (op Z.unop.base) s).hom = 𝟙 _ := by
      change (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
        (𝟙 c : c ⟶ c).iso ⟨op Z.unop.base⟩)).hom.app (ULift.up (Discrete.mk s)) = 𝟙 _
      rw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
      rfl
    have hd : (⟨rfl⟩ : ULift.up.{1, 0} (Discrete.mk s) ⟶ ULift.up.{1, 0} (Discrete.mk s)) =
        𝟙 (ULift.up.{1, 0} (Discrete.mk s)) := Discrete.hom_eq
    rw [hα, hd]
    erw [(c.v.app ⟨op Z.unop.base⟩).toFunctor.map_id, Category.comp_id, Category.comp_id]
  map_comp {c₁ c₂ c₃} m₁ m₂ := by
    apply NatTrans.ext
    funext Z
    apply ConcreteCategory.ext_apply
    rintro ⟨⟨s, γ⟩⟩
    refine chartSection_mk_eq rfl ?_
    have hd : (⟨rfl⟩ : ULift.up.{1, 0} (Discrete.mk (m₂.φ.hom.app (op Z.unop.base)
        (m₁.φ.hom.app (op Z.unop.base) s))) ⟶ _) =
        𝟙 (ULift.up.{1, 0} (Discrete.mk (m₂.φ.hom.app (op Z.unop.base)
          (m₁.φ.hom.app (op Z.unop.base) s)))) := Discrete.hom_eq
    rw [etaleSiteHom_α_comp m₁ m₂ (op Z.unop.base) s, hd]
    erw [(c₃.v.app ⟨op Z.unop.base⟩).toFunctor.map_id, Category.comp_id]
    exact (Category.assoc _ _ _).symm

set_option backward.isDefEq.respectTransparency false in
/-- The functor lifting `CoGrothendieck F` strictly back to `CoGrothendieck (sliceExtension F)`
via the equivalence `sliceExtensionTotalComparison F`. -/
private def sliceLiftFunctor
    {S : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1}) :
    Pseudofunctor.CoGrothendieck F ⥤ Pseudofunctor.CoGrothendieck (sliceExtension F) :=
  letI := sliceExtensionTotalComparison_isEquivalence F
  let liftObj (Y : Pseudofunctor.CoGrothendieck F) :
      Pseudofunctor.CoGrothendieck (sliceExtension F) := ⟨Y.base.left, ⟨Y, rfl⟩⟩
  let liftMap {Y₁ Y₂ : Pseudofunctor.CoGrothendieck F} (g : Y₁ ⟶ Y₂) :
      liftObj Y₁ ⟶ liftObj Y₂ :=
    (sliceExtensionTotalComparison F).preimage (X := liftObj Y₁) (Y := liftObj Y₂)
      (g : (sliceExtensionTotalComparison F).obj (liftObj Y₁) ⟶
        (sliceExtensionTotalComparison F).obj (liftObj Y₂))
  { obj := liftObj
    map := liftMap
    map_id := fun Y => (sliceExtensionTotalComparison F).map_injective (by
      have h1 : (sliceExtensionTotalComparison F).map (liftMap (𝟙 Y)) = 𝟙 Y :=
        (sliceExtensionTotalComparison F).map_preimage _
      have h2 : (sliceExtensionTotalComparison F).map (𝟙 (liftObj Y)) = 𝟙 Y :=
        (sliceExtensionTotalComparison F).map_id (liftObj Y)
      exact h1.trans h2.symm)
    map_comp := fun f g => (sliceExtensionTotalComparison F).map_injective (by
      have h1 : (sliceExtensionTotalComparison F).map (liftMap (f ≫ g)) = f ≫ g :=
        (sliceExtensionTotalComparison F).map_preimage _
      have h2 : (sliceExtensionTotalComparison F).map (liftMap f) = f :=
        (sliceExtensionTotalComparison F).map_preimage _
      have h3 : (sliceExtensionTotalComparison F).map (liftMap g) = g :=
        (sliceExtensionTotalComparison F).map_preimage _
      rw [(sliceExtensionTotalComparison F).map_comp, h1, h2, h3]) }

private theorem sliceLiftFunctor_comp_obj
    {S : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    (Y : Pseudofunctor.CoGrothendieck F) :
    (sliceExtensionTotalComparison F).obj ((sliceLiftFunctor F).obj Y) = Y := rfl

private theorem sliceLiftFunctor_comp_map
    {S : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    {Y₁ Y₂ : Pseudofunctor.CoGrothendieck F} (g : Y₁ ⟶ Y₂) :
    (sliceExtensionTotalComparison F).map ((sliceLiftFunctor F).map g) =
      eqToHom (sliceLiftFunctor_comp_obj F Y₁) ≫ g ≫
        eqToHom (sliceLiftFunctor_comp_obj F Y₂).symm := by
  let := sliceExtensionTotalComparison_isEquivalence F
  have h1 : eqToHom (sliceLiftFunctor_comp_obj F Y₁) = 𝟙 _ := rfl
  have h2 : eqToHom (sliceLiftFunctor_comp_obj F Y₂).symm = 𝟙 _ := rfl
  erw [h1, h2, Category.id_comp, Category.comp_id]
  exact (sliceExtensionTotalComparison F).map_preimage _

private theorem sliceLiftFunctor_obj_base
    {S : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    (Y : Pseudofunctor.CoGrothendieck F) :
    ((sliceLiftFunctor F).obj Y).base = Y.base.left := rfl

private theorem sliceLiftFunctor_map_base
    {S : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    {Y₁ Y₂ : Pseudofunctor.CoGrothendieck F} (g : Y₁ ⟶ Y₂) :
    ((sliceLiftFunctor F).map g).base ≫ eqToHom (sliceLiftFunctor_obj_base F Y₂) =
      eqToHom (sliceLiftFunctor_obj_base F Y₁) ≫ g.base.left := by
  have hnat := (sliceExtensionTotalComparisonProjection F).hom.naturality
    ((sliceLiftFunctor F).map g)
  have hmap : (sliceExtensionTotalComparison F).map ((sliceLiftFunctor F).map g) = g := by
    let := sliceExtensionTotalComparison_isEquivalence F
    exact (sliceExtensionTotalComparison F).map_preimage _
  have happ1 : (sliceExtensionTotalComparisonProjection F).hom.app
      ((sliceLiftFunctor F).obj Y₁) = 𝟙 _ := rfl
  have happ2 : (sliceExtensionTotalComparisonProjection F).hom.app
      ((sliceLiftFunctor F).obj Y₂) = 𝟙 _ := rfl
  change (totalProj F).map ((sliceExtensionTotalComparison F).map ((sliceLiftFunctor F).map g)) ≫
      (sliceExtensionTotalComparisonProjection F).hom.app ((sliceLiftFunctor F).obj Y₂) =
    (sliceExtensionTotalComparisonProjection F).hom.app ((sliceLiftFunctor F).obj Y₁) ≫
      ((sliceLiftFunctor F).map g).base at hnat
  erw [hmap, happ1, happ2, Category.comp_id, Category.id_comp] at hnat
  have he1 : eqToHom (sliceLiftFunctor_obj_base F Y₁) = 𝟙 _ := rfl
  have he2 : eqToHom (sliceLiftFunctor_obj_base F Y₂) = 𝟙 _ := rfl
  erw [he1, he2, Category.comp_id, Category.id_comp]
  exact hnat.symm

attribute [local irreducible] sliceExtensionTotalComparison in
private theorem schemeChartToBigFlat_obj_eq
    {S : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    (A : SchemeChartEtaleObjectData (sliceExtension F)) :
    (schemeChartToBigFlat F).obj A =
      (sliceExtensionTotalComparison F).obj
        ((schemeChartToBigFlatPrefunctor (sliceExtension F)).obj A) := rfl

attribute [local irreducible] sliceExtensionTotalComparison in
private theorem schemeChartToBigFlat_map_eq
    {S : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    {A B : InducedCategory (AlgebraicSpaceEtaleObject (sliceExtension F))
      (fun A : SchemeChartEtaleObjectData (sliceExtension F) => A.object)}
    (r : A ⟶ B) :
    (schemeChartToBigFlat F).map r =
      eqToHom (schemeChartToBigFlat_obj_eq F A) ≫
        (sliceExtensionTotalComparison F).map
          ((schemeChartToBigFlatPrefunctor (sliceExtension F)).map r) ≫
        eqToHom (schemeChartToBigFlat_obj_eq F B).symm := by
  have h1 : eqToHom (schemeChartToBigFlat_obj_eq F A) = 𝟙 _ := rfl
  have h2 : eqToHom (schemeChartToBigFlat_obj_eq F B).symm = 𝟙 _ := rfl
  erw [h1, h2, Category.id_comp, Category.comp_id]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The chart-section presheaf functor preserves binary products for any Deligne–Mumford stack. -/
private theorem chartSectionFunctor_preservesBinaryProducts
    (X : StackInGroupoids.{0}) (hDM : IsDeligneMumford X) :
    PreservesLimitsOfShape (Discrete WalkingPair) (chartSectionFunctor X.toSchPseudofunctor) := by
  let G := X.toSchPseudofunctor
  refine preservesLimitsOfShape_of_evaluation _ _ fun Z => ?_
  let E := chartSectionFunctor G ⋙ (evaluation (Pseudofunctor.CoGrothendieck G)ᵒᵖ (Type 1)).obj Z
  have : IsGroupoid (G.obj ⟨op Z.unop.base⟩) := X.isGroupoid Z.unop.base
  constructor
  intro K
  let U₁ := K.obj ⟨WalkingPair.left⟩
  let U₂ := K.obj ⟨WalkingPair.right⟩
  have hW := chartFibrePresheaf_isAlgebraicSpace X hDM U₁ U₂
  have hv := compositionRepresentableEtale _ _
    ((isEtaleSpaceHom_iff _).1 (chartFibreFst_isEtale U₁ U₂ hW)) U₁.isEtale
  let P := chartFibreObject hW hv
  let p₁ : P ⟶ U₁ := chartFibreProj₁ hW hv
  let p₂ : P ⟶ U₂ := chartFibreProj₂ hW hv
  have hp₁_α : ∀ (x : P.V.obj.obj (op Z.unop.base)),
      (p₁.α (op Z.unop.base) x).hom = 𝟙 _ := fun x => by
    rw [show p₁.α (op Z.unop.base) x = Iso.refl _ from
      etaleSiteHom_α_ofComponents _ _ _ (op Z.unop.base) x]
    rfl
  have hp₂_α : ∀ (x : P.V.obj.obj (op Z.unop.base)),
      (p₂.α (op Z.unop.base) x).hom = x.iso.hom := fun x => by
    rw [show p₂.α (op Z.unop.base) x = x.iso from
      etaleSiteHom_α_ofComponents _ _ _ (op Z.unop.base) x]
  have : PreservesLimit (pair U₁ U₂) E := by
    refine preservesLimit_of_preserves_limit_cone (chartFibreIsLimit hW hv) ?_
    let fan : BinaryFan (E.obj U₁) (E.obj U₂) := BinaryFan.mk (E.map p₁) (E.map p₂)
    have hfan : IsLimit fan := by
      refine BinaryFan.IsLimit.mk fan
        (fun {T} f₁ f₂ => TypeCat.ofHom fun t =>
          let x₁ := (f₁ t).down
          let x₂ := (f₂ t).down
          have : IsIso x₁.2 := IsGroupoid.all_isIso x₁.2
          have : IsIso x₂.2 := IsGroupoid.all_isIso x₂.2
          let pt : CategoricalPullback
              (CategoryTheory.ULift.upFunctor ⋙ (U₁.v.app ⟨op Z.unop.base⟩).toFunctor)
              (CategoryTheory.ULift.upFunctor ⋙ (U₂.v.app ⟨op Z.unop.base⟩).toFunctor) :=
            ⟨Discrete.mk x₁.1, Discrete.mk x₂.1, (asIso x₁.2).symm ≪≫ asIso x₂.2⟩
          ULift.up ⟨pt, x₁.2⟩)
        (fun {T} f₁ f₂ => by
          apply ConcreteCategory.ext_apply
          intro t
          let x₁ := (f₁ t).down
          let x₂ := (f₂ t).down
          have : IsIso x₁.2 := IsGroupoid.all_isIso x₁.2
          have : IsIso x₂.2 := IsGroupoid.all_isIso x₂.2
          let pt : P.V.obj.obj (op Z.unop.base) :=
            ⟨Discrete.mk x₁.1, Discrete.mk x₂.1, (asIso x₁.2).symm ≪≫ asIso x₂.2⟩
          refine chartSection_mk_eq rfl ?_
          change (x₁.2 ≫ (p₁.α (op Z.unop.base) pt).hom) ≫
            (U₁.v.app ⟨op Z.unop.base⟩).toFunctor.map _ = x₁.2
          have hd : (⟨rfl⟩ : ULift.up.{1, 0} (Discrete.mk x₁.1) ⟶ _) =
              𝟙 (ULift.up.{1, 0} (Discrete.mk x₁.1)) := Discrete.hom_eq
          rw [hp₁_α pt, hd]
          erw [(U₁.v.app ⟨op Z.unop.base⟩).toFunctor.map_id, Category.comp_id, Category.comp_id])
        (fun {T} f₁ f₂ => by
          apply ConcreteCategory.ext_apply
          intro t
          let x₁ := (f₁ t).down
          let x₂ := (f₂ t).down
          have : IsIso x₁.2 := IsGroupoid.all_isIso x₁.2
          have : IsIso x₂.2 := IsGroupoid.all_isIso x₂.2
          let pt : P.V.obj.obj (op Z.unop.base) :=
            ⟨Discrete.mk x₁.1, Discrete.mk x₂.1, (asIso x₁.2).symm ≪≫ asIso x₂.2⟩
          refine chartSection_mk_eq rfl ?_
          change (x₁.2 ≫ (p₂.α (op Z.unop.base) pt).hom) ≫
            (U₂.v.app ⟨op Z.unop.base⟩).toFunctor.map _ = x₂.2
          have hd : (⟨rfl⟩ : ULift.up.{1, 0} (Discrete.mk x₂.1) ⟶ _) =
              𝟙 (ULift.up.{1, 0} (Discrete.mk x₂.1)) := Discrete.hom_eq
          rw [hp₂_α pt, hd]
          erw [(U₂.v.app ⟨op Z.unop.base⟩).toFunctor.map_id, Category.comp_id]
          simp [pt])
        (fun {T} f₁ f₂ m hm₁ hm₂ => by
          apply ConcreteCategory.ext_apply
          intro t
          let xm := (m t).down
          have h1 := congrArg (fun k => k t) hm₁
          have h2 := congrArg (fun k => k t) hm₂
          have h1' : (ULift.up.{1} ⟨xm.1.fst.as, xm.2⟩ : E.obj U₁) = f₁ t := by
            have hp1 : E.map p₁ (m t) = (ULift.up.{1} ⟨xm.1.fst.as, xm.2⟩ : E.obj U₁) := by
              refine chartSection_mk_eq rfl ?_
              have hd : (⟨rfl⟩ : ULift.up.{1, 0} xm.1.fst ⟶ _) =
                  𝟙 (ULift.up.{1, 0} xm.1.fst) := Discrete.hom_eq
              rw [hp₁_α, hd]
              erw [(U₁.v.app ⟨op Z.unop.base⟩).toFunctor.map_id, Category.comp_id,
                Category.comp_id]
            exact hp1.symm.trans h1
          have h2' : (ULift.up.{1} ⟨xm.1.snd.as, xm.2 ≫ xm.1.iso.hom⟩ : E.obj U₂) = f₂ t := by
            have hp2 : E.map p₂ (m t) =
                (ULift.up.{1} ⟨xm.1.snd.as, xm.2 ≫ xm.1.iso.hom⟩ : E.obj U₂) := by
              refine chartSection_mk_eq rfl ?_
              have hd : (⟨rfl⟩ : ULift.up.{1, 0} xm.1.snd ⟶ _) =
                  𝟙 (ULift.up.{1, 0} xm.1.snd) := Discrete.hom_eq
              rw [hp₂_α, hd]
              erw [(U₂.v.app ⟨op Z.unop.base⟩).toFunctor.map_id, Category.comp_id]
            exact hp2.symm.trans h2
          have hs₁ : xm.1.fst.as = (f₁ t).down.1 := congrArg (fun u => u.down.1) h1'
          have hs₂ : xm.1.snd.as = (f₂ t).down.1 := congrArg (fun u => u.down.1) h2'
          have hγ₁ : xm.2 ≫ (U₁.v.app ⟨op Z.unop.base⟩).toFunctor.map
              (⟨hs₁⟩ : ULift.up xm.1.fst ⟶ ULift.up (Discrete.mk (f₁ t).down.1)) =
              (f₁ t).down.2 := chartSection_eq_snd (s₂ := (f₁ t).down.1) (γ₂ := (f₁ t).down.2) h1'
          have hγ₂ : (xm.2 ≫ xm.1.iso.hom) ≫ (U₂.v.app ⟨op Z.unop.base⟩).toFunctor.map
              (⟨hs₂⟩ : ULift.up xm.1.snd ⟶ ULift.up (Discrete.mk (f₂ t).down.1)) =
              (f₂ t).down.2 := chartSection_eq_snd (s₂ := (f₂ t).down.1) (γ₂ := (f₂ t).down.2) h2'
          have : IsIso (f₁ t).down.2 := IsGroupoid.all_isIso _
          have : IsIso (f₂ t).down.2 := IsGroupoid.all_isIso _
          have : IsIso xm.2 := IsGroupoid.all_isIso _
          have hpt : xm.1 = ⟨Discrete.mk (f₁ t).down.1, Discrete.mk (f₂ t).down.1,
              (asIso (f₁ t).down.2).symm ≪≫ asIso (f₂ t).down.2⟩ := by
            refine categoricalPullback_small_eq_of_hom ⟨⟨hs₁⟩, ⟨hs₂⟩, ?_⟩
            apply (cancel_epi xm.2).1
            erw [← Category.assoc, hγ₁]
            have hgoal : (f₁ t).down.2 ≫ ((asIso (f₁ t).down.2).symm ≪≫ asIso (f₂ t).down.2).hom =
                (xm.2 ≫ xm.1.iso.hom) ≫ (U₂.v.app ⟨op Z.unop.base⟩).toFunctor.map
                  (⟨hs₂⟩ : ULift.up xm.1.snd ⟶ ULift.up (Discrete.mk (f₂ t).down.1)) := by
              rw [hγ₂]
              simp
            exact hgoal.trans (Category.assoc _ _ _)
          exact chartSection_mk_eq hpt hγ₁)
    refine (IsLimit.postcomposeHomEquiv (diagramIsoPair (pair U₁ U₂ ⋙ E)) _) ?_
    refine IsLimit.ofIsoLimit hfan ?_
    refine Cone.ext (Iso.refl _) (fun j => ?_)
    rcases j with ⟨_ | _⟩ <;> simp [fan, p₁, p₂]
  exact preservesLimit_of_iso_diagram E (diagramIsoPair K).symm

set_option backward.isDefEq.respectTransparency false in
/-- The chart-section presheaf functor preserves pullbacks for any pseudofunctor on schemes. -/
private theorem chartSectionFunctor_preservesPullbacks
    (G : Pseudofunctor (LocallyDiscrete Scheme.{0}ᵒᵖ) Cat.{0, 1}) :
    PreservesLimitsOfShape WalkingCospan (chartSectionFunctor G) := by
  refine preservesLimitsOfShape_of_evaluation _ _ fun Z => ?_
  let E := chartSectionFunctor G ⋙ (evaluation (Pseudofunctor.CoGrothendieck G)ᵒᵖ (Type 1)).obj Z
  constructor
  intro K
  let U₁ := K.obj WalkingCospan.left
  let U₂ := K.obj WalkingCospan.right
  let W := K.obj WalkingCospan.one
  let a : U₁ ⟶ W := K.map WalkingCospan.Hom.inl
  let b : U₂ ⟶ W := K.map WalkingCospan.Hom.inr
  obtain ⟨P, p₁, p₂, h, hLim, hPb⟩ := underlyingPresheafOverlapPullback G U₁ U₂ W a b
  have : PreservesLimit (cospan a b) E := by
    refine preservesLimit_of_preserves_limit_cone hLim ?_
    have hPbT := (Types.isPullback_iff _ _ _ _).1 (hPb.app (op Z.unop.base))
    have hmapEq : ∀ {A B : AlgebraicSpaceEtaleObject G} (m : A ⟶ B)
        {s₁ s₂ : A.V.obj.obj (op Z.unop.base)} (hs : s₁ = s₂),
        (A.v.app ⟨op Z.unop.base⟩).toFunctor.map
            (⟨hs⟩ : ULift.up (Discrete.mk s₁) ⟶ ULift.up (Discrete.mk s₂)) ≫
          (m.α (op Z.unop.base) s₂).hom =
        (m.α (op Z.unop.base) s₁).hom ≫ (B.v.app ⟨op Z.unop.base⟩).toFunctor.map
          (⟨congrArg (m.φ.hom.app (op Z.unop.base)) hs⟩ :
            ULift.up (Discrete.mk (m.φ.hom.app (op Z.unop.base) s₁)) ⟶
              ULift.up (Discrete.mk (m.φ.hom.app (op Z.unop.base) s₂))) := by
      rintro A B m s₁ _ rfl
      have hd1 : (⟨rfl⟩ : ULift.up.{1, 0} (Discrete.mk s₁) ⟶ _) =
          𝟙 (ULift.up.{1, 0} (Discrete.mk s₁)) := Discrete.hom_eq
      have hd2 : (⟨rfl⟩ : ULift.up.{1, 0} (Discrete.mk (m.φ.hom.app (op Z.unop.base) s₁)) ⟶ _) =
          𝟙 (ULift.up.{1, 0} (Discrete.mk (m.φ.hom.app (op Z.unop.base) s₁))) := Discrete.hom_eq
      rw [hd1, hd2]
      erw [(A.v.app ⟨op Z.unop.base⟩).toFunctor.map_id,
        (B.v.app ⟨op Z.unop.base⟩).toFunctor.map_id, Category.id_comp, Category.comp_id]
    have hPbE : IsPullback (E.map p₁) (E.map p₂) (E.map a) (E.map b) := by
      rw [Types.isPullback_iff]
      refine ⟨by rw [← E.map_comp, ← E.map_comp, h], ?_, ?_⟩
      · intro x₁ x₂ ⟨he1, he2⟩
        have hs1 : p₁.φ.hom.app (op Z.unop.base) x₁.down.1 =
            p₁.φ.hom.app (op Z.unop.base) x₂.down.1 := congrArg (fun u => u.down.1) he1
        have hs2 : p₂.φ.hom.app (op Z.unop.base) x₁.down.1 =
            p₂.φ.hom.app (op Z.unop.base) x₂.down.1 := congrArg (fun u => u.down.1) he2
        have hs : x₁.down.1 = x₂.down.1 := hPbT.2.1 _ _ ⟨hs1, hs2⟩
        rcases x₁ with ⟨⟨s₁, γ₁⟩⟩
        rcases x₂ with ⟨⟨s₂, γ₂⟩⟩
        dsimp only at hs
        subst hs
        have hγ : γ₁ ≫ (p₁.α (op Z.unop.base) s₁).hom = γ₂ ≫ (p₁.α (op Z.unop.base) s₁).hom := by
          have hsnd := chartSection_eq_snd he1
          have hd : (⟨congrArg (fun u => u.down.1) he1⟩ :
              ULift.up.{1, 0} (Discrete.mk (p₁.φ.hom.app (op Z.unop.base) s₁)) ⟶ _) =
              𝟙 (ULift.up.{1, 0} (Discrete.mk (p₁.φ.hom.app (op Z.unop.base) s₁))) := Discrete.hom_eq
          rw [hd] at hsnd
          erw [(U₁.v.app ⟨op Z.unop.base⟩).toFunctor.map_id, Category.comp_id] at hsnd
          exact hsnd
        have hγ' : γ₁ = γ₂ := (cancel_mono (p₁.α (op Z.unop.base) s₁).hom).1 hγ
        subst hγ'
        rfl
      · intro x₁ x₂ hx
        have hsW : a.φ.hom.app (op Z.unop.base) x₁.down.1 =
            b.φ.hom.app (op Z.unop.base) x₂.down.1 := congrArg (fun u => u.down.1) hx
        have hγW : (x₁.down.2 ≫ (a.α (op Z.unop.base) x₁.down.1).hom) ≫
            (W.v.app ⟨op Z.unop.base⟩).toFunctor.map
              (⟨hsW⟩ : ULift.up (Discrete.mk (a.φ.hom.app (op Z.unop.base) x₁.down.1)) ⟶
                ULift.up (Discrete.mk (b.φ.hom.app (op Z.unop.base) x₂.down.1))) =
            x₂.down.2 ≫ (b.α (op Z.unop.base) x₂.down.1).hom := chartSection_eq_snd hx
        obtain ⟨s, hp1, hp2⟩ := hPbT.2.2 x₁.down.1 x₂.down.1 hsW
        let γ : Z.unop.fiber ⟶ (P.v.app ⟨op Z.unop.base⟩).toFunctor.obj (ULift.up (Discrete.mk s)) :=
          x₁.down.2 ≫ (U₁.v.app ⟨op Z.unop.base⟩).toFunctor.map
            (⟨hp1.symm⟩ : ULift.up (Discrete.mk x₁.down.1) ⟶
              ULift.up (Discrete.mk (p₁.φ.hom.app (op Z.unop.base) s))) ≫
          (p₁.α (op Z.unop.base) s).inv
        refine ⟨ULift.up ⟨s, γ⟩, ?_, ?_⟩
        · refine chartSection_mk_eq hp1 ?_
          dsimp only [γ]
          erw [Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
            ← Functor.map_comp]
          have hd : ((⟨hp1.symm⟩ : ULift.up.{1, 0} (Discrete.mk x₁.down.1) ⟶
                ULift.up.{1, 0} (Discrete.mk (p₁.φ.hom.app (op Z.unop.base) s))) ≫
              (⟨hp1⟩ : ULift.up.{1, 0} (Discrete.mk (p₁.φ.hom.app (op Z.unop.base) s)) ⟶
                ULift.up.{1, 0} (Discrete.mk x₁.down.1))) =
              𝟙 (ULift.up.{1, 0} (Discrete.mk x₁.down.1)) := Discrete.hom_eq
          rw [hd]
          erw [(U₁.v.app ⟨op Z.unop.base⟩).toFunctor.map_id, Category.comp_id]
        · refine chartSection_mk_eq hp2 ?_
          dsimp only
          apply (cancel_mono (b.α (op Z.unop.base) x₂.down.1).hom).1
          rw [Category.assoc, Category.assoc, hmapEq b hp2, ← hγW]
          have hcomp2 : (p₂.α (op Z.unop.base) s).hom ≫
              (b.α (op Z.unop.base) (p₂.φ.hom.app (op Z.unop.base) s)).hom =
              ((p₂ ≫ b).α (op Z.unop.base) s).hom :=
            (congrArg Iso.hom (etaleSiteHom_α_comp p₂ b (op Z.unop.base) s)).symm
          have hcomp1 : (p₁.α (op Z.unop.base) s).hom ≫
              (a.α (op Z.unop.base) (p₁.φ.hom.app (op Z.unop.base) s)).hom =
              ((p₁ ≫ a).α (op Z.unop.base) s).hom :=
            (congrArg Iso.hom (etaleSiteHom_α_comp p₁ a (op Z.unop.base) s)).symm
          have hcongr := etaleSiteHom_α_congr h.symm (op Z.unop.base) s
          have h2eq : ((p₂ ≫ b).α (op Z.unop.base) s).hom ≫
              (W.v.app ⟨op Z.unop.base⟩).toFunctor.map
                (⟨congrArg (b.φ.hom.app (op Z.unop.base)) hp2⟩ :
                  ULift.up (Discrete.mk (b.φ.hom.app (op Z.unop.base)
                    (p₂.φ.hom.app (op Z.unop.base) s))) ⟶
                  ULift.up (Discrete.mk (b.φ.hom.app (op Z.unop.base) x₂.down.1))) =
              ((p₁ ≫ a).α (op Z.unop.base) s).hom ≫
              (W.v.app ⟨op Z.unop.base⟩).toFunctor.map
                (⟨by rw [congrArg (a.φ.hom.app (op Z.unop.base)) hp1, hsW]⟩ :
                  ULift.up (Discrete.mk (a.φ.hom.app (op Z.unop.base)
                    (p₁.φ.hom.app (op Z.unop.base) s))) ⟶
                  ULift.up (Discrete.mk (b.φ.hom.app (op Z.unop.base) x₂.down.1))) := by
            rw [← hcongr, Category.assoc, ← Functor.map_comp]
            congr 2
          erw [← Category.assoc ((p₂.α (op Z.unop.base) s).hom), hcomp2]
          erw [h2eq, ← hcomp1]
          dsimp only [γ]
          erw [Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc]
          erw [reassoc_of% (hmapEq a hp1.symm), ← Functor.map_comp]
          rw [Category.assoc x₁.down.2]
          congr 2
    refine (IsLimit.postcomposeHomEquiv (diagramIsoCospan (cospan a b ⋙ E)) _) ?_
    refine IsLimit.ofIsoLimit hPbE.isLimit ?_
    refine Cone.ext (Iso.refl _) (fun j => ?_)
    cases j with
    | none => simp
    | some j => cases j <;> simp
  exact preservesLimit_of_iso_diagram E (diagramIsoCospan K).symm

set_option backward.isDefEq.respectTransparency false in
/-- The tautological section of the chart-section presheaf of a scheme chart `A` over its
own image `(schemeChartToBigFlatPrefunctor G).obj A`. -/
private def chartTautSection
    (G : Pseudofunctor (LocallyDiscrete Scheme.{0}ᵒᵖ) Cat.{0, 1})
    (A : SchemeChartEtaleObjectData G) :
    ((chartSectionFunctor G).obj A.object).obj
      (op ((schemeChartToBigFlatPrefunctor G).obj A)) :=
  ULift.up ⟨A.chart.inv.hom.app (op A.U) (𝟙 A.U),
    𝟙 ((A.object.v.app ⟨op A.U⟩).toFunctor.obj
      (ULift.up (Discrete.mk (A.chart.inv.hom.app (op A.U) (𝟙 A.U)))))⟩

set_option backward.isDefEq.respectTransparency false in
/-- Pulling back the tautological section along the prefunctor map of a scheme-chart morphism
agrees with pushing forward the source tautological section. -/
private theorem chartTautSection_naturality
    (G : Pseudofunctor (LocallyDiscrete Scheme.{0}ᵒᵖ) Cat.{0, 1})
    {A B : InducedCategory (AlgebraicSpaceEtaleObject G)
      (fun A : SchemeChartEtaleObjectData G => A.object)}
    (r : A ⟶ B) :
    ((chartSectionFunctor G).obj B.object).map
        ((schemeChartToBigFlatPrefunctor G).map r).op (chartTautSection G B) =
      ((chartSectionFunctor G).map r.hom).app
        (op ((schemeChartToBigFlatPrefunctor G).obj A)) (chartTautSection G A) := by
  let yA := A.chart.inv.hom.app (op A.U) (𝟙 A.U)
  let yB := B.chart.inv.hom.app (op B.U) (𝟙 B.U)
  let k : A.U ⟶ B.U := AlgSpace.ofScheme.preimage (A.chart.inv ≫ r.hom.φ ≫ B.chart.hom)
  have hk : AlgSpace.ofScheme.map k = A.chart.inv ≫ r.hom.φ ≫ B.chart.hom :=
    AlgSpace.ofScheme.map_preimage _
  have hchart : A.chart.inv ≫ r.hom.φ = AlgSpace.ofScheme.map k ≫ B.chart.inv := by
    rw [hk]; simp
  have hs : B.object.V.obj.map k.op yB = r.hom.φ.hom.app (op A.U) yA := by
    symm
    calc r.hom.φ.hom.app (op A.U) yA
        = B.chart.inv.hom.app (op A.U) ((yoneda.obj B.U).map k.op (𝟙 B.U)) := by
          simpa [yA, AlgSpace.ofScheme_map_hom] using
            congrArg (fun l : AlgSpace.ofScheme.obj A.U ⟶ B.object.V =>
              l.hom.app (op A.U) (𝟙 A.U)) hchart
      _ = B.object.V.obj.map k.op yB :=
          NatTrans.naturality_apply B.chart.inv.hom k.op (𝟙 B.U)
  refine chartSection_mk_eq hs ?_
  change ((((schemeChartToBigFlatPrefunctor G).map r).fiber ≫
      (G.map k.op.toLoc).toFunctor.map (𝟙 _) ≫
      (B.object.v.naturality k.op.toLoc).inv.toNatTrans.app
        (ULift.up (Discrete.mk yB))) ≫
      (B.object.v.app ⟨op A.U⟩).toFunctor.map
        (⟨hs⟩ : ULift.up (Discrete.mk (B.object.V.obj.map k.op yB)) ⟶
          ULift.up (Discrete.mk (r.hom.φ.hom.app (op A.U) yA)))) =
    𝟙 _ ≫ (r.hom.α (op A.U) yA).hom
  erw [(G.map k.op.toLoc).toFunctor.map_id, Category.id_comp, Category.id_comp]
  dsimp only [schemeChartToBigFlatPrefunctor]
  have hcancel : (B.object.v.naturality k.op.toLoc).hom.toNatTrans.app
        (ULift.up (Discrete.mk yB)) ≫
      (B.object.v.naturality k.op.toLoc).inv.toNatTrans.app
        (ULift.up (Discrete.mk yB)) = 𝟙 _ := by
    simp [← Cat.Hom₂.comp_app]
  erw [Category.assoc, Category.assoc, Category.assoc, reassoc_of% hcancel, ← Functor.map_comp]
  have hd : ((⟨hs.symm⟩ : ULift.up.{1, 0} (Discrete.mk (r.hom.φ.hom.app (op A.U) yA)) ⟶
        ULift.up.{1, 0} (Discrete.mk (B.object.V.obj.map k.op yB))) ≫
      (⟨hs⟩ : ULift.up.{1, 0} (Discrete.mk (B.object.V.obj.map k.op yB)) ⟶
        ULift.up.{1, 0} (Discrete.mk (r.hom.φ.hom.app (op A.U) yA)))) =
      𝟙 (ULift.up.{1, 0} (Discrete.mk (r.hom.φ.hom.app (op A.U) yA))) := Discrete.hom_eq
  rw [hd]
  erw [(B.object.v.app ⟨op A.U⟩).toFunctor.map_id, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
/-- Pulling back the tautological section gives a bijection from arrows into
`(schemeChartToBigFlatPrefunctor G).obj A` to chart sections over `Z`. -/
private theorem chartTautSection_bijective
    (G : Pseudofunctor (LocallyDiscrete Scheme.{0}ᵒᵖ) Cat.{0, 1})
    (A : SchemeChartEtaleObjectData G) (Z : Pseudofunctor.CoGrothendieck G) :
    Function.Bijective (fun l : Z ⟶ (schemeChartToBigFlatPrefunctor G).obj A =>
      ((chartSectionFunctor G).obj A.object).map l.op (chartTautSection G A)) := by
  let yA := A.chart.inv.hom.app (op A.U) (𝟙 A.U)
  have hchartNat : ∀ (k : Z.base ⟶ A.U),
      A.object.V.obj.map k.op yA = A.chart.inv.hom.app (op Z.base) k := by
    intro k
    exact (NatTrans.naturality_apply A.chart.inv.hom k.op (𝟙 A.U)).symm.trans
      (congrArg (A.chart.inv.hom.app (op Z.base)) (Category.comp_id k))
  have hchartInv : ∀ (s : A.object.V.obj.obj (op Z.base)),
      A.object.V.obj.map (A.chart.hom.hom.app (op Z.base) s).op yA = s := by
    intro s
    rw [hchartNat]
    exact ConcreteCategory.congr_hom
      (NatTrans.congr_app (congrArg InducedCategory.Hom.hom A.chart.hom_inv_id) (op Z.base)) s
  have hchartHom : ∀ (k : Z.base ⟶ A.U),
      A.chart.hom.hom.app (op Z.base) (A.object.V.obj.map k.op yA) = k := by
    intro k
    rw [hchartNat]
    exact ConcreteCategory.congr_hom
      (NatTrans.congr_app (congrArg InducedCategory.Hom.hom A.chart.inv_hom_id) (op Z.base)) k
  constructor
  · intro l₁ l₂ hf
    have hb1 : A.object.V.obj.map (l₁.base : Z.base ⟶ A.U).op yA =
        A.object.V.obj.map (l₂.base : Z.base ⟶ A.U).op yA :=
      congrArg (fun u => u.down.1) hf
    have hbase : l₁.base = l₂.base := by
      have h1 := hchartHom l₁.base
      have h2 := hchartHom l₂.base
      exact h1.symm.trans ((congrArg (A.chart.hom.hom.app (op Z.base)) hb1).trans h2)
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ hbase ?_
    cases l₁ with
    | mk b₁ fib₁ =>
      cases l₂ with
      | mk b₂ fib₂ =>
        dsimp only at hbase
        subst hbase
        have hfib := chartSection_eq_snd hf
        have hd : (⟨congrArg (fun u => u.down.1) hf⟩ :
            ULift.up.{1, 0} (Discrete.mk (A.object.V.obj.map b₁.op yA)) ⟶ _) =
            𝟙 (ULift.up.{1, 0} (Discrete.mk (A.object.V.obj.map b₁.op yA))) := Discrete.hom_eq
        rw [hd] at hfib
        erw [(A.object.v.app ⟨op Z.base⟩).toFunctor.map_id, Category.comp_id,
          (G.map b₁.op.toLoc).toFunctor.map_id, Category.id_comp] at hfib
        have hcancel : (A.object.v.naturality b₁.op.toLoc).inv.toNatTrans.app
              (ULift.up (Discrete.mk yA)) ≫
            (A.object.v.naturality b₁.op.toLoc).hom.toNatTrans.app
              (ULift.up (Discrete.mk yA)) = 𝟙 _ := by
          simp [← Cat.Hom₂.comp_app]
        have hfib' := congrArg (· ≫ (A.object.v.naturality b₁.op.toLoc).hom.toNatTrans.app
          (ULift.up (Discrete.mk yA))) hfib
        dsimp only [chartTautSection, yA] at hfib' hcancel
        erw [Category.assoc, Category.assoc, hcancel, Category.comp_id, Category.comp_id] at hfib'
        simpa using hfib'
  · rintro ⟨⟨s, γ⟩⟩
    let k : Z.base ⟶ A.U := A.chart.hom.hom.app (op Z.base) s
    have hk : A.object.V.obj.map k.op yA = s := hchartInv s
    let fib : Z.fiber ⟶ (G.map k.op.toLoc).toFunctor.obj ((schemeChartToBigFlatPrefunctor G).obj A).fiber :=
      γ ≫ (A.object.v.app ⟨op Z.base⟩).toFunctor.map
        (⟨hk.symm⟩ : ULift.up (Discrete.mk s) ⟶
          ULift.up (Discrete.mk (A.object.V.obj.map k.op yA))) ≫
      (A.object.v.naturality k.op.toLoc).hom.toNatTrans.app
        (ULift.up (Discrete.mk yA))
    refine ⟨⟨k, fib⟩, ?_⟩
    refine chartSection_mk_eq hk ?_
    change (fib ≫ (G.map k.op.toLoc).toFunctor.map (𝟙 _) ≫
        (A.object.v.naturality k.op.toLoc).inv.toNatTrans.app
          (ULift.up (Discrete.mk yA))) ≫
        (A.object.v.app ⟨op Z.base⟩).toFunctor.map
          (⟨hk⟩ : ULift.up (Discrete.mk (A.object.V.obj.map k.op yA)) ⟶
            ULift.up (Discrete.mk s)) = γ
    have hcancel : (A.object.v.naturality k.op.toLoc).hom.toNatTrans.app
          (ULift.up (Discrete.mk yA)) ≫
        (A.object.v.naturality k.op.toLoc).inv.toNatTrans.app
          (ULift.up (Discrete.mk yA)) = 𝟙 _ := by
      simp [← Cat.Hom₂.comp_app]
    dsimp only [fib]
    erw [(G.map k.op.toLoc).toFunctor.map_id, Category.id_comp, Category.assoc, Category.assoc,
      Category.assoc, reassoc_of% hcancel, ← Functor.map_comp]
    have hd : ((⟨hk.symm⟩ : ULift.up.{1, 0} (Discrete.mk s) ⟶
          ULift.up.{1, 0} (Discrete.mk (A.object.V.obj.map k.op yA))) ≫
        (⟨hk⟩ : ULift.up.{1, 0} (Discrete.mk (A.object.V.obj.map k.op yA)) ⟶
          ULift.up.{1, 0} (Discrete.mk s))) =
        𝟙 (ULift.up.{1, 0} (Discrete.mk s)) := Discrete.hom_eq
    rw [hd]
    erw [(A.object.v.app ⟨op Z.base⟩).toFunctor.map_id, Category.comp_id]

attribute [local irreducible] schemeChartToBigFlat sliceExtensionTotalComparison sliceLiftFunctor in
set_option backward.isDefEq.respectTransparency false in
/-- Lift a morphism `Y ⟶ (schemeChartToBigFlat F ⋙ AsSmall.up).obj A` across the total
comparison equivalence to a morphism in `CoGrothendieck (sliceExtension F)`. -/
private def sliceChartLiftHom
    {S : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    {A : SchemeChartEtaleObjectData (sliceExtension F)}
    {Y : AsSmall.{1} (Pseudofunctor.CoGrothendieck F)}
    (f : Y ⟶ (schemeChartToBigFlat F ⋙ AsSmall.up).obj A) :
    (sliceLiftFunctor F).obj (AsSmall.down.obj Y) ⟶
      (schemeChartToBigFlatPrefunctor (sliceExtension F)).obj A :=
  letI := sliceExtensionTotalComparison_isEquivalence F
  (sliceExtensionTotalComparison F).preimage
    (eqToHom (sliceLiftFunctor_comp_obj F (AsSmall.down.obj Y)) ≫
      AsSmall.down.map f ≫
      eqToHom (schemeChartToBigFlat_obj_eq F A))

attribute [local irreducible] schemeChartToBigFlat sliceExtensionTotalComparison sliceLiftFunctor in
set_option backward.isDefEq.respectTransparency false in
private theorem sliceChartLiftHom_comp
    {S : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    {A : SchemeChartEtaleObjectData (sliceExtension F)}
    {Y Y' : AsSmall.{1} (Pseudofunctor.CoGrothendieck F)}
    (g : Y' ⟶ Y) (f : Y ⟶ (schemeChartToBigFlat F ⋙ AsSmall.up).obj A) :
    sliceChartLiftHom F (g ≫ f) =
      (sliceLiftFunctor F).map (AsSmall.down.map g) ≫ sliceChartLiftHom F f := by
  let := sliceExtensionTotalComparison_isEquivalence F
  apply (sliceExtensionTotalComparison F).map_injective
  rw [Functor.map_comp, sliceChartLiftHom, sliceChartLiftHom,
    Functor.map_preimage, Functor.map_preimage, sliceLiftFunctor_comp_map]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [AsSmall.down.map_comp, Category.assoc]

attribute [local irreducible] schemeChartToBigFlat sliceExtensionTotalComparison sliceLiftFunctor in
set_option backward.isDefEq.respectTransparency false in
private theorem sliceChartLiftHom_map
    {S : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    {A B : InducedCategory (AlgebraicSpaceEtaleObject (sliceExtension F))
      (fun A : SchemeChartEtaleObjectData (sliceExtension F) => A.object)}
    (r : A ⟶ B) {Y : AsSmall.{1} (Pseudofunctor.CoGrothendieck F)}
    (f : Y ⟶ (schemeChartToBigFlat F ⋙ AsSmall.up).obj A) :
    sliceChartLiftHom F (f ≫ (schemeChartToBigFlat F ⋙ AsSmall.up).map r) =
      sliceChartLiftHom F f ≫ (schemeChartToBigFlatPrefunctor (sliceExtension F)).map r := by
  let := sliceExtensionTotalComparison_isEquivalence F
  apply (sliceExtensionTotalComparison F).map_injective
  rw [Functor.map_comp, sliceChartLiftHom, sliceChartLiftHom,
    Functor.map_preimage, Functor.map_preimage, AsSmall.down.map_comp]
  have hr : AsSmall.down.map ((schemeChartToBigFlat F ⋙ AsSmall.up).map r) =
      (schemeChartToBigFlat F).map r := rfl
  rw [hr, schemeChartToBigFlat_map_eq F r]
  simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

attribute [local irreducible] schemeChartToBigFlat sliceExtensionTotalComparison
  sliceLiftFunctor chartSectionFunctor sliceExtension in
set_option backward.isDefEq.respectTransparency false in
/-- The natural transformation from representables on scheme charts to the transported
chart-section presheaf, given by pulling back the tautological section over each chart. -/
private def chartSectionSchemeChartHom
    {S : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1}) :
    (schemeChartToBigFlat F ⋙
      (AsSmall.up : Pseudofunctor.CoGrothendieck F ⥤ AsSmall.{1} _)) ⋙ yoneda ⟶
    inducedFunctor (fun A : SchemeChartEtaleObjectData (sliceExtension F) => A.object) ⋙
      (chartSectionFunctor (sliceExtension F) ⋙
        (Functor.whiskeringLeft _ _ _).obj (AsSmall.down ⋙ sliceLiftFunctor F).op) where
  app A :=
    { app := fun Y => TypeCat.ofHom fun f =>
        ((chartSectionFunctor (sliceExtension F)).obj A.object).map (sliceChartLiftHom F f).op
          (chartTautSection (sliceExtension F) A)
      naturality := fun {Y Y'} g => ConcreteCategory.ext_apply fun f => by
        change ((chartSectionFunctor (sliceExtension F)).obj A.object).map
            (sliceChartLiftHom F (g.unop ≫ f)).op (chartTautSection (sliceExtension F) A) =
          ((chartSectionFunctor (sliceExtension F)).obj A.object).map
            ((sliceLiftFunctor F).map (AsSmall.down.map g.unop)).op
            (((chartSectionFunctor (sliceExtension F)).obj A.object).map (sliceChartLiftHom F f).op
              (chartTautSection (sliceExtension F) A))
        rw [sliceChartLiftHom_comp, op_comp, Functor.map_comp_apply] }
  naturality {A B} r := NatTrans.ext (funext fun Y => ConcreteCategory.ext_apply fun f => by
    change ((chartSectionFunctor (sliceExtension F)).obj B.object).map
        (sliceChartLiftHom F (f ≫ (schemeChartToBigFlat F ⋙ AsSmall.up).map r)).op
        (chartTautSection (sliceExtension F) B) =
      ((chartSectionFunctor (sliceExtension F)).map r.hom).app
        (op ((sliceLiftFunctor F).obj (AsSmall.down.obj Y.unop)))
        (((chartSectionFunctor (sliceExtension F)).obj A.object).map (sliceChartLiftHom F f).op
          (chartTautSection (sliceExtension F) A))
    rw [sliceChartLiftHom_map, op_comp, Functor.map_comp_apply,
      chartTautSection_naturality (sliceExtension F) r,
      NatTrans.naturality_apply ((chartSectionFunctor (sliceExtension F)).map r.hom)
        (sliceChartLiftHom F f).op (chartTautSection (sliceExtension F) A)])

attribute [local irreducible] schemeChartToBigFlat sliceExtensionTotalComparison
  sliceLiftFunctor chartSectionFunctor sliceExtension in
set_option backward.isDefEq.respectTransparency false in
/-- The natural transformation `chartSectionSchemeChartHom` is an isomorphism. -/
private theorem chartSectionSchemeChartHom_isIso
    {S : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1}) :
    IsIso (chartSectionSchemeChartHom F) := by
  let := sliceExtensionTotalComparison_isEquivalence F
  let : (AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _).IsEquivalence :=
    (AsSmall.equiv (C := Pseudofunctor.CoGrothendieck F)).isEquivalence_inverse
  have : ∀ A, IsIso ((chartSectionSchemeChartHom F).app A) := by
    intro A
    have : ∀ Y, IsIso (((chartSectionSchemeChartHom F).app A).app Y) := by
      intro Y
      rw [isIso_iff_bijective]
      have hbij := chartTautSection_bijective (sliceExtension F) A
        ((sliceLiftFunctor F).obj (AsSmall.down.obj Y.unop))
      constructor
      · intro f₁ f₂ hf
        have hlift : sliceChartLiftHom F f₁ = sliceChartLiftHom F f₂ := hbij.1 hf
        apply AsSmall.down.map_injective
        have h1 := congrArg (sliceExtensionTotalComparison F).map hlift
        simp only [sliceChartLiftHom, Functor.map_preimage] at h1
        have h2 := congrArg (fun m =>
          eqToHom (sliceLiftFunctor_comp_obj F (AsSmall.down.obj Y.unop)).symm ≫ m ≫
            eqToHom (schemeChartToBigFlat_obj_eq F A).symm) h1
        simpa [Category.assoc] using h2
      · intro x
        obtain ⟨l, hl⟩ := hbij.2 x
        let f : Y.unop ⟶ (schemeChartToBigFlat F ⋙ AsSmall.up).obj A :=
          AsSmall.up.map
            (eqToHom (sliceLiftFunctor_comp_obj F (AsSmall.down.obj Y.unop)).symm ≫
              (sliceExtensionTotalComparison F).map l ≫
              eqToHom (schemeChartToBigFlat_obj_eq F A).symm)
        refine ⟨f, ?_⟩
        have hlf : sliceChartLiftHom F f = l := by
          apply (sliceExtensionTotalComparison F).map_injective
          rw [sliceChartLiftHom, Functor.map_preimage]
          have hf : AsSmall.down.map f =
              eqToHom (sliceLiftFunctor_comp_obj F (AsSmall.down.obj Y.unop)).symm ≫
                (sliceExtensionTotalComparison F).map l ≫
                eqToHom (schemeChartToBigFlat_obj_eq F A).symm := rfl
          rw [hf]
          simp [Category.assoc]
        change ((chartSectionFunctor (sliceExtension F)).obj A.object).map
            (sliceChartLiftHom F f).op (chartTautSection (sliceExtension F) A) = x
        rw [hlf]
        exact hl
    exact NatIso.isIso_of_isIso_app _
  exact NatIso.isIso_of_isIso_app _

open scoped Pseudofunctor.StrongTrans in
set_option backward.isDefEq.respectTransparency false in
/-- Every section of `chartSectionFunctor G W` over `Z` lifts along an étale surjective
scheme morphism `gSch : U' ⟶ U` (where `Z.base = U`) to a scheme chart over `W`. -/
private theorem chartSection_etaleAtlas_lift
    (G : Pseudofunctor (LocallyDiscrete Scheme.{0}ᵒᵖ) Cat.{0, 1})
    (W : AlgebraicSpaceEtaleObject G)
    (Z : Pseudofunctor.CoGrothendieck G)
    (U : Scheme.{0}) (hU : Z.base = U)
    (x : ((chartSectionFunctor G).obj W).obj (op Z)) :
    ∃ (A : SchemeChartEtaleObjectData G) (b : A.object ⟶ W)
      (U' : Scheme.{0}) (gSch : U' ⟶ U),
      Etale gSch ∧ Surjective gSch ∧
      ∀ (Z' : Pseudofunctor.CoGrothendieck G) (k : Z' ⟶ Z)
        (hbase : Z'.base = U') (_hk : k.base ≫ eqToHom hU = eqToHom hbase ≫ gSch),
        ∃ x' : ((chartSectionFunctor G).obj A.object).obj (op Z'),
          ((chartSectionFunctor G).map b).app (op Z') x' =
            ((chartSectionFunctor G).obj W).map k.op x := by
  rcases Z with ⟨base, fib⟩
  dsimp only at hU
  subst hU
  let s : W.V.obj.obj (op base) := x.down.1
  obtain ⟨V, a, ha⟩ := W.V.property.exists_etaleAtlas
  let aAlg : AlgSpace.ofScheme.obj V ⟶ W.V := ⟨a⟩
  have haEt : IsEtaleSpaceHom aAlg := isEtaleSpaceHom_of_etaleAtlas aAlg ha
  let vA : (ofAlgSpace (AlgSpace.ofScheme.obj V)).toSchPseudofunctor.StrongTrans G :=
    (HodgeAtoms.Stack.ofPresheafHom a).vcomp W.v
  have hvA : IsRepresentableWith (HoldsViaSome @Etale) vA :=
    compositionRepresentableEtale _ _ ((isEtaleSpaceHom_iff _).1 haEt) W.isEtale
  let Aobj : AlgebraicSpaceEtaleObject G := ⟨AlgSpace.ofScheme.obj V, vA, hvA⟩
  let A : SchemeChartEtaleObjectData G := ⟨Aobj, V, Iso.refl _⟩
  let b : A.object ⟶ W := ⟨aAlg, Iso.refl _⟩
  have hb_α : ∀ (T : Scheme.{0}ᵒᵖ) (t : (yoneda.obj V).obj T),
      (b.α T t).hom = 𝟙 _ := fun T t => by
    change (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp b.iso ⟨T⟩)).hom.app
      (ULift.up (Discrete.mk t)) = 𝟙 _
    rw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
    rfl
  let sHom : yoneda.obj base ⟶ W.V.obj := yonedaEquiv.symm s
  let U' : Scheme.{0} := ha.relativelyRepresentable.pullback sHom
  let s' : U' ⟶ V := ha.relativelyRepresentable.fst' sHom
  let gSch : U' ⟶ base := ha.relativelyRepresentable.snd sHom
  have hEt : Etale gSch := ha.etale_snd sHom
  have hSurj : Surjective gSch := ha.surjective_snd sHom
  have sq := ha.relativelyRepresentable.isPullback' sHom
  have hs_lift : a.app (op U') s' = W.V.obj.map gSch.op s := by
    have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app sq.w (op U')) (𝟙 U')
    change a.app (op U') (𝟙 U' ≫ s') = W.V.obj.map (𝟙 U' ≫ gSch).op s at h1
    simpa only [Category.id_comp] using h1
  refine ⟨A, b, U', gSch, hEt, hSurj, ?_⟩
  rintro ⟨base', fib'⟩ k hbase hk
  dsimp only at hbase hk
  subst hbase
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at hk
  let xRes : ((chartSectionFunctor G).obj W).obj (op ⟨U', fib'⟩) :=
    ((chartSectionFunctor G).obj W).map k.op x
  have hxRes_s : xRes.down.1 = W.V.obj.map gSch.op s := by
    change W.V.obj.map k.base.op s = W.V.obj.map gSch.op s
    rw [hk]
  have hs_eq : a.app (op U') s' = xRes.down.1 := hs_lift.trans hxRes_s.symm
  let x' : ((chartSectionFunctor G).obj A.object).obj (op ⟨U', fib'⟩) :=
    ULift.up ⟨s', xRes.down.2 ≫ (W.v.app ⟨op U'⟩).toFunctor.map
      (⟨hs_eq.symm⟩ : ULift.up.{1, 0} (Discrete.mk xRes.down.1) ⟶
        ULift.up.{1, 0} (Discrete.mk (a.app (op U') s')))⟩
  refine ⟨x', ?_⟩
  change ((chartSectionFunctor G).map b).app (op ⟨U', fib'⟩) x' = xRes
  refine chartSection_mk_eq hs_eq ?_
  change ((xRes.down.2 ≫ (W.v.app ⟨op U'⟩).toFunctor.map
      (⟨hs_eq.symm⟩ : ULift.up.{1, 0} (Discrete.mk xRes.down.1) ⟶
        ULift.up.{1, 0} (Discrete.mk (a.app (op U') s')))) ≫
      (b.α (op U') s').hom) ≫
      (W.v.app ⟨op U'⟩).toFunctor.map
        (⟨hs_eq⟩ : ULift.up.{1, 0} (Discrete.mk (a.app (op U') s')) ⟶
          ULift.up.{1, 0} (Discrete.mk xRes.down.1)) = xRes.down.2
  erw [hb_α, Category.comp_id, Category.assoc, ← Functor.map_comp]
  have hd : ((⟨hs_eq.symm⟩ : ULift.up.{1, 0} (Discrete.mk xRes.down.1) ⟶
        ULift.up.{1, 0} (Discrete.mk (a.app (op U') s'))) ≫
      (⟨hs_eq⟩ : ULift.up.{1, 0} (Discrete.mk (a.app (op U') s')) ⟶
        ULift.up.{1, 0} (Discrete.mk xRes.down.1))) =
      𝟙 (ULift.up.{1, 0} (Discrete.mk xRes.down.1)) := Discrete.hom_eq
  rw [hd]
  erw [(W.v.app ⟨op U'⟩).toFunctor.map_id, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
/-- An étale surjective morphism `gSch : U' ⟶ (AsSmall.down.obj Y).base.left` induces a
single-arrow covering sieve of `Y` in the transported big fppf topology. -/
private theorem bigFlat_etaleSurj_singleton_mem_inducedTopology
    {S : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (site : @StackBigFlatSite S F (fun T => hF (op T)))
    (Y : AsSmall.{1} (Pseudofunctor.CoGrothendieck F))
    (U' : Scheme.{0}) (gSch : U' ⟶ (AsSmall.down.obj Y).base.left)
    (hEt : Etale gSch) (hSurj : Surjective gSch) :
    let Y₀ := AsSmall.down.obj Y
    let T' : Over S := Over.mk (gSch ≫ Y₀.base.hom)
    let gOver : T' ⟶ Y₀.base := Over.homMk gSch rfl
    let Y'₀ : Pseudofunctor.CoGrothendieck F :=
      ⟨T', (F.map gOver.op.toLoc).toFunctor.obj Y₀.fiber⟩
    let g₀ : Y'₀ ⟶ Y₀ := ⟨gOver, 𝟙 _⟩
    let g : AsSmall.up.obj Y'₀ ⟶ Y := AsSmall.up.map g₀
    Sieve.generate (Presieve.singleton g) ∈
      ((AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _).inducedTopology
        site.siteTopology) Y := by
  intro Y₀ T' gOver Y'₀ g₀ g
  let : (AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _).IsEquivalence :=
    (AsSmall.equiv (C := Pseudofunctor.CoGrothendieck F)).isEquivalence_inverse
  have : (AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _).IsCoverDense
      site.siteTopology :=
    ⟨fun U => site.siteTopology.superset_covering
      (fun _ f _ => ⟨⟨AsSmall.up.obj U, f, 𝟙 U, Category.comp_id f⟩⟩)
      (site.siteTopology.top_mem U)⟩
  rw [Functor.mem_inducedTopology_iff_of_isCoverDense,
    bigFlatSmallSiteTopFppfChar F hF site Y₀,
    Scheme.fppfTopology.mem_over_iff, Sieve.overEquiv_apply,
    ← Sieve.functorPushforward_comp,
    ← Sieve.functorPushforward_comp,
    ← Sieve.generate_map_eq_functorPushforward]
  apply Precoverage.generate_mem_toGrothendieck (J := Scheme.fppfPrecoverage)
  constructor
  · intro pt
    obtain ⟨pt', hpt'⟩ := hSurj.1 pt
    exact ⟨_, _, Presieve.map.of (Presieve.map.of (Presieve.singleton_self g)), pt', hpt'⟩
  · rintro _ _ ⟨h⟩
    cases h
    have hflat := Etale.iff_flat_and_formallyUnramified.mp hEt
    exact ⟨hflat.1, hflat.2.2⟩

attribute [local irreducible] schemeChartToBigFlat sliceExtensionTotalComparison
  sliceLiftFunctor chartSectionFunctor sliceExtension chartSectionSchemeChartHom in
set_option backward.isDefEq.respectTransparency false in
/-- Every section of the transported chart-section presheaf lifts locally in the
big fppf topology to a scheme chart via an étale atlas of the algebraic space. -/
private theorem chartSectionFunctor_localLift
    {S : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (site : @StackBigFlatSite S F (fun T => hF (op T))) :
    let G := sliceExtension F
    let K := (AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _).inducedTopology
      site.siteTopology
    let p := inducedFunctor (fun A : SchemeChartEtaleObjectData G => A.object)
    let q := schemeChartToBigFlat F ⋙
      (AsSmall.up : Pseudofunctor.CoGrothendieck F ⥤ AsSmall.{1} _)
    let H := chartSectionFunctor G ⋙
      (Functor.whiskeringLeft _ _ _).obj (AsSmall.down ⋙ sliceLiftFunctor F).op
    ∀ (W : AlgebraicSpaceEtaleObject G) (Y : AsSmall.{1} (Pseudofunctor.CoGrothendieck F))
      (s : (H.obj W).obj (op Y)),
      ∃ R : Sieve Y, R ∈ K Y ∧
        ∀ (Y' : AsSmall.{1} (Pseudofunctor.CoGrothendieck F)) (g : Y' ⟶ Y), R.arrows g →
          ∃ (e : InducedCategory (AlgebraicSpaceEtaleObject G)
              (fun A : SchemeChartEtaleObjectData G => A.object))
            (a : p.obj e ⟶ W) (y : Y' ⟶ q.obj e),
            (H.map a).app (op Y') (((chartSectionSchemeChartHom F).app e).app (op Y') y) =
              (H.obj W).map g.op s := by
  intro G K p q H W Y x
  have : IsIso (chartSectionSchemeChartHom F) := chartSectionSchemeChartHom_isIso F
  let θ := asIso (chartSectionSchemeChartHom F)
  let Y₀ : Pseudofunctor.CoGrothendieck F := AsSmall.down.obj Y
  obtain ⟨A, b, U', gSch, hEt, hSurj, hLiftSec⟩ :=
    chartSection_etaleAtlas_lift G W ((sliceLiftFunctor F).obj Y₀) Y₀.base.left
      (sliceLiftFunctor_obj_base F Y₀) x
  let T' : Over S := Over.mk (gSch ≫ Y₀.base.hom)
  let gOver : T' ⟶ Y₀.base := Over.homMk gSch rfl
  let Y'₀ : Pseudofunctor.CoGrothendieck F :=
    ⟨T', (F.map gOver.op.toLoc).toFunctor.obj Y₀.fiber⟩
  let g₀ : Y'₀ ⟶ Y₀ := ⟨gOver, 𝟙 _⟩
  let Y' : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) := AsSmall.up.obj Y'₀
  let g : Y' ⟶ Y := AsSmall.up.map g₀
  have hR_mem : Sieve.generate (Presieve.singleton g) ∈ K Y :=
    bigFlat_etaleSurj_singleton_mem_inducedTopology F hF site Y U' gSch hEt hSurj
  obtain ⟨x', hbx'⟩ := hLiftSec ((sliceLiftFunctor F).obj Y'₀) ((sliceLiftFunctor F).map g₀)
    (sliceLiftFunctor_obj_base F Y'₀) (sliceLiftFunctor_map_base F g₀)
  let y₀ : Y' ⟶ q.obj A := (θ.inv.app A).app (op Y') x'
  have hy₀ : (θ.hom.app A).app (op Y') y₀ = x' :=
    ConcreteCategory.congr_hom
      (NatTrans.congr_app (NatTrans.congr_app θ.inv_hom_id A) (op Y')) x'
  refine ⟨Sieve.generate (Presieve.singleton g), hR_mem, ?_⟩
  rintro Z k ⟨_, h, _, ⟨⟩, rfl⟩
  refine ⟨A, b, h ≫ y₀, ?_⟩
  have h1 : (θ.hom.app A).app (op Z) (h ≫ y₀) = (H.obj (p.obj A)).map h.op x' := by
    rw [← hy₀]
    exact NatTrans.naturality_apply (θ.hom.app A) h.op y₀
  change (H.map b).app (op Z) ((θ.hom.app A).app (op Z) (h ≫ y₀)) = (H.obj W).map (h ≫ g).op x
  rw [h1]
  erw [NatTrans.naturality_apply (H.map b) h.op x']
  change (H.obj W).map h.op (((chartSectionFunctor G).map b).app
      (op ((sliceLiftFunctor F).obj Y'₀)) x') =
    (H.obj W).map (h ≫ g).op x
  rw [hbx']
  change (H.obj W).map h.op ((H.obj W).map g.op x) = (H.obj W).map (h ≫ g).op x
  rw [op_comp, Functor.map_comp_apply]

end HodgeAtoms.Stack

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry CategoryTheory.Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- For the transported big fppf topology, the left Kan extension of sheafified
Yoneda from scheme charts to the small étale site preserves binary products and
pullbacks whenever the small étale site has them.
Step of `big_flat_small_u_data`. -/
@[blueprint "big_flat_small_u_limits"]
theorem bigFlatSmallULimits
    {S : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over S))
    (site : @StackBigFlatSite S F (fun T => hF (op T)))
    (_hDM : IsDeligneMumford (StackOver.ofSlice F hF hStk).X)
    [HasBinaryProducts (AlgebraicSpaceEtaleObject (sliceExtension F))]
    [HasPullbacks (AlgebraicSpaceEtaleObject (sliceExtension F))]
    (K : GrothendieckTopology (AsSmall.{1} (Pseudofunctor.CoGrothendieck F)))
    (hK : K =
      (AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _).inducedTopology
        site.siteTopology) :
    let u := (inducedFunctor
      (fun A : SchemeChartEtaleObjectData (sliceExtension F) => A.object)).leftKanExtension
      (((schemeChartToBigFlat F ⋙
        (AsSmall.up : Pseudofunctor.CoGrothendieck F ⥤ AsSmall.{1} _)) ⋙ yoneda) ⋙
        presheafToSheaf K (Type 1))
    PreservesLimitsOfShape (Discrete WalkingPair) u ∧
      PreservesLimitsOfShape WalkingCospan u := by
  subst K
  let G := sliceExtension F
  let p := inducedFunctor (fun A : SchemeChartEtaleObjectData G => A.object)
  let q := schemeChartToBigFlat F ⋙
    (AsSmall.up : Pseudofunctor.CoGrothendieck F ⥤ AsSmall.{1} _)
  let H := chartSectionFunctor G ⋙
    (Functor.whiskeringLeft _ _ _).obj (AsSmall.down ⋙ sliceLiftFunctor F).op
  have : PreservesLimitsOfShape (Discrete WalkingPair) (chartSectionFunctor G) :=
    chartSectionFunctor_preservesBinaryProducts (StackOver.ofSlice F hF hStk).X _hDM
  have : PreservesLimitsOfShape WalkingCospan (chartSectionFunctor G) :=
    chartSectionFunctor_preservesPullbacks G
  have : PreservesLimitsOfShape (Discrete WalkingPair) H :=
    preservesLimitsOfShape_of_evaluation _ _ fun Y =>
      comp_preservesLimitsOfShape (chartSectionFunctor G)
        ((evaluation (Pseudofunctor.CoGrothendieck G)ᵒᵖ (Type 1)).obj
          ((AsSmall.down ⋙ sliceLiftFunctor F).op.obj Y))
  have : PreservesLimitsOfShape WalkingCospan H :=
    preservesLimitsOfShape_of_evaluation _ _ fun Y =>
      comp_preservesLimitsOfShape (chartSectionFunctor G)
        ((evaluation (Pseudofunctor.CoGrothendieck G)ᵒᵖ (Type 1)).obj
          ((AsSmall.down ⋙ sliceLiftFunctor F).op.obj Y))
  have : IsIso (chartSectionSchemeChartHom F) := chartSectionSchemeChartHom_isIso F
  exact lan_preserves_limits_of_local_lift
    ((AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _).inducedTopology
      site.siteTopology)
    p q H (asIso (chartSectionSchemeChartHom F))
    (chartSectionFunctor_localLift F hF site)

end HodgeAtoms.Stack
