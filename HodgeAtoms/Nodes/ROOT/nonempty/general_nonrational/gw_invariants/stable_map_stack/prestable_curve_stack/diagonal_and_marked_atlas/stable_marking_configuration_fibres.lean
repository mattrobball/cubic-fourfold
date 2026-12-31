module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
public import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076_stable_family»
public import HodgeAtoms.Nodes.def.stack_layer.users.concepts.universal_stable_marked_curve
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076_stable_family».api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.diagonal_and_marked_atlas.stable_marking_configuration_fibres.marked_curve_smooth_locus
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.diagonal_and_marked_atlas.stable_marking_configuration_fibres.presheaf_open_immersion_of_lfp_formally_etale_mono
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.diagonal_and_marked_atlas.stable_marking_configuration_fibres.prestable_chart_fiber_space_rep
import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.universal_stable_marked_curve.is_stable_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism_public.ofPointedFunctor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism_public.ofPointedPullbackIso
import Mathlib.AlgebraicGeometry.Morphisms.IsIso
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.CategoryTheory.Sites.Sheaf
import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.LocusBaseChange
import StacksFrontier.AlgebraicGeometry.Spaces.RelativeMorphism
import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Descent
import TauCeti.AlgebraicGeometry.Morphisms.Thickening
import TauCeti.AlgebraicGeometry.Sites.Fpqc

public noncomputable section

open CategoryTheory AlgebraicGeometry Limits Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.def.stack_layer.slice_extension

attribute [local instance] CategoryTheory.uliftCategory

namespace HodgeAtoms.Stack

universe u

private theorem smcf_descend_cover {G₁ G₂ : SchemePresheaf.{u}} (hG₁ : IsAlgebraicSpace G₁)
    (hG₂ : IsAlgebraicSpace G₂) (φ : G₁ ⟶ G₂) [Mono φ]
    {V : Scheme.{u}} (𝒲 : Scheme.Cover.{u} Scheme.etalePrecoverage V)
    (v : yoneda.obj V ⟶ G₂)
    (hloc : ∀ α : 𝒲.I₀, ∃ zα : yoneda.obj (𝒲.X α) ⟶ G₁, zα ≫ φ = yoneda.map (𝒲.f α) ≫ v) :
    ∃ z : yoneda.obj V ⟶ G₁, z ≫ φ = v := by
  have yonedaEquiv_map_comp : ∀ {G : SchemePresheaf.{u}} {X Y : Scheme.{u}}
      (g : Y ⟶ X) (w : yoneda.obj X ⟶ G),
      yonedaEquiv (yoneda.map g ≫ w) = G.map g.op (yonedaEquiv w) := fun {G X Y} g w => by
    have h := ConcreteCategory.congr_hom (w.naturality g.op) (𝟙 X)
    simpa [yonedaEquiv] using h
  have hmem : Sieve.ofArrows 𝒲.X 𝒲.f ∈ Scheme.fppfTopology V :=
    Scheme.etaleTopology_le_fppfTopology V (Scheme.Cover.mem_grothendieckTopology 𝒲)
  have hUnpack : ∀ {Y : Scheme.{u}} {g : Y ⟶ V},
      Sieve.ofArrows 𝒲.X 𝒲.f g → ∃ (α : 𝒲.I₀) (h : Y ⟶ 𝒲.X α), h ≫ 𝒲.f α = g := by
    rintro Y g ⟨_, h, _, ⟨α⟩, hh⟩
    exact ⟨α, h, hh⟩
  let sf : Presieve.FamilyOfElements G₁ (Sieve.ofArrows 𝒲.X 𝒲.f).arrows :=
    fun Y g hg =>
      let α := (hUnpack hg).choose
      let h := (hUnpack hg).choose_spec.choose
      (yoneda.map h ≫ (hloc α).choose).app (op Y) (𝟙 Y)
  have hsf_compat : sf.Compatible := by
    intro Y₁ Y₂ Y₀ g₁ g₂ f₁ f₂ h₁ h₂ hcomm
    let α₁ := (hUnpack h₁).choose
    let u₁ := (hUnpack h₁).choose_spec.choose
    have hu₁ : u₁ ≫ 𝒲.f α₁ = f₁ := (hUnpack h₁).choose_spec.choose_spec
    let α₂ := (hUnpack h₂).choose
    let u₂ := (hUnpack h₂).choose_spec.choose
    have hu₂ : u₂ ≫ 𝒲.f α₂ = f₂ := (hUnpack h₂).choose_spec.choose_spec
    have heq_hom : (yoneda.map (g₁ ≫ u₁) ≫ (hloc α₁).choose) ≫ φ =
        (yoneda.map (g₂ ≫ u₂) ≫ (hloc α₂).choose) ≫ φ := by
      rw [Category.assoc, (hloc α₁).choose_spec, Category.assoc, (hloc α₂).choose_spec,
        ← Category.assoc, ← Category.assoc, ← Functor.map_comp, ← Functor.map_comp,
        Category.assoc, hu₁, Category.assoc, hu₂, hcomm]
    have heq_G : yoneda.map (g₁ ≫ u₁) ≫ (hloc α₁).choose =
        yoneda.map (g₂ ≫ u₂) ≫ (hloc α₂).choose := (cancel_mono φ).mp heq_hom
    have h1 : G₁.map g₁.op (sf f₁ h₁) =
        yonedaEquiv (yoneda.map (g₁ ≫ u₁) ≫ (hloc α₁).choose) := by
      change G₁.map g₁.op (yonedaEquiv (yoneda.map u₁ ≫ (hloc α₁).choose)) = _
      rw [← yonedaEquiv_map_comp, ← Category.assoc, ← Functor.map_comp]
    have h2 : G₁.map g₂.op (sf f₂ h₂) =
        yonedaEquiv (yoneda.map (g₂ ≫ u₂) ≫ (hloc α₂).choose) := by
      change G₁.map g₂.op (yonedaEquiv (yoneda.map u₂ ≫ (hloc α₂).choose)) = _
      rw [← yonedaEquiv_map_comp, ← Category.assoc, ← Functor.map_comp]
    rw [h1, h2, heq_G]
  obtain ⟨xV, hxV, -⟩ :=
    ((isSheaf_iff_isSheaf_of_type Scheme.fppfTopology G₁).1 hG₁.isSheaf)
      (Sieve.ofArrows 𝒲.X 𝒲.f) hmem sf hsf_compat
  let z : yoneda.obj V ⟶ G₁ := yonedaEquiv.symm xV
  have hz_loc : ∀ α : 𝒲.I₀, yoneda.map (𝒲.f α) ≫ z = (hloc α).choose := by
    intro α
    have hα_mem : Sieve.ofArrows 𝒲.X 𝒲.f (𝒲.f α) :=
      ⟨𝒲.X α, 𝟙 (𝒲.X α), 𝒲.f α, ⟨α⟩, Category.id_comp _⟩
    have h1 : yonedaEquiv (yoneda.map (𝒲.f α) ≫ z) = sf (𝒲.f α) hα_mem := by
      rw [yonedaEquiv_map_comp]
      change G₁.map (𝒲.f α).op (yonedaEquiv (yonedaEquiv.symm xV)) = sf (𝒲.f α) hα_mem
      rw [Equiv.apply_symm_apply]
      exact hxV (𝒲.f α) hα_mem
    let β := (hUnpack hα_mem).choose
    let u := (hUnpack hα_mem).choose_spec.choose
    have hu : u ≫ 𝒲.f β = 𝒲.f α := (hUnpack hα_mem).choose_spec.choose_spec
    have h2 : (yoneda.map u ≫ (hloc β).choose) ≫ φ = (hloc α).choose ≫ φ := by
      rw [Category.assoc, (hloc β).choose_spec, (hloc α).choose_spec,
        ← Category.assoc, ← Functor.map_comp, hu]
    have h3 : yoneda.map u ≫ (hloc β).choose = (hloc α).choose := (cancel_mono φ).mp h2
    apply yonedaEquiv.injective
    rw [h1]
    change yonedaEquiv (yoneda.map u ≫ (hloc β).choose) = yonedaEquiv (hloc α).choose
    rw [h3]
  refine ⟨z, ?_⟩
  apply yonedaEquiv.injective
  apply ((isSheaf_iff_isSheaf_of_type Scheme.fppfTopology G₂).1 hG₂.isSheaf
    (Sieve.ofArrows 𝒲.X 𝒲.f) hmem).isSeparatedFor.ext
  intro Y g hg
  obtain ⟨α, h, rfl⟩ := hUnpack hg
  rw [← yonedaEquiv_map_comp, ← yonedaEquiv_map_comp]
  congr 1
  rw [Functor.map_comp, Category.assoc, ← Category.assoc (yoneda.map (𝒲.f α)), hz_loc α,
    (hloc α).choose_spec, ← Category.assoc, ← Functor.map_comp]

private theorem smcf_section_eq_pullback {X B₁ B₂ : Scheme.{u}} (π : X ⟶ B₁) (s₁ s₂ : B₁ ⟶ X)
    (hs₁ : s₁ ≫ π = 𝟙 B₁) (hs₂ : s₂ ≫ π = 𝟙 B₁) (f : B₂ ⟶ B₁) (b₂ : B₂)
    (heq : s₁ (f b₂) = s₂ (f b₂)) :
    Limits.pullback.lift (f ≫ s₁) (𝟙 B₂) (by rw [Category.assoc, hs₁, Category.comp_id, Category.id_comp]) b₂ =
    Limits.pullback.lift (f ≫ s₂) (𝟙 B₂) (by rw [Category.assoc, hs₂, Category.comp_id, Category.id_comp]) b₂ := by
  let b₁ : B₁ := f b₂
  have hπs₁ : π (s₁ b₁) = b₁ := congrArg (fun φ : B₁ ⟶ B₁ => φ.base b₁) hs₁
  let φ₁ : X.residueField (s₁ b₁) ⟶ B₁.residueField b₁ := s₁.residueFieldMap b₁
  let φ₂ : X.residueField (s₁ b₁) ⟶ B₁.residueField b₁ :=
    (X.residueFieldCongr heq).hom ≫ s₂.residueFieldMap b₁
  let ψ : B₁.residueField b₁ ⟶ X.residueField (s₁ b₁) :=
    (B₁.residueFieldCongr hπs₁.symm).hom ≫ π.residueFieldMap (s₁ b₁)
  have hψφ₁ : ψ ≫ φ₁ = 𝟙 (B₁.residueField b₁) := by
    dsimp only [ψ, φ₁]
    rw [Category.assoc, ← Scheme.residueFieldMap_comp,
      Scheme.Hom.residueFieldMap_congr hs₁ b₁]
    erw [Scheme.residueFieldMap_id, Category.comp_id]
    exact (B₁.residueFieldCongr hπs₁.symm).hom_inv_id
  have hψφ₂ : ψ ≫ φ₂ = 𝟙 (B₁.residueField b₁) := by
    dsimp only [ψ, φ₂]
    rw [Category.assoc, ← Category.assoc (π.residueFieldMap (s₁ b₁)),
      Scheme.Hom.residueFieldMap_congr' (f := π) heq, Category.assoc,
      ← Scheme.residueFieldMap_comp, Scheme.Hom.residueFieldMap_congr hs₂ b₁]
    erw [Scheme.residueFieldMap_id, Category.comp_id,
      Scheme.residueFieldCongr_trans_hom, Scheme.residueFieldCongr_trans_hom,
      Scheme.residueFieldCongr_refl]
    rfl
  have hφ₁_inj : Function.Injective φ₁.hom := RingHom.injective φ₁.hom
  have hφ₁ψ : φ₁ ≫ ψ = 𝟙 (X.residueField (s₁ b₁)) := by
    ext z
    apply hφ₁_inj
    exact ConcreteCategory.congr_hom hψφ₁ (φ₁.hom z)
  have hφ12 : φ₁ = φ₂ := by
    calc φ₁ = φ₁ ≫ 𝟙 _ := (Category.comp_id _).symm
      _ = φ₁ ≫ (ψ ≫ φ₂) := by rw [hψφ₂]
      _ = (φ₁ ≫ ψ) ≫ φ₂ := (Category.assoc _ _ _).symm
      _ = φ₂ := by rw [hφ₁ψ, Category.id_comp]
  have hs12_spec : B₁.fromSpecResidueField b₁ ≫ s₁ = B₁.fromSpecResidueField b₁ ≫ s₂ := by
    rw [← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField s₁ b₁,
      ← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField s₂ b₁]
    change Spec.map φ₁ ≫ X.fromSpecResidueField (s₁ b₁) = _
    rw [hφ12]
    dsimp only [φ₂]
    rw [Spec.map_comp, Category.assoc, Scheme.residueFieldCongr_fromSpecResidueField heq]
  have hfs12 : B₂.fromSpecResidueField b₂ ≫ f ≫ s₁ = B₂.fromSpecResidueField b₂ ≫ f ≫ s₂ := by
    rw [← Category.assoc, ← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField f b₂,
      Category.assoc, hs12_spec, ← Category.assoc,
      Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField f b₂, Category.assoc]
  have hpb_eq : B₂.fromSpecResidueField b₂ ≫
      Limits.pullback.lift (f ≫ s₁) (𝟙 B₂) (by rw [Category.assoc, hs₁, Category.comp_id, Category.id_comp]) =
      B₂.fromSpecResidueField b₂ ≫
      Limits.pullback.lift (f ≫ s₂) (𝟙 B₂) (by rw [Category.assoc, hs₂, Category.comp_id, Category.id_comp]) := by
    apply Limits.pullback.hom_ext
    · rw [Category.assoc, Limits.pullback.lift_fst, Category.assoc, Limits.pullback.lift_fst, hfs12]
    · rw [Category.assoc, Limits.pullback.lift_snd, Category.assoc, Limits.pullback.lift_snd]
  obtain ⟨t₀, ht₀⟩ := (Scheme.range_fromSpecResidueField b₂).symm.subset rfl
  have hpt := congrArg (fun φ : Spec (B₂.residueField b₂) ⟶ Limits.pullback π f => φ.base t₀) hpb_eq
  simpa [Scheme.Hom.comp_apply, ht₀] using hpt

private lemma smcf_isPullback_of_iso_id {X Y B : SchemePresheaf.{u}}
    (e : X ⟶ Y) [IsIso e] (p : X ⟶ B) (q : Y ⟶ B) (h : e ≫ q = p) :
    IsPullback e p q (𝟙 B) :=
  IsPullback.of_horiz_isIso (CommSq.mk (h.trans (Category.comp_id p).symm))

private lemma smcf_mono_of_open {H X : SchemePresheaf.{u}} {j : H ⟶ X}
    (hj_open : (@IsOpenImmersion).presheaf j) : Mono j := by
  refine ⟨fun {Z} f₁ f₂ hf => ?_⟩
  ext W s
  let s₁ : yoneda.obj W.unop ⟶ H := yonedaEquiv.symm (f₁.app W s)
  let s₂ : yoneda.obj W.unop ⟶ H := yonedaEquiv.symm (f₂.app W s)
  have hsq : s₁ ≫ j = s₂ ≫ j := by
    apply yonedaEquiv.injective
    simpa [s₁, s₂, yonedaEquiv] using ConcreteCategory.congr_hom (NatTrans.congr_app hf W) s
  obtain ⟨U, w, fU, hpb⟩ := hj_open.1 (s₁ ≫ j)
  have : IsOpenImmersion w := hj_open.2 (s₁ ≫ j) fU w hpb
  have : Mono (yoneda.map w) := inferInstance
  let l₁ : yoneda.obj W.unop ⟶ yoneda.obj U := hpb.lift s₁ (𝟙 _) (by simp)
  let l₂ : yoneda.obj W.unop ⟶ yoneda.obj U := hpb.lift s₂ (𝟙 _) (by simp [hsq])
  have hl : l₁ = l₂ := by
    rw [← cancel_mono (yoneda.map w)]
    exact (hpb.lift_snd _ _ _).trans (hpb.lift_snd _ _ _).symm
  have hs12 : s₁ = s₂ := by
    calc s₁ = l₁ ≫ fU := (hpb.lift_fst _ _ _).symm
      _ = l₂ ≫ fU := congrArg (· ≫ fU) hl
      _ = s₂ := hpb.lift_fst _ _ _
  exact yonedaEquiv.symm.injective hs12

private def smcf_constIso {W : Scheme.{u}} {r : ℕ} (P : PointedPrestableFamily W r) :
    (⟨P, P.toBase, Category.comp_id _⟩ : PrestableMap (𝟙 W) r) ≅
      PrestableMap.const P (𝟙 W) (Category.id_comp _) :=
  PrestableMap.isoMk (Iso.refl P) (by simp [PrestableMap.const])

private theorem smcf_isStable_iff_dualGraph {W : Scheme.{u}} {r : ℕ}
    (P : PointedPrestableFamily W r) :
    PrestableMap.IsStableMap (q := 𝟙 W) ⟨P, P.toBase, Category.comp_id _⟩ ↔
      ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (x : Spec (.of Ω) ⟶ W),
        (P.pullback x).dualGraph.IsStable := by
  rw [PrestableMap.isStableMap_iff_of_iso (smcf_constIso P), PrestableMap.isStableMap_const_iff]

private theorem smcf_dualGraph_isStable_of_iso {Ω : Type u} [Field Ω] [IsSepClosed Ω] {r : ℕ}
    {P Q : PointedPrestableFamily (Spec (.of Ω)) r} (e : P ≅ Q) (hP : P.dualGraph.IsStable) :
    Q.dualGraph.IsStable := by
  rw [← PrestableMap.isStableFiber_const_iff P (𝟙 _) (Category.id_comp _)] at hP
  rw [← PrestableMap.isStableFiber_const_iff Q (𝟙 _) (Category.id_comp _)]
  exact PrestableMap.IsStableFiber.of_iso
    (PrestableMap.isoMk e (by simp [PrestableMap.const, e.hom.hom_comp_toBase])) hP

private theorem smcf_isStable_of_surjective_pullback {V₀ V' : Scheme.{u}} {r : ℕ}
    (Q' : PointedPrestableFamily V' r) (i' : V₀ ⟶ V') [Surjective i']
    (h : PrestableMap.IsStableMap (q := 𝟙 V₀)
      ⟨Q'.pullback i', (Q'.pullback i').toBase, Category.comp_id _⟩) :
    PrestableMap.IsStableMap (q := 𝟙 V') ⟨Q', Q'.toBase, Category.comp_id _⟩ := by
  rw [PrestableMap.isStableMap_iff_of_iso (smcf_constIso Q')]
  refine PrestableMap.IsStableMap.of_pullback i' ?_
  rw [PrestableMap.pullback_const, PrestableMap.isStableMap_const_iff]
  exact (smcf_isStable_iff_dualGraph (Q'.pullback i')).mp h

private theorem smcf_ofPointed_isStable {V : Scheme.{u}} {r : ℕ}
    (Q : PointedPrestableFamily V r)
    (hQ : PrestableMap.IsStableMap (q := 𝟙 V) ⟨Q, Q.toBase, Category.comp_id _⟩) :
    (MarkedCurveFamily.ofPointed Q).IsStable := by
  rw [MarkedCurveFamily.isStable_def]
  intro K _ _ sK F P eP ⟨heP_base, heP_mark⟩
  let eP_pull : MarkedCurveFamily.ofPointed P ≅ MarkedCurveFamily.ofPointed (Q.pullback sK) :=
    { hom := MarkedCurveFamily.homMk eP.hom heP_base heP_mark
      inv := MarkedCurveFamily.homMk eP.inv
        ((Iso.inv_comp_eq eP).2 heP_base.symm)
        (fun j => (Iso.comp_inv_eq eP).2 (heP_mark j).symm)
      hom_inv_id := MarkedCurveFamily.hom_ext eP.hom_inv_id
      inv_hom_id := MarkedCurveFamily.hom_ext eP.inv_hom_id } ≪≫
    (MarkedCurveFamily.ofPointedPullbackIso sK Q).symm
  let ψK : P.total ≅ (Q.pullback sK).total :=
    yoneda.preimageIso
      { hom := eP_pull.hom.1.left.hom
        inv := eP_pull.inv.1.left.hom
        hom_inv_id := by
          have h := congrArg (fun φ => φ.1.left.hom) eP_pull.hom_inv_id
          rw [MarkedCurveFamily.comp_left_hom, MarkedCurveFamily.id_left_hom] at h
          exact h
        inv_hom_id := by
          have h := congrArg (fun φ => φ.1.left.hom) eP_pull.inv_hom_id
          rw [MarkedCurveFamily.comp_left_hom, MarkedCurveFamily.id_left_hom] at h
          exact h }
  have hψK_hom : yoneda.map ψK.hom = eP_pull.hom.1.left.hom := yoneda.map_preimage _
  have hψK_base : ψK.hom ≫ (Q.pullback sK).toBase = P.toBase := by
    apply Functor.map_injective yoneda
    rw [Functor.map_comp, hψK_hom]
    have h := congrArg InducedCategory.Hom.hom (Over.w eP_pull.hom.1)
    exact h
  have hψK_mark : ∀ j, P.marking j ≫ ψK.hom = (Q.pullback sK).marking j := fun j => by
    apply Functor.map_injective yoneda
    rw [Functor.map_comp, hψK_hom]
    have h := congrArg InducedCategory.Hom.hom (eP_pull.hom.2 j)
    exact h
  let φK : P ≅ Q.pullback sK :=
    { hom := ⟨ψK.hom, hψK_base, hψK_mark⟩
      inv := ⟨ψK.inv, by rw [← hψK_base, ← Category.assoc, ψK.inv_hom_id, Category.id_comp],
        fun j => by rw [← hψK_mark j, Category.assoc, ψK.hom_inv_id, Category.comp_id]⟩
      hom_inv_id := PointedPrestableFamily.hom_ext ψK.hom_inv_id
      inv_hom_id := PointedPrestableFamily.hom_ext ψK.inv_hom_id }
  have hQ_pull : PrestableMap.IsStableMap (q := 𝟙 (Spec (.of K)))
      ⟨Q.pullback sK, (Q.pullback sK).toBase, Category.comp_id _⟩ := by
    rw [smcf_isStable_iff_dualGraph]
    have h1 := PrestableMap.IsStableMap.pullback
      ((PrestableMap.isStableMap_iff_of_iso (smcf_constIso Q)).mp hQ) sK
    rw [PrestableMap.pullback_const, PrestableMap.isStableMap_const_iff] at h1
    exact h1
  exact PrestableMap.IsStableMap.of_iso (PrestableMap.isoMk φK.symm φK.inv.hom_comp_toBase) hQ_pull

private theorem smcf_isStable_of_pullbackIso {V W : Scheme.{u}} {r : ℕ}
    {E : MarkedCurveFamily V r} (hE_st : E.IsStable) (f : W ⟶ V)
    (Q : PointedPrestableFamily W r)
    (eQ : (E.pullback f).space.left.obj ≅ yoneda.obj Q.total)
    (heQ_base : eQ.hom ≫ yoneda.map Q.toBase = (E.pullback f).space.hom.hom)
    (heQ_mark : ∀ j : Fin r,
      yoneda.map (Q.marking j) ≫ eQ.inv ≫ pullback.fst E.space.hom.hom (yoneda.map f) =
        yoneda.map f ≫ (E.marking j).hom) :
    PrestableMap.IsStableMap (q := 𝟙 W) ⟨Q, Q.toBase, Category.comp_id _⟩ := by
  rw [smcf_isStable_iff_dualGraph]
  intro K _ _ s
  let sV : Spec (.of K) ⟶ V := s ≫ f
  let eQ' : pullback E.space.hom.hom (yoneda.map f) ≅ yoneda.obj Q.total := eQ
  have hS1 : IsPullback (pullback.fst E.space.hom.hom (AlgSpace.ofScheme.map sV).hom)
      (pullback.snd E.space.hom.hom (AlgSpace.ofScheme.map sV).hom)
      E.space.hom.hom (AlgSpace.ofScheme.map sV).hom :=
    IsPullback.of_hasPullback _ _
  have hS2 : IsPullback (yoneda.map (Limits.pullback.fst Q.toBase s) ≫ eQ'.inv ≫
        pullback.fst E.space.hom.hom (yoneda.map f))
      (yoneda.map (Q.pullback s).toBase) E.space.hom.hom (AlgSpace.ofScheme.map sV).hom := by
    have h1 : IsPullback (yoneda.map (Limits.pullback.fst Q.toBase s))
        (yoneda.map (Q.pullback s).toBase) (yoneda.map Q.toBase) (yoneda.map s) :=
      (IsPullback.of_hasPullback Q.toBase s).map yoneda
    have h2 : IsPullback eQ'.inv (yoneda.map Q.toBase)
        (pullback.snd E.space.hom.hom (yoneda.map f)) (𝟙 _) :=
      IsPullback.of_horiz_isIso (CommSq.mk (by rw [Category.comp_id]; exact (Iso.inv_comp_eq eQ').2 heQ_base.symm))
    have h3 : IsPullback (pullback.fst E.space.hom.hom (yoneda.map f))
        (pullback.snd E.space.hom.hom (yoneda.map f)) E.space.hom.hom (yoneda.map f) :=
      IsPullback.of_hasPullback _ _
    have h23 := h2.paste_horiz h3
    erw [Category.id_comp] at h23
    change IsPullback _ _ _ (yoneda.map (s ≫ f))
    rw [Functor.map_comp]
    exact h1.paste_horiz h23
  let eFib : yoneda.obj (Q.pullback s).total ≅ pullback E.space.hom.hom (AlgSpace.ofScheme.map sV).hom :=
    hS2.isoIsPullback _ _ hS1
  have heFib_base : eFib.hom ≫ (E.pullback sV).space.hom.hom =
      yoneda.map (Q.pullback s).toBase :=
    hS2.isoIsPullback_hom_snd _ _ hS1
  have heFib_mark : ∀ j : Fin r,
      yoneda.map ((Q.pullback s).marking j) ≫ eFib.hom = ((E.pullback sV).marking j).hom := by
    intro j
    change yoneda.map ((Q.pullback s).marking j) ≫ eFib.hom =
      pullback.lift (yoneda.map sV ≫ (E.marking j).hom) (𝟙 _) _
    apply pullback.hom_ext
    · dsimp only [eFib]
      erw [Category.assoc, hS2.isoIsPullback_hom_fst _ _ hS1,
        ← Category.assoc (yoneda.map ((Q.pullback s).marking j)), ← yoneda.map_comp,
        PointedPrestableFamily.pullback_marking_fst, yoneda.map_comp, Category.assoc]
      erw [heQ_mark j]
      exact ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ (E.marking j).hom) (yoneda.map_comp s f).symm)).trans
        (pullback.lift_fst _ _ _).symm
    · dsimp only [eFib]
      erw [Category.assoc, hS2.isoIsPullback_hom_snd _ _ hS1, ← yoneda.map_comp,
        PointedPrestableFamily.pullback_marking_snd, yoneda.map_id]
      exact (pullback.lift_snd _ _ _).symm
  have hstK := (MarkedCurveFamily.isStable_def E).mp hE_st K sV (Q.pullback s) eFib ⟨heFib_base, heFib_mark⟩
  have hdg := (smcf_isStable_iff_dualGraph (Q.pullback s)).mp hstK K (𝟙 (Spec (.of K)))
  exact smcf_dualGraph_isStable_of_iso (Q.pullback s).pullbackIdIso hdg

private def smcf_mkStableObj {S V : Scheme.{u}} {r : ℕ} (gV : V ⟶ S)
    (Q : PointedPrestableFamily V r) (hQg0 : Stack.GenusZero Q.toBase)
    (hQst : PrestableMap.IsStableMap (q := 𝟙 V) ⟨Q, Q.toBase, Category.comp_id _⟩) :
    (stableMapSlicePseudofunctor (𝟙 S) r).obj ⟨op (Over.mk gV)⟩ :=
  let mapV : Q.total ⟶ Limits.pullback (𝟙 S) gV :=
    Limits.pullback.lift (Q.toBase ≫ gV) Q.toBase (by simp)
  let pm : PrestableMap (Limits.pullback.snd (𝟙 S) gV) r :=
    ⟨Q, mapV, Limits.pullback.lift_snd _ _ _⟩
  have hpm_st : pm.IsStableMap :=
    PrestableMap.IsStableMap.of_postcomp (Limits.pullback.snd (𝟙 S) gV) (Category.comp_id _)
      (PrestableMap.IsStableMap.of_iso
        (PrestableMap.isoMk (Iso.refl Q) (by
          dsimp only [pm, PrestableMap.postcomp]
          rw [Iso.refl_hom, PointedPrestableFamily.id_hom, Category.id_comp,
            Limits.pullback.lift_snd]))
        hQst)
  ⟨Core.mk ⟨pm, hQg0⟩, hpm_st⟩

private def smcf_isoStableObj {S V : Scheme.{u}} {r : ℕ} {gV : V ⟶ S}
    {X₁ X₂ : (stableMapSlicePseudofunctor (𝟙 S) r).obj ⟨op (Over.mk gV)⟩}
    (φ : X₁.obj.of.obj.curve ≅ X₂.obj.of.obj.curve) : X₁ ≅ X₂ :=
  let F₁ : PrestableMap (Limits.pullback.snd (𝟙 S) gV) r := X₁.obj.of.obj
  let F₂ : PrestableMap (Limits.pullback.snd (𝟙 S) gV) r := X₂.obj.of.obj
  let φ' : F₁.curve ≅ F₂.curve := φ
  let pmIso : F₁ ≅ F₂ :=
    PrestableMap.isoMk φ' (by
      apply Limits.pullback.hom_ext
      · rw [Category.assoc, ← Category.comp_id (Limits.pullback.fst (𝟙 S) gV),
          Limits.pullback.condition, ← Category.assoc F₂.map, F₂.w,
          ← Category.assoc, φ'.hom.hom_comp_toBase, ← F₁.w,
          Category.assoc, ← Limits.pullback.condition, Category.comp_id]
      · rw [Category.assoc, F₂.w, φ'.hom.hom_comp_toBase, F₁.w])
  ObjectProperty.isoMk _ (Core.isoMk (ObjectProperty.isoMk _ pmIso))

private lemma smcf_isoStableObj_hom_curve_hom {S V : Scheme.{u}} {r : ℕ} {gV : V ⟶ S}
    {X₁ X₂ : (stableMapSlicePseudofunctor (𝟙 S) r).obj ⟨op (Over.mk gV)⟩}
    (φ : X₁.obj.of.obj.curve ≅ X₂.obj.of.obj.curve) :
    (smcf_isoStableObj φ).hom.hom.iso.hom.hom.curve.hom = φ.hom.hom := by
  let F₁ : PrestableMap (Limits.pullback.snd (𝟙 S) gV) r := X₁.obj.of.obj
  let F₂ : PrestableMap (Limits.pullback.snd (𝟙 S) gV) r := X₂.obj.of.obj
  let φ' : F₁.curve ≅ F₂.curve := φ
  have h : (smcf_isoStableObj φ).hom.hom.iso.hom.hom.curve = φ'.hom :=
    PrestableMap.isoMk_hom_curve φ' _
  exact congrArg PointedPrestableFamily.Hom.hom h

private lemma smcf_secC_nat_mid {M_left W W' : Scheme.{u}} {n m : ℕ}
    (P_U : PointedPrestableFamily M_left (n + m))
    (C_M : MarkedCurveFamily M_left n)
    (eMCF_UM : MarkedCurveFamily.ofPointed (P_U.reindex (Fin.castAddEmb m)) ≅ C_M)
    (h : W' ⟶ W) (u : W ⟶ M_left) (u' : W' ⟶ M_left) (hhu : h ≫ u = u') (i : Fin m) :
    let P_Un := P_U.reindex (Fin.castAddEmb m)
    yoneda.map ((P_U.pullback u').marking (Fin.natAdd n i)) ≫
      (MarkedCurveFamily.ofPointedPullbackIso u' P_Un).hom.1.left.hom ≫
      ((MarkedCurveFamily.pullbackFunctor u' n).map eMCF_UM.hom).1.left.hom ≫
      pullback.map C_M.space.hom.hom (AlgSpace.ofScheme.map u').hom
        C_M.space.hom.hom (AlgSpace.ofScheme.map u).hom (𝟙 _) (yoneda.map h) (𝟙 _)
        (by simp) (by
          change yoneda.map u' ≫ 𝟙 _ = yoneda.map h ≫ yoneda.map u
          rw [Category.comp_id, ← yoneda.map_comp, hhu]) =
    yoneda.map h ≫
      yoneda.map ((P_U.pullback u).marking (Fin.natAdd n i)) ≫
      (MarkedCurveFamily.ofPointedPullbackIso u P_Un).hom.1.left.hom ≫
      ((MarkedCurveFamily.pullbackFunctor u n).map eMCF_UM.hom).1.left.hom := by
  intro P_Un
  have hpf_fst : ∀ {W₀ : Scheme.{u}} (u₀ : W₀ ⟶ M_left),
      ((MarkedCurveFamily.pullbackFunctor u₀ n).map eMCF_UM.hom).1.left.hom ≫
        pullback.fst C_M.space.hom.hom (AlgSpace.ofScheme.map u₀).hom =
      pullback.fst (yoneda.map P_Un.toBase) (AlgSpace.ofScheme.map u₀).hom ≫
        eMCF_UM.hom.1.left.hom := fun u₀ => pullback.lift_fst _ _ _
  have hpf_snd : ∀ {W₀ : Scheme.{u}} (u₀ : W₀ ⟶ M_left),
      ((MarkedCurveFamily.pullbackFunctor u₀ n).map eMCF_UM.hom).1.left.hom ≫
        pullback.snd C_M.space.hom.hom (AlgSpace.ofScheme.map u₀).hom =
      pullback.snd (yoneda.map P_Un.toBase) (AlgSpace.ofScheme.map u₀).hom :=
    fun u₀ => (pullback.lift_snd _ _ _).trans (Category.comp_id _)
  apply pullback.hom_ext
  · have h1 : (MarkedCurveFamily.ofPointedPullbackIso u' P_Un).hom.1.left.hom ≫
        pullback.fst (yoneda.map P_Un.toBase) (AlgSpace.ofScheme.map u').hom =
        yoneda.map (pullback.fst P_U.toBase u') :=
      PreservesPullback.iso_hom_fst yoneda P_Un.toBase u'
    have h2 : (MarkedCurveFamily.ofPointedPullbackIso u P_Un).hom.1.left.hom ≫
        pullback.fst (yoneda.map P_Un.toBase) (AlgSpace.ofScheme.map u).hom =
        yoneda.map (pullback.fst P_U.toBase u) :=
      PreservesPullback.iso_hom_fst yoneda P_Un.toBase u
    have hL : (yoneda.map ((P_U.pullback u').marking (Fin.natAdd n i)) ≫
          (MarkedCurveFamily.ofPointedPullbackIso u' P_Un).hom.1.left.hom ≫
          ((MarkedCurveFamily.pullbackFunctor u' n).map eMCF_UM.hom).1.left.hom ≫
          pullback.map C_M.space.hom.hom (AlgSpace.ofScheme.map u').hom
            C_M.space.hom.hom (AlgSpace.ofScheme.map u).hom (𝟙 _) (yoneda.map h) (𝟙 _)
            (by simp) (by
              change yoneda.map u' ≫ 𝟙 _ = yoneda.map h ≫ yoneda.map u
              rw [Category.comp_id, ← yoneda.map_comp, hhu])) ≫
        pullback.fst C_M.space.hom.hom (AlgSpace.ofScheme.map u).hom =
        yoneda.map (u' ≫ P_U.marking (Fin.natAdd n i)) ≫ eMCF_UM.hom.1.left.hom := by
      erw [Category.assoc, Category.assoc, Category.assoc, Stacks.CategoryTheory.Limits.pullback.map_fst, Category.comp_id,
        hpf_fst u', ← Category.assoc ((MarkedCurveFamily.ofPointedPullbackIso u' P_Un).hom.1.left.hom),
        h1, ← Category.assoc (yoneda.map ((P_U.pullback u').marking (Fin.natAdd n i))),
        ← yoneda.map_comp, PointedPrestableFamily.pullback_marking_fst]
      rfl
    have hR : (yoneda.map h ≫
          yoneda.map ((P_U.pullback u).marking (Fin.natAdd n i)) ≫
          (MarkedCurveFamily.ofPointedPullbackIso u P_Un).hom.1.left.hom ≫
          ((MarkedCurveFamily.pullbackFunctor u n).map eMCF_UM.hom).1.left.hom) ≫
        pullback.fst C_M.space.hom.hom (AlgSpace.ofScheme.map u).hom =
        yoneda.map (u' ≫ P_U.marking (Fin.natAdd n i)) ≫ eMCF_UM.hom.1.left.hom := by
      erw [Category.assoc, Category.assoc, Category.assoc, hpf_fst u,
        ← Category.assoc ((MarkedCurveFamily.ofPointedPullbackIso u P_Un).hom.1.left.hom), h2,
        ← Category.assoc (yoneda.map ((P_U.pullback u).marking (Fin.natAdd n i))),
        ← yoneda.map_comp, PointedPrestableFamily.pullback_marking_fst,
        ← Category.assoc (yoneda.map h), ← yoneda.map_comp, ← Category.assoc, hhu]
      rfl
    exact hL.trans hR.symm
  · have h1 : (MarkedCurveFamily.ofPointedPullbackIso u' P_Un).hom.1.left.hom ≫
        pullback.snd (yoneda.map P_Un.toBase) (AlgSpace.ofScheme.map u').hom =
        yoneda.map (pullback.snd P_U.toBase u') :=
      PreservesPullback.iso_hom_snd yoneda P_Un.toBase u'
    have h2 : (MarkedCurveFamily.ofPointedPullbackIso u P_Un).hom.1.left.hom ≫
        pullback.snd (yoneda.map P_Un.toBase) (AlgSpace.ofScheme.map u).hom =
        yoneda.map (pullback.snd P_U.toBase u) :=
      PreservesPullback.iso_hom_snd yoneda P_Un.toBase u
    have hstep1 : ((MarkedCurveFamily.pullbackFunctor u' n).map eMCF_UM.hom).1.left.hom ≫
        pullback.map C_M.space.hom.hom (AlgSpace.ofScheme.map u').hom
          C_M.space.hom.hom (AlgSpace.ofScheme.map u).hom (𝟙 _) (yoneda.map h) (𝟙 _)
          (by simp) (by
            change yoneda.map u' ≫ 𝟙 _ = yoneda.map h ≫ yoneda.map u
            rw [Category.comp_id, ← yoneda.map_comp, hhu]) ≫
        pullback.snd C_M.space.hom.hom (AlgSpace.ofScheme.map u).hom =
        pullback.snd (yoneda.map P_Un.toBase) (AlgSpace.ofScheme.map u').hom ≫ yoneda.map h :=
      (congrArg (_ ≫ ·) (Stacks.CategoryTheory.Limits.pullback.map_snd _ _ _ _ _ _ _ _ _)).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ yoneda.map h) (hpf_snd u')))
    have hstep2 : (MarkedCurveFamily.ofPointedPullbackIso u' P_Un).hom.1.left.hom ≫
        pullback.snd (yoneda.map P_Un.toBase) (AlgSpace.ofScheme.map u').hom ≫ yoneda.map h =
        yoneda.map (pullback.snd P_U.toBase u') ≫ yoneda.map h :=
      (Category.assoc _ _ _).symm.trans (congrArg (· ≫ yoneda.map h) h1)
    have hstep3 : yoneda.map ((P_U.pullback u').marking (Fin.natAdd n i)) ≫
        yoneda.map (pullback.snd P_U.toBase u') ≫ yoneda.map h = yoneda.map h := by
      have hm : (P_U.pullback u').marking (Fin.natAdd n i) ≫ pullback.snd P_U.toBase u' = 𝟙 W' :=
        PointedPrestableFamily.pullback_marking_snd _ _ _
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ yoneda.map h)
          ((yoneda.map_comp _ _).symm.trans ((congrArg yoneda.map hm).trans (yoneda.map_id _)))).trans
          (Category.id_comp _))
    have hL : (yoneda.map ((P_U.pullback u').marking (Fin.natAdd n i)) ≫
          (MarkedCurveFamily.ofPointedPullbackIso u' P_Un).hom.1.left.hom ≫
          ((MarkedCurveFamily.pullbackFunctor u' n).map eMCF_UM.hom).1.left.hom ≫
          pullback.map C_M.space.hom.hom (AlgSpace.ofScheme.map u').hom
            C_M.space.hom.hom (AlgSpace.ofScheme.map u).hom (𝟙 _) (yoneda.map h) (𝟙 _)
            (by simp) (by
              change yoneda.map u' ≫ 𝟙 _ = yoneda.map h ≫ yoneda.map u
              rw [Category.comp_id, ← yoneda.map_comp, hhu])) ≫
        pullback.snd C_M.space.hom.hom (AlgSpace.ofScheme.map u).hom =
        yoneda.map h :=
      (((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (Category.assoc _ _ _))))).trans
        (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) hstep1))).trans
        ((congrArg (_ ≫ ·) hstep2).trans hstep3)
    have hrstep1 : (MarkedCurveFamily.ofPointedPullbackIso u P_Un).hom.1.left.hom ≫
        ((MarkedCurveFamily.pullbackFunctor u n).map eMCF_UM.hom).1.left.hom ≫
        pullback.snd C_M.space.hom.hom (AlgSpace.ofScheme.map u).hom =
        yoneda.map (pullback.snd P_U.toBase u) :=
      (congrArg (_ ≫ ·) (hpf_snd u)).trans h2
    have hrstep2 : yoneda.map h ≫
        yoneda.map ((P_U.pullback u).marking (Fin.natAdd n i)) ≫
        yoneda.map (pullback.snd P_U.toBase u) = yoneda.map h := by
      have hm : (P_U.pullback u).marking (Fin.natAdd n i) ≫ pullback.snd P_U.toBase u = 𝟙 W :=
        PointedPrestableFamily.pullback_marking_snd _ _ _
      exact (congrArg (yoneda.map h ≫ ·)
        ((yoneda.map_comp _ _).symm.trans ((congrArg yoneda.map hm).trans (yoneda.map_id _)))).trans
        (Category.comp_id _)
    have hR : (yoneda.map h ≫
          yoneda.map ((P_U.pullback u).marking (Fin.natAdd n i)) ≫
          (MarkedCurveFamily.ofPointedPullbackIso u P_Un).hom.1.left.hom ≫
          ((MarkedCurveFamily.pullbackFunctor u n).map eMCF_UM.hom).1.left.hom) ≫
        pullback.snd C_M.space.hom.hom (AlgSpace.ofScheme.map u).hom =
        yoneda.map h :=
      (((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (Category.assoc _ _ _))))).trans
        (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) hrstep1))).trans hrstep2
    exact hL.trans hR.symm

private lemma smcf_build_k {S : Scheme.{u}} {n m : ℕ}
    {M T : Over S} (U : universalStableMarkedCurve M (n + m))
    (C_M : MarkedCurveFamily M.left n)
    (eMCF_UM : MarkedCurveFamily.ofPointed (U.family.obj.of.obj.curve.reindex (Fin.castAddEmb m)) ≅ C_M)
    (C : MarkedCurveFamily T.left n)
    {Rspace : SchemePresheaf.{u}}
    (toSrc : Rspace ⟶ yoneda.obj M.left)
    (toBase : Rspace ⟶ yoneda.obj T.left)
    (toIso : ∀ {W : Scheme.{u}} (f : Rspace.obj (op W)),
      C_M.pullback (toSrc.app (op W) f) ≅ C.pullback (toBase.app (op W) f))
    (hToIso_nat : ∀ {W W' : Scheme.{u}} (h : W' ⟶ W) (f : Rspace.obj (op W)),
      let f' := Rspace.map h.op f
      let u := toSrc.app (op W) f
      let v := toBase.app (op W) f
      let u' := toSrc.app (op W') f'
      let v' := toBase.app (op W') f'
      have hhu : h ≫ u = u' := (ConcreteCategory.congr_hom (toSrc.naturality h.op) f).symm
      (toIso f').hom.1.left.hom ≫
          pullback.fst C.space.hom.hom (AlgSpace.ofScheme.map v').hom =
        pullback.map C_M.space.hom.hom (AlgSpace.ofScheme.map u').hom
          C_M.space.hom.hom (AlgSpace.ofScheme.map u).hom (𝟙 _) (yoneda.map h) (𝟙 _)
          (by simp) (by
            change yoneda.map u' ≫ 𝟙 _ = yoneda.map h ≫ yoneda.map u
            rw [Category.comp_id, ← yoneda.map_comp, hhu]) ≫
        (toIso f).hom.1.left.hom ≫
          pullback.fst C.space.hom.hom (AlgSpace.ofScheme.map v).hom)
    (H : SchemePresheaf.{u}) (j : H ⟶ C.space.left.obj)
    (hH_alg : IsAlgebraicSpace H) (hj_open : (@IsOpenImmersion).presheaf j)
    (𝒰 : Scheme.Cover.{u} Scheme.etalePrecoverage T.left)
    (P_of : ∀ i : 𝒰.I₀, PointedPrestableFamily (𝒰.X i) n)
    (a_of : ∀ i : 𝒰.I₀, yoneda.obj (P_of i).total ⟶ C.space.left.obj)
    (b_of : ∀ i : 𝒰.I₀, yoneda.obj (↑(P_of i).toBase.smoothLocus : Scheme.{u}) ⟶ H)
    (ha_pb : ∀ i : 𝒰.I₀,
      IsPullback (a_of i) (yoneda.map (P_of i).toBase) C.space.hom.hom (yoneda.map (𝒰.f i)))
    (hb_pb : ∀ i : 𝒰.I₀,
      IsPullback (b_of i) (yoneda.map (P_of i).toBase.smoothLocus.ι) j (a_of i)) :
    let P_U := U.family.obj.of.obj.curve
    let P_Un := P_U.reindex (Fin.castAddEmb m)
    let eOf {W : Scheme.{u}} (f : Rspace.obj (op W)) :
        MarkedCurveFamily.ofPointed (P_Un.pullback (toSrc.app (op W) f)) ≅
          C.pullback (toBase.app (op W) f) :=
      MarkedCurveFamily.ofPointedPullbackIso (toSrc.app (op W) f) P_Un ≪≫
        (MarkedCurveFamily.pullbackFunctor (toSrc.app (op W) f) n).mapIso eMCF_UM ≪≫
        toIso f
    let factors := fun _ : Fin m => Over.mk (j ≫ C.space.hom.hom)
    let power := ∏ᶜ factors
    ∃ k : Rspace ⟶ power.left,
      k ≫ power.hom = toBase ∧
      ∀ {W : Scheme.{u}} (f : Rspace.obj (op W)) (i : Fin m),
        (yonedaEquiv.symm f ≫ k) ≫ (Pi.π factors i).left ≫ j =
          yoneda.map ((P_U.pullback (toSrc.app (op W) f)).marking (Fin.natAdd n i)) ≫
            (eOf f).hom.1.left.hom ≫
            pullback.fst C.space.hom.hom (AlgSpace.ofScheme.map (toBase.app (op W) f)).hom := by
  intro P_U P_Un eOf factors power
  have : Mono j := smcf_mono_of_open hj_open
  let secC {W : Scheme.{u}} (f : Rspace.obj (op W)) (i : Fin m) :
      yoneda.obj W ⟶ C.space.left.obj :=
    yoneda.map ((P_U.pullback (toSrc.app (op W) f)).marking (Fin.natAdd n i)) ≫
      (eOf f).hom.1.left.hom ≫
      pullback.fst C.space.hom.hom (AlgSpace.ofScheme.map (toBase.app (op W) f)).hom
  have hsecC_base : ∀ {W : Scheme.{u}} (f : Rspace.obj (op W)) (i : Fin m),
      secC f i ≫ C.space.hom.hom = yoneda.map (toBase.app (op W) f) := by
    intro W f i
    have h1 : (eOf f).hom.1.left.hom ≫
        pullback.fst C.space.hom.hom (AlgSpace.ofScheme.map (toBase.app (op W) f)).hom ≫
        C.space.hom.hom =
        yoneda.map (P_U.pullback (toSrc.app (op W) f)).toBase ≫
        yoneda.map (toBase.app (op W) f) := by
      have hc : pullback.fst C.space.hom.hom (AlgSpace.ofScheme.map (toBase.app (op W) f)).hom ≫
          C.space.hom.hom =
          pullback.snd C.space.hom.hom (AlgSpace.ofScheme.map (toBase.app (op W) f)).hom ≫
          yoneda.map (toBase.app (op W) f) := pullback.condition
      exact (congrArg ((eOf f).hom.1.left.hom ≫ ·) hc).trans
        (((Category.assoc _ _ _).symm).trans
          (congrArg (· ≫ yoneda.map (toBase.app (op W) f))
            (congrArg InducedCategory.Hom.hom (Over.w (eOf f).hom.1))))
    have h2 : secC f i ≫ C.space.hom.hom =
        yoneda.map ((P_U.pullback (toSrc.app (op W) f)).marking (Fin.natAdd n i)) ≫
          yoneda.map (P_U.pullback (toSrc.app (op W) f)).toBase ≫
          yoneda.map (toBase.app (op W) f) :=
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))).trans
        (congrArg (_ ≫ ·) h1)
    rw [h2, ← Category.assoc, ← yoneda.map_comp, PointedPrestableFamily.marking_comp_toBase,
      yoneda.map_id, Category.id_comp]
  have hsecC_nat : ∀ {W W' : Scheme.{u}} (h : W' ⟶ W) (f : Rspace.obj (op W)) (i : Fin m),
      secC (Rspace.map h.op f) i = yoneda.map h ≫ secC f i := by
    intro W W' h f i
    let f' := Rspace.map h.op f
    let u := toSrc.app (op W) f
    let v := toBase.app (op W) f
    let u' := toSrc.app (op W') f'
    let v' := toBase.app (op W') f'
    have hhu : h ≫ u = u' := (ConcreteCategory.congr_hom (toSrc.naturality h.op) f).symm
    have heOf_eq : ∀ {W₀ : Scheme.{u}} (f₀ : Rspace.obj (op W₀)),
        (eOf f₀).hom.1.left.hom =
          (MarkedCurveFamily.ofPointedPullbackIso (toSrc.app (op W₀) f₀) P_Un).hom.1.left.hom ≫
          ((MarkedCurveFamily.pullbackFunctor (toSrc.app (op W₀) f₀) n).map eMCF_UM.hom).1.left.hom ≫
          (toIso f₀).hom.1.left.hom := fun f₀ => by
      dsimp only [eOf]
      erw [Iso.trans_hom, MarkedCurveFamily.comp_left_hom, Iso.trans_hom,
        MarkedCurveFamily.comp_left_hom]
      rfl
    have hmid := smcf_secC_nat_mid P_U C_M eMCF_UM h u u' hhu i
    have hmid' := congrArg
      (· ≫ (toIso f).hom.1.left.hom ≫ pullback.fst C.space.hom.hom (AlgSpace.ofScheme.map v).hom) hmid
    erw [Category.assoc, Category.assoc, Category.assoc,
      Category.assoc, Category.assoc, Category.assoc] at hmid'
    change yoneda.map ((P_U.pullback u').marking (Fin.natAdd n i)) ≫
        (eOf f').hom.1.left.hom ≫
        pullback.fst C.space.hom.hom (AlgSpace.ofScheme.map v').hom =
      yoneda.map h ≫ yoneda.map ((P_U.pullback u).marking (Fin.natAdd n i)) ≫
        (eOf f).hom.1.left.hom ≫
        pullback.fst C.space.hom.hom (AlgSpace.ofScheme.map v).hom
    rw [heOf_eq f', heOf_eq f]
    erw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, hToIso_nat h f]
    exact hmid'
  have hsecC_lift : ∀ {W : Scheme.{u}} (f : Rspace.obj (op W)) (i : Fin m),
      ∃ sH : yoneda.obj W ⟶ H, sH ≫ j = secC f i := by
    intro W f i
    let u := toSrc.app (op W) f
    let v := toBase.app (op W) f
    have hstab : Scheme.etalePrecoverage.IsStableUnderBaseChange :=
      @Scheme.instIsStableUnderBaseChangePrecoverageOfIsJointlySurjectivePreservingOfIsStableUnderBaseChange
        @Etale.{u} (Scheme.isJointlySurjectivePreserving _) inferInstance
    refine smcf_descend_cover hH_alg C.space.left.property j (𝒰.pullback₁ v) (secC f i) fun idx0 => ?_
    let idx : 𝒰.I₀ := idx0
    let Vidx : Scheme.{u} := Limits.pullback v (𝒰.f idx)
    let p₁ : Vidx ⟶ W := Limits.pullback.fst v (𝒰.f idx)
    let p₂ : Vidx ⟶ 𝒰.X idx := Limits.pullback.snd v (𝒰.f idx)
    let Q₁ : PointedPrestableFamily Vidx (n + m) := (P_U.pullback u).pullback p₁
    let Q₂ : PointedPrestableFamily Vidx n := (P_of idx).pullback p₂
    have hpb₁ : IsPullback
        (yoneda.map (Limits.pullback.fst (P_U.pullback u).toBase p₁) ≫
          (eOf f).hom.1.left.hom ≫ pullback.fst C.space.hom.hom (AlgSpace.ofScheme.map v).hom)
        (yoneda.map Q₁.toBase) C.space.hom.hom (yoneda.map (p₁ ≫ v)) := by
      have hS1 : IsPullback (yoneda.map (Limits.pullback.fst (P_U.pullback u).toBase p₁))
          (yoneda.map Q₁.toBase) (yoneda.map (P_U.pullback u).toBase) (yoneda.map p₁) :=
        (IsPullback.of_hasPullback (P_U.pullback u).toBase p₁).map yoneda
      let eOfHom : yoneda.obj (P_U.pullback u).total ⟶
          pullback C.space.hom.hom (AlgSpace.ofScheme.map v).hom := (eOf f).hom.1.left.hom
      have : IsIso eOfHom :=
        ⟨(eOf f).inv.1.left.hom,
          by
            have h := congrArg (fun φ => φ.1.left.hom) (eOf f).hom_inv_id
            rw [MarkedCurveFamily.comp_left_hom, MarkedCurveFamily.id_left_hom] at h
            exact h,
          by
            have h := congrArg (fun φ => φ.1.left.hom) (eOf f).inv_hom_id
            rw [MarkedCurveFamily.comp_left_hom, MarkedCurveFamily.id_left_hom] at h
            exact h⟩
      have hS2 : IsPullback eOfHom (yoneda.map (P_U.pullback u).toBase)
          (pullback.snd C.space.hom.hom (AlgSpace.ofScheme.map v).hom)
          (𝟙 (AlgSpace.ofScheme.obj W).obj) :=
        smcf_isPullback_of_iso_id eOfHom (yoneda.map (P_U.pullback u).toBase)
          (pullback.snd C.space.hom.hom (AlgSpace.ofScheme.map v).hom)
          (by have h := congrArg InducedCategory.Hom.hom (Over.w (eOf f).hom.1); exact h)
      have hS3 : IsPullback (pullback.fst C.space.hom.hom (AlgSpace.ofScheme.map v).hom)
          (pullback.snd C.space.hom.hom (AlgSpace.ofScheme.map v).hom)
          C.space.hom.hom (AlgSpace.ofScheme.map v).hom :=
        IsPullback.of_hasPullback _ _
      have hS23 := hS2.paste_horiz hS3
      erw [Category.id_comp] at hS23
      rw [Functor.map_comp]
      exact hS1.paste_horiz hS23
    have hpb₂ : IsPullback
        (yoneda.map (Limits.pullback.fst (P_of idx).toBase p₂) ≫ a_of idx)
        (yoneda.map Q₂.toBase) C.space.hom.hom (yoneda.map (p₁ ≫ v)) := by
      rw [Limits.pullback.condition, Functor.map_comp]
      exact ((IsPullback.of_hasPullback (P_of idx).toBase p₂).map yoneda).paste_horiz (ha_pb idx)
    let ψ : Q₁.total ≅ Q₂.total := yoneda.preimageIso (hpb₁.isoIsPullback _ _ hpb₂)
    have hψ_base : ψ.hom ≫ Q₂.toBase = Q₁.toBase := by
      apply Functor.map_injective yoneda
      rw [Functor.map_comp]
      change yoneda.map (yoneda.preimage _) ≫ yoneda.map Q₂.toBase = _
      rw [yoneda.map_preimage]
      exact hpb₁.isoIsPullback_hom_snd _ _ hpb₂
    have hψ_fst : yoneda.map ψ.hom ≫
        yoneda.map (Limits.pullback.fst (P_of idx).toBase p₂) ≫ a_of idx =
        yoneda.map (Limits.pullback.fst (P_U.pullback u).toBase p₁) ≫
          (eOf f).hom.1.left.hom ≫ pullback.fst C.space.hom.hom (AlgSpace.ofScheme.map v).hom := by
      change yoneda.map (yoneda.preimage _) ≫ _ = _
      rw [yoneda.map_preimage]
      exact hpb₁.isoIsPullback_hom_fst _ _ hpb₂
    have hsm₁ : Q₁.toBase.smoothLocus = ψ.hom ⁻¹ᵁ Q₂.toBase.smoothLocus :=
      Stacks.AlgebraicGeometry.Scheme.Hom.smoothLocus_eq_preimage_of_isPullback
        (IsPullback.of_horiz_isIso (CommSq.mk (by rw [Category.comp_id, hψ_base]))) (Or.inl inferInstance)
    have hsm₂ : Q₂.toBase.smoothLocus =
        (Limits.pullback.fst (P_of idx).toBase p₂) ⁻¹ᵁ (P_of idx).toBase.smoothLocus :=
      Stacks.AlgebraicGeometry.Scheme.Hom.smoothLocus_eq_preimage_of_isPullback
        (IsPullback.of_hasPullback (P_of idx).toBase p₂) (Or.inl inferInstance)
    let ptIdx : Vidx ⟶ (P_of idx).total :=
      Q₁.marking (Fin.natAdd n i) ≫ ψ.hom ≫ Limits.pullback.fst (P_of idx).toBase p₂
    have hptRange : Set.range ptIdx.base ⊆ Set.range (P_of idx).toBase.smoothLocus.ι.base := by
      rw [(P_of idx).toBase.smoothLocus.range_ι]
      rintro _ ⟨z, rfl⟩
      have hz1 : Q₁.marking (Fin.natAdd n i) z ∈ (Q₁.toBase.smoothLocus : Set Q₁.total) :=
        Q₁.range_marking_subset_smoothLocus (Fin.natAdd n i) ⟨z, rfl⟩
      rw [hsm₁, hsm₂] at hz1
      change Limits.pullback.fst (P_of idx).toBase p₂ (ψ.hom (Q₁.marking (Fin.natAdd n i) z)) ∈
        ((P_of idx).toBase.smoothLocus : Set (P_of idx).total) at hz1
      dsimp only [ptIdx]
      rw [Scheme.Hom.comp_apply]
      erw [Scheme.Hom.comp_apply]
      exact hz1
    let liftSm : Vidx ⟶ ↑(P_of idx).toBase.smoothLocus :=
      IsOpenImmersion.lift (P_of idx).toBase.smoothLocus.ι ptIdx hptRange
    refine ⟨yoneda.map liftSm ≫ b_of idx, ?_⟩
    change (yoneda.map liftSm ≫ b_of idx) ≫ j = yoneda.map p₁ ≫ secC f i
    rw [Category.assoc, (hb_pb idx).w, ← Category.assoc, ← yoneda.map_comp,
      IsOpenImmersion.lift_fac]
    dsimp only [ptIdx]
    erw [yoneda.map_comp, yoneda.map_comp, Category.assoc, Category.assoc, hψ_fst,
      ← Category.assoc (yoneda.map (Q₁.marking (Fin.natAdd n i))), ← yoneda.map_comp,
      PointedPrestableFamily.pullback_marking_fst, yoneda.map_comp, Category.assoc]
  let secH {W : Scheme.{u}} (f : Rspace.obj (op W)) (i : Fin m) : yoneda.obj W ⟶ H :=
    (hsecC_lift f i).choose
  have hsecH_j : ∀ {W : Scheme.{u}} (f : Rspace.obj (op W)) (i : Fin m),
      secH f i ≫ j = secC f i := fun f i => (hsecC_lift f i).choose_spec
  let kOver {W : Scheme.{u}} (f : Rspace.obj (op W)) :
      Over.mk (AlgSpace.ofScheme.map (toBase.app (op W) f)).hom ⟶ power :=
    Pi.lift (f := factors)
      (P := Over.mk (AlgSpace.ofScheme.map (toBase.app (op W) f)).hom) fun i =>
      Over.homMk (U := Over.mk (AlgSpace.ofScheme.map (toBase.app (op W) f)).hom)
        (V := factors i) (secH f i)
        (by
          change secH f i ≫ j ≫ C.space.hom.hom = yoneda.map (toBase.app (op W) f)
          rw [← Category.assoc, hsecH_j, hsecC_base])
  have hkOver_π : ∀ {W₀ : Scheme.{u}} (f₀ : Rspace.obj (op W₀)) (i : Fin m),
      (kOver f₀).left ≫ (Pi.π factors i).left = secH f₀ i := fun {W₀} f₀ i =>
    congrArg CommaMorphism.left (Pi.lift_comp_π (f := factors)
      (fun r => Over.homMk (U := Over.mk (AlgSpace.ofScheme.map (toBase.app (op W₀) f₀)).hom)
        (V := factors r) (secH f₀ r) (by
          change secH f₀ r ≫ j ≫ C.space.hom.hom = yoneda.map (toBase.app (op W₀) f₀)
          rw [← Category.assoc, hsecH_j, hsecC_base])) i)
  let k : Rspace ⟶ power.left :=
    { app := fun W => TypeCat.ofHom fun f => yonedaEquiv (kOver f).left
      naturality := fun {W W'} φ => by
        ext f
        let h : W'.unop ⟶ W.unop := φ.unop
        let f' := Rspace.map φ f
        have hhv : h ≫ toBase.app W f = toBase.app W' f' :=
          (ConcreteCategory.congr_hom (toBase.naturality φ) f).symm
        change yonedaEquiv (kOver f').left = power.left.map h.op (yonedaEquiv (kOver f).left)
        erw [yonedaEquiv_naturality]
        congr 1
        have hhom : Over.homMk (U := Over.mk (AlgSpace.ofScheme.map (toBase.app W' f')).hom)
            (V := power) (yoneda.map h ≫ (kOver f).left)
            (by
              change (yoneda.map h ≫ (kOver f).left) ≫ power.hom =
                yoneda.map (toBase.app W' f')
              erw [Category.assoc, Over.w (kOver f), ← yoneda.map_comp, hhv]) = kOver f' := by
          apply Pi.hom_ext
          intro i
          ext1
          change (yoneda.map h ≫ (kOver f).left) ≫ (Pi.π factors i).left =
            (kOver f').left ≫ (Pi.π factors i).left
          erw [Category.assoc, hkOver_π f i, hkOver_π f' i, ← cancel_mono j, Category.assoc,
            hsecH_j, hsecH_j]
          exact (hsecC_nat h f i).symm
        exact (congrArg CommaMorphism.left hhom).symm }
  have hk_base : k ≫ power.hom = toBase := by
    ext W f
    have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app (Over.w (kOver f)) W) (𝟙 W.unop)
    change power.hom.app W (yonedaEquiv (kOver f).left) = 𝟙 W.unop ≫ toBase.app W f at h1
    exact h1.trans (Category.id_comp _)
  have hk_π : ∀ {W : Scheme.{u}} (f : Rspace.obj (op W)) (i : Fin m),
      (yonedaEquiv.symm f ≫ k) ≫ (Pi.π factors i).left ≫ j = secC f i := by
    intro W f i
    have h1 : yonedaEquiv.symm f ≫ k = (kOver f).left := by
      apply yonedaEquiv.injective
      simp [k, yonedaEquiv]
    erw [h1, ← Category.assoc, hkOver_π f i]
    exact hsecH_j f i
  exact ⟨k, hk_base, hk_π⟩

private lemma smcf_mono_k_rigid {S W : Scheme.{u}} {n m : ℕ} {M : Over S}
    (U : universalStableMarkedCurve M (n + m)) {gW : W ⟶ S}
    {u₁ u₂ : W ⟶ M.left} (hu₁S : u₁ ≫ M.hom = gW) (hu₂S : u₂ ≫ M.hom = gW)
    (φPPF : U.family.obj.of.obj.curve.pullback u₁ ≅ U.family.obj.of.obj.curve.pullback u₂) :
    ∃ hu12 : u₁ = u₂, φPPF.hom.hom = eqToHom (by rw [hu12]) := by
  let P_U := U.family.obj.of.obj.curve
  let a₁ : Over.mk gW ⟶ M := Over.homMk u₁ hu₁S
  let a₂ : Over.mk gW ⟶ M := Over.homMk u₂ hu₂S
  let U₁ := ((stableMapSlicePseudofunctor (𝟙 S) (n + m)).map a₁.op.toLoc).toFunctor.obj U.family
  have ha12 : a₁ = a₂ := by
    have huniq := U.existsUnique_classifyingMap (Over.mk gW) U₁
    have h1 : a₁ = huniq.choose := huniq.choose_spec.2 a₁ ⟨Iso.refl _⟩
    have h2 : a₂ = huniq.choose := huniq.choose_spec.2 a₂ ⟨smcf_isoStableObj φPPF⟩
    exact h1.trans h2.symm
  have hu12 : u₁ = u₂ := congrArg CommaMorphism.left ha12
  refine ⟨hu12, ?_⟩
  have hψ_id : ∀ (u' : W ⟶ M.left) (hu : u₁ = u')
      (φ : P_U.pullback u₁ ≅ P_U.pullback u'),
      φ.hom.hom = eqToHom (by rw [hu]) := by
    rintro _ rfl φ
    have hsub := U.subsingleton_pullbackIso (Over.mk gW) U₁ a₁
    have heq : (smcf_isoStableObj φ : U₁ ≅ U₁) = Iso.refl U₁ := hsub.elim _ _
    have h := congrArg (fun e => e.hom.hom.iso.hom.hom.curve.hom) heq
    exact (smcf_isoStableObj_hom_curve_hom (X₁ := U₁) (X₂ := U₁) φ).symm.trans h
  exact hψ_id u₂ hu12 φPPF

private lemma smcf_mono_k_mkIso {W M_left T_left : Scheme.{u}} {n m : ℕ}
    (P_U : PointedPrestableFamily M_left (n + m)) (C : MarkedCurveFamily T_left n)
    {u₁ u₂ : W ⟶ M_left} {v₁ v₂ : W ⟶ T_left} (hv : v₁ = v₂)
    (e₁ : MarkedCurveFamily.ofPointed ((P_U.reindex (Fin.castAddEmb m)).pullback u₁) ≅ C.pullback v₁)
    (e₂ : MarkedCurveFamily.ofPointed ((P_U.reindex (Fin.castAddEmb m)).pullback u₂) ≅ C.pullback v₂)
    (hsec : ∀ i : Fin m,
      yoneda.map ((P_U.pullback u₁).marking (Fin.natAdd n i)) ≫ e₁.hom.1.left.hom ≫
        pullback.fst C.space.hom.hom (AlgSpace.ofScheme.map v₁).hom =
      yoneda.map ((P_U.pullback u₂).marking (Fin.natAdd n i)) ≫ e₂.hom.1.left.hom ≫
        pullback.fst C.space.hom.hom (AlgSpace.ofScheme.map v₂).hom) :
    ∃ φ : P_U.pullback u₁ ≅ P_U.pullback u₂,
      yoneda.map φ.hom.hom = (e₁ ≪≫ eqToIso (by rw [hv]) ≪≫ e₂.symm).hom.1.left.hom := by
  subst hv
  let eFam12 := e₁ ≪≫ e₂.symm
  let ψSch : (P_U.pullback u₁).total ≅ (P_U.pullback u₂).total :=
    yoneda.preimageIso
      { hom := eFam12.hom.1.left.hom
        inv := eFam12.inv.1.left.hom
        hom_inv_id := by
          have h := congrArg (fun φ => φ.1.left.hom) eFam12.hom_inv_id
          rw [MarkedCurveFamily.comp_left_hom, MarkedCurveFamily.id_left_hom] at h
          exact h
        inv_hom_id := by
          have h := congrArg (fun φ => φ.1.left.hom) eFam12.inv_hom_id
          rw [MarkedCurveFamily.comp_left_hom, MarkedCurveFamily.id_left_hom] at h
          exact h }
  have hψ_hom : yoneda.map ψSch.hom = eFam12.hom.1.left.hom := yoneda.map_preimage _
  have hψ_base : ψSch.hom ≫ (P_U.pullback u₂).toBase = (P_U.pullback u₁).toBase := by
    apply Functor.map_injective yoneda
    rw [Functor.map_comp, hψ_hom]
    have h := congrArg InducedCategory.Hom.hom (Over.w eFam12.hom.1)
    exact h
  have hψ_mark : ∀ r : Fin (n + m),
      (P_U.pullback u₁).marking r ≫ ψSch.hom = (P_U.pullback u₂).marking r := by
    refine Fin.addCases (fun i => ?_) (fun i => ?_)
    · apply Functor.map_injective yoneda
      rw [Functor.map_comp, hψ_hom]
      have h := congrArg InducedCategory.Hom.hom (eFam12.hom.2 i)
      exact h
    · apply Functor.map_injective yoneda
      rw [Functor.map_comp, hψ_hom]
      have he12 : eFam12.hom.1.left.hom ≫ e₂.hom.1.left.hom = e₁.hom.1.left.hom := by
        dsimp only [eFam12]
        simp only [Iso.trans_hom, Iso.symm_hom, MarkedCurveFamily.comp_left_hom, Category.assoc]
        have hinv := congrArg (fun φ => φ.1.left.hom) e₂.inv_hom_id
        rw [MarkedCurveFamily.comp_left_hom, MarkedCurveFamily.id_left_hom] at hinv
        rw [hinv, Category.comp_id]
      have hcomp : yoneda.map ((P_U.pullback u₁).marking (Fin.natAdd n i)) ≫
          eFam12.hom.1.left.hom ≫ e₂.hom.1.left.hom =
          yoneda.map ((P_U.pullback u₂).marking (Fin.natAdd n i)) ≫ e₂.hom.1.left.hom := by
        erw [he12]
        apply pullback.hom_ext
        · erw [Category.assoc, Category.assoc]
          exact hsec i
        · have hw1 : e₁.hom.1.left.hom ≫
              pullback.snd C.space.hom.hom (AlgSpace.ofScheme.map v₁).hom =
              yoneda.map (P_U.pullback u₁).toBase :=
            congrArg InducedCategory.Hom.hom (Over.w e₁.hom.1)
          have hw2 : e₂.hom.1.left.hom ≫
              pullback.snd C.space.hom.hom (AlgSpace.ofScheme.map v₁).hom =
              yoneda.map (P_U.pullback u₂).toBase :=
            congrArg InducedCategory.Hom.hom (Over.w e₂.hom.1)
          have hL : (yoneda.map ((P_U.pullback u₁).marking (Fin.natAdd n i)) ≫ e₁.hom.1.left.hom) ≫
              pullback.snd C.space.hom.hom (AlgSpace.ofScheme.map v₁).hom = 𝟙 (yoneda.obj W) := by
            erw [Category.assoc, hw1, ← yoneda.map_comp,
              PointedPrestableFamily.marking_comp_toBase, yoneda.map_id]
          have hR : (yoneda.map ((P_U.pullback u₂).marking (Fin.natAdd n i)) ≫ e₂.hom.1.left.hom) ≫
              pullback.snd C.space.hom.hom (AlgSpace.ofScheme.map v₁).hom = 𝟙 (yoneda.obj W) := by
            erw [Category.assoc, hw2, ← yoneda.map_comp,
              PointedPrestableFamily.marking_comp_toBase, yoneda.map_id]
          exact hL.trans hR.symm
      have hinv := congrArg (fun φ => φ.1.left.hom) e₂.hom_inv_id
      rw [MarkedCurveFamily.comp_left_hom, MarkedCurveFamily.id_left_hom] at hinv
      have h1 : yoneda.map ((P_U.pullback u₁).marking (Fin.natAdd n i)) ≫ eFam12.hom.1.left.hom =
          (yoneda.map ((P_U.pullback u₁).marking (Fin.natAdd n i)) ≫ eFam12.hom.1.left.hom ≫
            e₂.hom.1.left.hom) ≫ e₂.inv.1.left.hom := by
        erw [Category.assoc, Category.assoc, hinv, Category.comp_id]
      have h2 : (yoneda.map ((P_U.pullback u₂).marking (Fin.natAdd n i)) ≫ e₂.hom.1.left.hom) ≫
          e₂.inv.1.left.hom = yoneda.map ((P_U.pullback u₂).marking (Fin.natAdd n i)) := by
        erw [Category.assoc, hinv, Category.comp_id]
      exact h1.trans ((congrArg (· ≫ e₂.inv.1.left.hom) hcomp).trans h2)
  refine ⟨{ hom := ⟨ψSch.hom, hψ_base, hψ_mark⟩
            inv := ⟨ψSch.inv, by rw [← hψ_base, ← Category.assoc, ψSch.inv_hom_id, Category.id_comp],
              fun r => by rw [← hψ_mark r, Category.assoc, ψSch.hom_inv_id, Category.comp_id]⟩
            hom_inv_id := PointedPrestableFamily.hom_ext ψSch.hom_inv_id
            inv_hom_id := PointedPrestableFamily.hom_ext ψSch.inv_hom_id }, ?_⟩
  simp only [eqToIso_refl, Iso.refl_trans]
  exact hψ_hom

private lemma smcf_mono_k_cancel {W M_left T_left : Scheme.{u}} {n : ℕ}
    (P_Un : PointedPrestableFamily M_left n) (C_M : MarkedCurveFamily M_left n)
    (eMCF_UM : MarkedCurveFamily.ofPointed P_Un ≅ C_M) (C : MarkedCurveFamily T_left n)
    {u₁ u₂ : W ⟶ M_left} (hu : u₁ = u₂) {v₁ v₂ : W ⟶ T_left} (hv : v₁ = v₂)
    (e₁ : C_M.pullback u₁ ≅ C.pullback v₁) (e₂ : C_M.pullback u₂ ≅ C.pullback v₂)
    (h : ((MarkedCurveFamily.ofPointedPullbackIso u₁ P_Un ≪≫
        (MarkedCurveFamily.pullbackFunctor u₁ n).mapIso eMCF_UM ≪≫ e₁) ≪≫
      eqToIso (by rw [hv]) ≪≫
      (MarkedCurveFamily.ofPointedPullbackIso u₂ P_Un ≪≫
        (MarkedCurveFamily.pullbackFunctor u₂ n).mapIso eMCF_UM ≪≫ e₂).symm).hom.1.left.hom =
      eqToHom (by rw [hu])) :
    e₁.hom.1.left.hom = eqToHom (by rw [hu]) ≫ e₂.hom.1.left.hom ≫ eqToHom (by rw [hv]) := by
  subst hu; subst hv
  have hIso : (MarkedCurveFamily.ofPointedPullbackIso u₁ P_Un ≪≫
        (MarkedCurveFamily.pullbackFunctor u₁ n).mapIso eMCF_UM ≪≫ e₁) ≪≫
      (MarkedCurveFamily.ofPointedPullbackIso u₁ P_Un ≪≫
        (MarkedCurveFamily.pullbackFunctor u₁ n).mapIso eMCF_UM ≪≫ e₂).symm = Iso.refl _ := by
    apply Iso.ext; apply MarkedCurveFamily.hom_ext
    simpa [MarkedCurveFamily.comp_left_hom, MarkedCurveFamily.id_left_hom] using h
  have hIso2 : MarkedCurveFamily.ofPointedPullbackIso u₁ P_Un ≪≫
        (MarkedCurveFamily.pullbackFunctor u₁ n).mapIso eMCF_UM ≪≫ e₁ =
      MarkedCurveFamily.ofPointedPullbackIso u₁ P_Un ≪≫
        (MarkedCurveFamily.pullbackFunctor u₁ n).mapIso eMCF_UM ≪≫ e₂ := by
    calc _ = ((MarkedCurveFamily.ofPointedPullbackIso u₁ P_Un ≪≫
            (MarkedCurveFamily.pullbackFunctor u₁ n).mapIso eMCF_UM ≪≫ e₁) ≪≫
          (MarkedCurveFamily.ofPointedPullbackIso u₁ P_Un ≪≫
            (MarkedCurveFamily.pullbackFunctor u₁ n).mapIso eMCF_UM ≪≫ e₂).symm) ≪≫
          (MarkedCurveFamily.ofPointedPullbackIso u₁ P_Un ≪≫
            (MarkedCurveFamily.pullbackFunctor u₁ n).mapIso eMCF_UM ≪≫ e₂) := by
          simp [Iso.trans_assoc]
      _ = _ := by rw [hIso, Iso.refl_trans]
  have hIso3 : e₁ = e₂ := by
    apply Iso.ext
    have h' := congrArg Iso.hom hIso2
    simp only [Iso.trans_hom] at h'
    exact (cancel_epi ((MarkedCurveFamily.pullbackFunctor u₁ n).mapIso eMCF_UM).hom).mp
      ((cancel_epi (MarkedCurveFamily.ofPointedPullbackIso u₁ P_Un).hom).mp h')
  simp [hIso3]

private lemma smcf_mono_k {S : Scheme.{u}} {n m : ℕ}
    {M T : Over S} (U : universalStableMarkedCurve M (n + m))
    (C_M : MarkedCurveFamily M.left n)
    (eMCF_UM : MarkedCurveFamily.ofPointed (U.family.obj.of.obj.curve.reindex (Fin.castAddEmb m)) ≅ C_M)
    (C : MarkedCurveFamily T.left n)
    {Rspace : SchemePresheaf.{u}}
    (toSrc : Rspace ⟶ yoneda.obj M.left)
    (toBase : Rspace ⟶ yoneda.obj T.left)
    (hBaseEq : toSrc ≫ yoneda.map M.hom = toBase ≫ yoneda.map T.hom)
    (toIso : ∀ {W : Scheme.{u}} (f : Rspace.obj (op W)),
      C_M.pullback (toSrc.app (op W) f) ≅ C.pullback (toBase.app (op W) f))
    (hToIso_bijective : ∀ {W : Scheme.{u}} (u : W ⟶ M.left) (v : W ⟶ T.left),
      u ≫ M.hom = v ≫ T.hom →
      ∀ (e : C_M.pullback u ≅ C.pullback v),
        ∃! f : Rspace.obj (op W),
          ∃ (hu : toSrc.app (op W) f = u) (hv : toBase.app (op W) f = v),
            (toIso f).hom.1.left.hom =
              eqToHom (by rw [hu]) ≫ e.hom.1.left.hom ≫ eqToHom (by rw [hv]))
    (H : SchemePresheaf.{u}) (j : H ⟶ C.space.left.obj)
    (k : Rspace ⟶ (∏ᶜ (fun _ : Fin m => Over.mk (j ≫ C.space.hom.hom))).left)
    (hk_base : k ≫ (∏ᶜ (fun _ : Fin m => Over.mk (j ≫ C.space.hom.hom))).hom = toBase)
    (hk_π : ∀ {W : Scheme.{u}} (f : Rspace.obj (op W)) (i : Fin m),
      (yonedaEquiv.symm f ≫ k) ≫ (Pi.π (fun _ : Fin m => Over.mk (j ≫ C.space.hom.hom)) i).left ≫ j =
        yoneda.map ((U.family.obj.of.obj.curve.pullback (toSrc.app (op W) f)).marking (Fin.natAdd n i)) ≫
          ((MarkedCurveFamily.ofPointedPullbackIso (toSrc.app (op W) f)
              (U.family.obj.of.obj.curve.reindex (Fin.castAddEmb m)) ≪≫
            (MarkedCurveFamily.pullbackFunctor (toSrc.app (op W) f) n).mapIso eMCF_UM ≪≫
            toIso f).hom.1.left.hom) ≫
          pullback.fst C.space.hom.hom (AlgSpace.ofScheme.map (toBase.app (op W) f)).hom) :
    Mono k := by
  let P_U := U.family.obj.of.obj.curve
  let P_Un := P_U.reindex (Fin.castAddEmb m)
  let eOf {W : Scheme.{u}} (f : Rspace.obj (op W)) :
      MarkedCurveFamily.ofPointed (P_Un.pullback (toSrc.app (op W) f)) ≅
        C.pullback (toBase.app (op W) f) :=
    MarkedCurveFamily.ofPointedPullbackIso (toSrc.app (op W) f) P_Un ≪≫
      (MarkedCurveFamily.pullbackFunctor (toSrc.app (op W) f) n).mapIso eMCF_UM ≪≫
      toIso f
  let secC {W : Scheme.{u}} (f : Rspace.obj (op W)) (i : Fin m) :
      yoneda.obj W ⟶ C.space.left.obj :=
    yoneda.map ((P_U.pullback (toSrc.app (op W) f)).marking (Fin.natAdd n i)) ≫
      (eOf f).hom.1.left.hom ≫
      pullback.fst C.space.hom.hom (AlgSpace.ofScheme.map (toBase.app (op W) f)).hom
  let power := ∏ᶜ (fun _ : Fin m => Over.mk (j ≫ C.space.hom.hom))
  refine ⟨fun {Z} g₁ g₂ hg => ?_⟩
  ext W s
  let f₁ : Rspace.obj W := g₁.app W s
  let f₂ : Rspace.obj W := g₂.app W s
  have hk12 : k.app W f₁ = k.app W f₂ :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hg W) s
  have hv12 : toBase.app W f₁ = toBase.app W f₂ := by
    have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app hk_base W) f₁
    have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app hk_base W) f₂
    exact h1.symm.trans ((congrArg (power.hom.app W) hk12).trans h2)
  let u₁ : W.unop ⟶ M.left := toSrc.app W f₁
  let u₂ : W.unop ⟶ M.left := toSrc.app W f₂
  let v : W.unop ⟶ T.left := toBase.app W f₁
  have hu₁S : u₁ ≫ M.hom = v ≫ T.hom := by
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app hBaseEq W) f₁
    simpa [u₁, v] using h
  have hu₂S : u₂ ≫ M.hom = v ≫ T.hom := by
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app hBaseEq W) f₂
    simpa [u₂, v, hv12] using h
  have hsec12 : ∀ i : Fin m, secC f₁ i = secC f₂ i := by
    intro i
    dsimp only [secC, eOf, P_U, P_Un]
    rw [← hk_π f₁ i, ← hk_π f₂ i]
    have h1 : yonedaEquiv.symm f₁ ≫ k = yonedaEquiv.symm f₂ ≫ k := by
      apply yonedaEquiv.injective
      simpa [yonedaEquiv] using hk12
    rw [h1]
  obtain ⟨φPPF, hφPPF_hom⟩ := smcf_mono_k_mkIso P_U C hv12 (eOf f₁) (eOf f₂) hsec12
  obtain ⟨hu12, hφ_eq⟩ := smcf_mono_k_rigid U hu₁S hu₂S φPPF
  have heFam_id : (eOf f₁ ≪≫ eqToIso (by rw [hv12]) ≪≫ (eOf f₂).symm).hom.1.left.hom =
      eqToHom (by
        change (MarkedCurveFamily.ofPointed (P_Un.pullback u₁)).space.left.obj =
          (MarkedCurveFamily.ofPointed (P_Un.pullback u₂)).space.left.obj
        rw [hu12]) := by
    rw [← hφPPF_hom, hφ_eq]
    have hgen : ∀ (u' : W.unop ⟶ M.left) (hu : u₁ = u'),
        yoneda.map (eqToHom (by rw [hu]) : (P_U.pullback u₁).total ⟶ (P_U.pullback u').total) =
        eqToHom (by rw [hu]) := by
      rintro _ rfl; exact yoneda.map_id _
    exact hgen u₂ hu12
  have htoIso_eq : (toIso f₁).hom.1.left.hom =
      eqToHom (by
        change (C_M.pullback u₁).space.left.obj = (C_M.pullback u₂).space.left.obj
        rw [hu12]) ≫
      (toIso f₂).hom.1.left.hom ≫
      eqToHom (by
        change (C.pullback (toBase.app W f₂)).space.left.obj =
          (C.pullback (toBase.app W f₁)).space.left.obj
        rw [hv12]) :=
    smcf_mono_k_cancel P_Un C_M eMCF_UM C hu12 hv12 (toIso f₁) (toIso f₂) heFam_id
  have hbij := hToIso_bijective u₂ (toBase.app W f₂) (by rw [← hv12]; exact hu₂S) (toIso f₂)
  have h1 := hbij.choose_spec.2 f₁ ⟨hu12, hv12, htoIso_eq⟩
  have h2 := hbij.choose_spec.2 f₂ ⟨rfl, rfl, by simp⟩
  exact h1.trans h2.symm

private lemma smcf_image_mp {S : Scheme.{u}} {n m : ℕ}
    {M T : Over S} (U : universalStableMarkedCurve M (n + m))
    (C_M : MarkedCurveFamily M.left n)
    (eMCF_UM : MarkedCurveFamily.ofPointed (U.family.obj.of.obj.curve.reindex (Fin.castAddEmb m)) ≅ C_M)
    (C : MarkedCurveFamily T.left n)
    {Rspace : SchemePresheaf.{u}}
    (toSrc : Rspace ⟶ yoneda.obj M.left)
    (toBase : Rspace ⟶ yoneda.obj T.left)
    (hBaseEq : toSrc ≫ yoneda.map M.hom = toBase ≫ yoneda.map T.hom)
    (toIso : ∀ {W : Scheme.{u}} (f : Rspace.obj (op W)),
      C_M.pullback (toSrc.app (op W) f) ≅ C.pullback (toBase.app (op W) f))
    (H : SchemePresheaf.{u}) (j : H ⟶ C.space.left.obj)
    (k : Rspace ⟶ (∏ᶜ (fun _ : Fin m => Over.mk (j ≫ C.space.hom.hom))).left)
    (hk_base : k ≫ (∏ᶜ (fun _ : Fin m => Over.mk (j ≫ C.space.hom.hom))).hom = toBase)
    (hk_π : ∀ {W : Scheme.{u}} (f : Rspace.obj (op W)) (i : Fin m),
      (yonedaEquiv.symm f ≫ k) ≫ (Pi.π (fun _ : Fin m => Over.mk (j ≫ C.space.hom.hom)) i).left ≫ j =
        yoneda.map ((U.family.obj.of.obj.curve.pullback (toSrc.app (op W) f)).marking (Fin.natAdd n i)) ≫
          ((MarkedCurveFamily.ofPointedPullbackIso (toSrc.app (op W) f)
              (U.family.obj.of.obj.curve.reindex (Fin.castAddEmb m)) ≪≫
            (MarkedCurveFamily.pullbackFunctor (toSrc.app (op W) f) n).mapIso eMCF_UM ≪≫
            toIso f).hom.1.left.hom) ≫
          pullback.fst C.space.hom.hom (AlgSpace.ofScheme.map (toBase.app (op W) f)).hom)
    (V : Over T.left) (v : (Over.post yoneda).obj V ⟶ ∏ᶜ (fun _ : Fin m => Over.mk (j ≫ C.space.hom.hom))) :
    (∃ z : yoneda.obj V.left ⟶ Rspace, z ≫ k = v.left) →
    let C' := C.pullback V.hom
    ∃ (E : MarkedCurveFamily V.left (n + m)) (e : E.space ≅ C'.space),
      E.IsStable ∧
      (∀ i : Fin n, E.marking (Fin.castAdd m i) ≫ e.hom.left = C'.marking i) ∧
      ∀ i : Fin m,
        (E.marking (Fin.natAdd n i) ≫ e.hom.left).hom ≫
          pullback.fst C.space.hom.hom (AlgSpace.ofScheme.map V.hom).hom =
            v.left ≫ (Pi.π (fun _ : Fin m => Over.mk (j ≫ C.space.hom.hom)) i).left ≫ j := by
  rintro ⟨z, hz⟩
  let P_U := U.family.obj.of.obj.curve
  let P_Un := P_U.reindex (Fin.castAddEmb m)
  let factors := fun _ : Fin m => Over.mk (j ≫ C.space.hom.hom)
  let power := ∏ᶜ factors
  let C' := C.pullback V.hom
  let eOf {W : Scheme.{u}} (f : Rspace.obj (op W)) :
      MarkedCurveFamily.ofPointed (P_Un.pullback (toSrc.app (op W) f)) ≅
        C.pullback (toBase.app (op W) f) :=
    MarkedCurveFamily.ofPointedPullbackIso (toSrc.app (op W) f) P_Un ≪≫
      (MarkedCurveFamily.pullbackFunctor (toSrc.app (op W) f) n).mapIso eMCF_UM ≪≫
      toIso f
  let f : Rspace.obj (op V.left) := yonedaEquiv z
  have hz_eq : yonedaEquiv.symm f = z := Equiv.symm_apply_apply _ _
  have hfv : toBase.app (op V.left) f = V.hom := by
    have h1 : yoneda.map (toBase.app (op V.left) f) = yoneda.map V.hom := by
      have ha : yoneda.map (toBase.app (op V.left) f) = z ≫ toBase := by
        apply yonedaEquiv.injective; simp [f, yonedaEquiv]
      have hb : z ≫ toBase = z ≫ k ≫ power.hom := congrArg (z ≫ ·) hk_base.symm
      have hc : z ≫ k ≫ power.hom = v.left ≫ power.hom :=
        (Category.assoc _ _ _).symm.trans (congrArg (· ≫ power.hom) hz)
      have hd : v.left ≫ power.hom = yoneda.map V.hom := Over.w v
      exact ha.trans (hb.trans (hc.trans hd))
    exact Functor.map_injective yoneda h1
  let u : V.left ⟶ M.left := toSrc.app (op V.left) f
  have huS : u ≫ M.hom = V.hom ≫ T.hom := by
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app hBaseEq (op V.left)) f
    simpa [u, hfv] using h
  let E : MarkedCurveFamily V.left (n + m) := MarkedCurveFamily.ofPointed (P_U.pullback u)
  let eMCF : MarkedCurveFamily.ofPointed (P_Un.pullback u) ≅ C' :=
    eOf f ≪≫ eqToIso (by rw [hfv])
  let e : E.space ≅ C'.space :=
    { hom := eMCF.hom.1
      inv := eMCF.inv.1
      hom_inv_id := congrArg Subtype.val eMCF.hom_inv_id
      inv_hom_id := congrArg Subtype.val eMCF.inv_hom_id }
  have hPU_st : PrestableMap.IsStableMap (q := 𝟙 V.left)
      ⟨P_U.pullback u, (P_U.pullback u).toBase, Category.comp_id _⟩ := by
    let aV : Over.mk (V.hom ≫ T.hom) ⟶ M := Over.homMk u huS
    let π := Limits.pullback.snd (𝟙 S) (V.hom ≫ T.hom)
    let F₁ := (((markedMapSlicePseudofunctor (𝟙 S) (n + m)).map aV.op.toLoc).toFunctor.obj
      U.family.obj).of.obj
    have hU_st : F₁.IsStableMap := U.isStable_pullback (Over.mk (V.hom ≫ T.hom)) aV
    refine PrestableMap.IsStableMap.of_postcomp (inv π) (IsIso.inv_hom_id π) ?_
    have hmap : F₁.map = F₁.curve.toBase ≫ inv π := by
      erw [← F₁.w, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
    exact PrestableMap.IsStableMap.of_iso
      (PrestableMap.isoMk (F := F₁) (Iso.refl _) (by
        dsimp only [PrestableMap.postcomp]
        erw [Iso.refl_hom, PointedPrestableFamily.id_hom, Category.id_comp]
        exact hmap.symm))
      hU_st
  have hE_st : E.IsStable := smcf_ofPointed_isStable (P_U.pullback u) hPU_st
  refine ⟨E, e, hE_st, fun i => eMCF.hom.2 i, fun i => ?_⟩
  have hgen : ∀ (v₀ : V.left ⟶ T.left) (hv : toBase.app (op V.left) f = v₀),
      yoneda.map ((P_U.pullback u).marking (Fin.natAdd n i)) ≫
        ((eOf f ≪≫ eqToIso (by rw [hv])).hom.1.left.hom) ≫
        pullback.fst C.space.hom.hom (AlgSpace.ofScheme.map v₀).hom =
      yoneda.map ((P_U.pullback u).marking (Fin.natAdd n i)) ≫
        (eOf f).hom.1.left.hom ≫
        pullback.fst C.space.hom.hom (AlgSpace.ofScheme.map (toBase.app (op V.left) f)).hom := by
    rintro _ rfl; simp
  change yoneda.map ((P_U.pullback u).marking (Fin.natAdd n i)) ≫
      eMCF.hom.1.left.hom ≫
      pullback.fst C.space.hom.hom (AlgSpace.ofScheme.map V.hom).hom =
    v.left ≫ (Pi.π factors i).left ≫ j
  rw [hgen V.hom hfv, ← hk_π f i, hz_eq, hz]
  rfl

private lemma smcf_image_mpr {S : Scheme.{u}} {n m : ℕ}
    {M T : Over S} (U : universalStableMarkedCurve M (n + m))
    (C_M : MarkedCurveFamily M.left n)
    (eMCF_UM : MarkedCurveFamily.ofPointed (U.family.obj.of.obj.curve.reindex (Fin.castAddEmb m)) ≅ C_M)
    (x : (markedCurveStack n).obj ⟨op T.left⟩)
    {Rspace : SchemePresheaf.{u}} (hR_alg : IsAlgebraicSpace Rspace)
    (toSrc : Rspace ⟶ yoneda.obj M.left)
    (toBase : Rspace ⟶ yoneda.obj T.left)
    (toIso : ∀ {W : Scheme.{u}} (f : Rspace.obj (op W)),
      C_M.pullback (toSrc.app (op W) f) ≅
        (((ShrinkHoms.inverse ((markedCurveFamilies n).obj ⟨op T.left⟩)).obj x).obj.of).pullback
          (toBase.app (op W) f))
    (hToIso_bijective : ∀ {W : Scheme.{u}} (u : W ⟶ M.left) (v : W ⟶ T.left),
      u ≫ M.hom = v ≫ T.hom →
      ∀ (e : C_M.pullback u ≅
        (((ShrinkHoms.inverse ((markedCurveFamilies n).obj ⟨op T.left⟩)).obj x).obj.of).pullback v),
        ∃! f : Rspace.obj (op W),
          ∃ (hu : toSrc.app (op W) f = u) (hv : toBase.app (op W) f = v),
            (toIso f).hom.1.left.hom =
              eqToHom (by rw [hu]) ≫ e.hom.1.left.hom ≫ eqToHom (by rw [hv]))
    (H : SchemePresheaf.{u})
    (j : H ⟶ (((ShrinkHoms.inverse ((markedCurveFamilies n).obj ⟨op T.left⟩)).obj x).obj.of).space.left.obj)
    (hj_open : (@IsOpenImmersion).presheaf j)
    (hPower_alg : IsAlgebraicSpace
      (∏ᶜ (fun _ : Fin m =>
        Over.mk (j ≫ (((ShrinkHoms.inverse ((markedCurveFamilies n).obj ⟨op T.left⟩)).obj x).obj.of).space.hom.hom))).left)
    (k : Rspace ⟶
      (∏ᶜ (fun _ : Fin m =>
        Over.mk (j ≫ (((ShrinkHoms.inverse ((markedCurveFamilies n).obj ⟨op T.left⟩)).obj x).obj.of).space.hom.hom))).left)
    [Mono k]
    (hk_base : k ≫
      (∏ᶜ (fun _ : Fin m =>
        Over.mk (j ≫ (((ShrinkHoms.inverse ((markedCurveFamilies n).obj ⟨op T.left⟩)).obj x).obj.of).space.hom.hom))).hom =
      toBase)
    (hk_π : ∀ {W : Scheme.{u}} (f : Rspace.obj (op W)) (i : Fin m),
      (yonedaEquiv.symm f ≫ k) ≫
        (Pi.π (fun _ : Fin m =>
          Over.mk (j ≫ (((ShrinkHoms.inverse ((markedCurveFamilies n).obj ⟨op T.left⟩)).obj x).obj.of).space.hom.hom)) i).left ≫ j =
        yoneda.map ((U.family.obj.of.obj.curve.pullback (toSrc.app (op W) f)).marking (Fin.natAdd n i)) ≫
          ((MarkedCurveFamily.ofPointedPullbackIso (toSrc.app (op W) f)
              (U.family.obj.of.obj.curve.reindex (Fin.castAddEmb m)) ≪≫
            (MarkedCurveFamily.pullbackFunctor (toSrc.app (op W) f) n).mapIso eMCF_UM ≪≫
            toIso f).hom.1.left.hom) ≫
          pullback.fst
            (((ShrinkHoms.inverse ((markedCurveFamilies n).obj ⟨op T.left⟩)).obj x).obj.of).space.hom.hom
            (AlgSpace.ofScheme.map (toBase.app (op W) f)).hom)
    (V : Over T.left)
    (v : (Over.post yoneda).obj V ⟶
      ∏ᶜ (fun _ : Fin m =>
        Over.mk (j ≫ (((ShrinkHoms.inverse ((markedCurveFamilies n).obj ⟨op T.left⟩)).obj x).obj.of).space.hom.hom))) :
    let C := ((ShrinkHoms.inverse ((markedCurveFamilies n).obj ⟨op T.left⟩)).obj x).obj.of
    let C' := C.pullback V.hom
    (∃ (E : MarkedCurveFamily V.left (n + m)) (e : E.space ≅ C'.space),
      E.IsStable ∧
      (∀ i : Fin n, E.marking (Fin.castAdd m i) ≫ e.hom.left = C'.marking i) ∧
      ∀ i : Fin m,
        (E.marking (Fin.natAdd n i) ≫ e.hom.left).hom ≫
          pullback.fst C.space.hom.hom (AlgSpace.ofScheme.map V.hom).hom =
            v.left ≫ (Pi.π (fun _ : Fin m => Over.mk (j ≫ C.space.hom.hom)) i).left ≫ j) →
    ∃ z : yoneda.obj V.left ⟶ Rspace, z ≫ k = v.left := by
  intro C C'
  rintro ⟨E, e, hE_st, hMarkN, hMarkM⟩
  have : Mono j := smcf_mono_of_open hj_open
  let P_U := U.family.obj.of.obj.curve
  let P_Un := P_U.reindex (Fin.castAddEmb m)
  let factors := fun _ : Fin m => Over.mk (j ≫ C.space.hom.hom)
  let power := ∏ᶜ factors
  obtain ⟨𝒲, h𝒲⟩ := E.etaleLocally
  refine smcf_descend_cover hR_alg hPower_alg k 𝒲 v.left fun α => ?_
  obtain ⟨Q, eQ, heQ_base, heQ_mark⟩ := h𝒲 α
  let fα : 𝒲.X α ⟶ V.left := 𝒲.f α
  have : Etale fα := 𝒲.map_prop α
  have hC'_g0 : C'.GenusZero :=
    ((ShrinkHoms.inverse ((markedCurveFamilies n).obj ⟨op V.left⟩)).obj
      (((markedCurveStack n).map V.hom.op.toLoc).toFunctor.obj x)).property
  let eEC'_hom : Limits.pullback E.space.hom.hom (AlgSpace.ofScheme.map fα).hom ⟶
      Limits.pullback C'.space.hom.hom (AlgSpace.ofScheme.map fα).hom :=
    pullback.map E.space.hom.hom (AlgSpace.ofScheme.map fα).hom
      C'.space.hom.hom (AlgSpace.ofScheme.map fα).hom
      e.hom.left.hom (𝟙 _) (𝟙 _)
      (by rw [Category.comp_id]; exact (congrArg InducedCategory.Hom.hom (Over.w e.hom)).symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm)
  let eEC'_inv : Limits.pullback C'.space.hom.hom (AlgSpace.ofScheme.map fα).hom ⟶
      Limits.pullback E.space.hom.hom (AlgSpace.ofScheme.map fα).hom :=
    pullback.map C'.space.hom.hom (AlgSpace.ofScheme.map fα).hom
      E.space.hom.hom (AlgSpace.ofScheme.map fα).hom
      e.inv.left.hom (𝟙 _) (𝟙 _)
      (by rw [Category.comp_id]; exact (congrArg InducedCategory.Hom.hom (Over.w e.inv)).symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm)
  have heEC'_hom_fst : eEC'_hom ≫ pullback.fst C'.space.hom.hom (AlgSpace.ofScheme.map fα).hom =
      pullback.fst E.space.hom.hom (AlgSpace.ofScheme.map fα).hom ≫ e.hom.left.hom :=
    pullback.lift_fst _ _ _
  have heEC'_hom_snd : eEC'_hom ≫ pullback.snd C'.space.hom.hom (AlgSpace.ofScheme.map fα).hom =
      pullback.snd E.space.hom.hom (AlgSpace.ofScheme.map fα).hom :=
    (pullback.lift_snd _ _ _).trans (Category.comp_id _)
  have heEC'_inv_fst : eEC'_inv ≫ pullback.fst E.space.hom.hom (AlgSpace.ofScheme.map fα).hom =
      pullback.fst C'.space.hom.hom (AlgSpace.ofScheme.map fα).hom ≫ e.inv.left.hom :=
    pullback.lift_fst _ _ _
  have heEC'_inv_snd : eEC'_inv ≫ pullback.snd E.space.hom.hom (AlgSpace.ofScheme.map fα).hom =
      pullback.snd C'.space.hom.hom (AlgSpace.ofScheme.map fα).hom :=
    (pullback.lift_snd _ _ _).trans (Category.comp_id _)
  let eEC' : Limits.pullback E.space.hom.hom (AlgSpace.ofScheme.map fα).hom ≅
      Limits.pullback C'.space.hom.hom (AlgSpace.ofScheme.map fα).hom :=
    { hom := eEC'_hom
      inv := eEC'_inv
      hom_inv_id := by
        apply pullback.hom_ext
        · have h : e.hom.left.hom ≫ e.inv.left.hom = 𝟙 E.space.left.obj :=
            congrArg (fun φ => φ.left.hom) e.hom_inv_id
          rw [Category.assoc, heEC'_inv_fst, ← Category.assoc, heEC'_hom_fst,
            Category.assoc, h, Category.comp_id, Category.id_comp]
        · rw [Category.assoc, heEC'_inv_snd, heEC'_hom_snd, Category.id_comp]
      inv_hom_id := by
        apply pullback.hom_ext
        · have h : e.inv.left.hom ≫ e.hom.left.hom = 𝟙 C'.space.left.obj :=
            congrArg (fun φ => φ.left.hom) e.inv_hom_id
          rw [Category.assoc, heEC'_hom_fst, ← Category.assoc, heEC'_inv_fst,
            Category.assoc, h, Category.comp_id, Category.id_comp]
        · rw [Category.assoc, heEC'_hom_snd, heEC'_inv_snd, Category.id_comp] }
  have hQg0 : Stack.GenusZero Q.toBase := by
    refine hC'_g0 (𝒲.X α) fα inferInstance (Q.reindex (Fin.castAddEmb m))
      (eEC'.symm ≪≫ eQ) ?_ ?_
    · erw [Iso.trans_hom, Category.assoc, heQ_base, heEC'_inv_snd]
      rfl
    · intro i
      erw [Iso.trans_inv, Category.assoc, heEC'_hom_fst, ← Category.assoc (eQ.inv),
        ← Category.assoc, heQ_mark (Fin.castAdd m i), Category.assoc]
      exact congrArg (yoneda.map fα ≫ ·) (congrArg InducedCategory.Hom.hom (hMarkN i))
  have hQst : PrestableMap.IsStableMap (q := 𝟙 (𝒲.X α)) ⟨Q, Q.toBase, Category.comp_id _⟩ :=
    smcf_isStable_of_pullbackIso hE_st fα Q eQ heQ_base heQ_mark
  let stQ := smcf_mkStableObj (fα ≫ V.hom ≫ T.hom) Q hQg0 hQst
  obtain ⟨aα, ⟨isoA⟩, -⟩ := U.existsUnique_classifyingMap (Over.mk (fα ≫ V.hom ≫ T.hom)) stQ
  let φQ : Q ≅ P_U.pullback aα.left :=
    { hom := isoA.hom.hom.iso.hom.hom.curve
      inv := isoA.inv.hom.iso.hom.hom.curve
      hom_inv_id := congrArg (fun η => η.hom.iso.hom.hom.curve) isoA.hom_inv_id
      inv_hom_id := congrArg (fun η => η.hom.iso.hom.hom.curve) isoA.inv_hom_id }
  let φQn : Q.reindex (Fin.castAddEmb m) ≅ P_Un.pullback aα.left :=
    { hom := ⟨φQ.hom.hom, φQ.hom.hom_comp_toBase, fun i => φQ.hom.marking_comp_hom (Fin.castAdd m i)⟩
      inv := ⟨φQ.inv.hom, φQ.inv.hom_comp_toBase, fun i => φQ.inv.marking_comp_hom (Fin.castAdd m i)⟩
      hom_inv_id := by
        have h := congrArg PointedPrestableFamily.Hom.hom φQ.hom_inv_id
        exact PointedPrestableFamily.hom_ext h
      inv_hom_id := by
        have h := congrArg PointedPrestableFamily.Hom.hom φQ.inv_hom_id
        exact PointedPrestableFamily.hom_ext h }
  let eQC' : MarkedCurveFamily.ofPointed (Q.reindex (Fin.castAddEmb m)) ≅ C'.pullback fα :=
    { hom := MarkedCurveFamily.homMk (eQ.inv ≫ eEC'.hom)
        (by
          erw [Category.assoc, heEC'_hom_snd]
          exact (Iso.inv_comp_eq eQ).2 heQ_base.symm)
        (fun i => by
          apply pullback.hom_ext
          · erw [Category.assoc, Category.assoc, heEC'_hom_fst, ← Category.assoc (eQ.inv),
              ← Category.assoc, heQ_mark (Fin.castAdd m i), Category.assoc]
            have hm := congrArg InducedCategory.Hom.hom (hMarkN i)
            exact (congrArg (yoneda.map fα ≫ ·) hm).trans (pullback.lift_fst _ _ _).symm
          · have heQ_inv : eQ.inv ≫ pullback.snd E.space.hom.hom (AlgSpace.ofScheme.map fα).hom =
                yoneda.map Q.toBase := (Iso.inv_comp_eq eQ).2 heQ_base.symm
            erw [Category.assoc, Category.assoc, heEC'_hom_snd, heQ_inv, ← yoneda.map_comp,
              PointedPrestableFamily.marking_comp_toBase, yoneda.map_id]
            exact (pullback.lift_snd _ _ _).symm)
      inv := MarkedCurveFamily.homMk (eEC'.inv ≫ eQ.hom)
        (by erw [Category.assoc, heQ_base, heEC'_inv_snd]; rfl)
        (fun i => by
          exact (cancel_mono eQ.inv).mp (by
            erw [Category.assoc, Category.assoc, eQ.hom_inv_id, Category.comp_id]
            apply pullback.hom_ext
            · erw [Category.assoc, heEC'_inv_fst,
                ← Category.assoc (((C'.pullback fα).marking i).hom), pullback.lift_fst,
                Category.assoc, heQ_mark (Fin.castAdd m i)]
              have hinv : e.hom.left.hom ≫ e.inv.left.hom = 𝟙 E.space.left.obj :=
                congrArg (fun φ => φ.left.hom) e.hom_inv_id
              have hm : (E.marking (Fin.castAdd m i)).hom ≫ e.hom.left.hom = (C'.marking i).hom :=
                congrArg InducedCategory.Hom.hom (hMarkN i)
              exact (congrArg (yoneda.map fα ≫ ·) (congrArg (· ≫ e.inv.left.hom) hm.symm)).trans
                (congrArg (yoneda.map fα ≫ ·)
                  ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hinv).trans (Category.comp_id _))))
            · erw [Category.assoc, heEC'_inv_snd, pullback.lift_snd]
              have heQ_inv : eQ.inv ≫ pullback.snd E.space.hom.hom (AlgSpace.ofScheme.map fα).hom =
                  yoneda.map Q.toBase := (Iso.inv_comp_eq eQ).2 heQ_base.symm
              have hb : yoneda.map (Q.marking (Fin.castAdd m i)) ≫ eQ.inv ≫
                  pullback.snd E.space.hom.hom (AlgSpace.ofScheme.map fα).hom = 𝟙 _ := by
                erw [heQ_inv, ← yoneda.map_comp,
                  PointedPrestableFamily.marking_comp_toBase, yoneda.map_id]
              exact hb.symm))
      hom_inv_id := MarkedCurveFamily.hom_ext (by
        simp only [MarkedCurveFamily.comp_left_hom, MarkedCurveFamily.id_left_hom,
          MarkedCurveFamily.homMk, Over.homMk_left]
        erw [Category.assoc, ← Category.assoc eEC'.hom, eEC'.hom_inv_id, Category.id_comp,
          eQ.inv_hom_id]
        rfl)
      inv_hom_id := MarkedCurveFamily.hom_ext (by
        simp only [MarkedCurveFamily.comp_left_hom, MarkedCurveFamily.id_left_hom,
          MarkedCurveFamily.homMk, Over.homMk_left]
        erw [Category.assoc, ← Category.assoc eQ.hom, eQ.hom_inv_id, Category.id_comp,
          eEC'.inv_hom_id]
        rfl) }
  let eα : C_M.pullback aα.left ≅ C.pullback (fα ≫ V.hom) :=
    ((MarkedCurveFamily.pullbackFunctor aα.left n).mapIso eMCF_UM).symm ≪≫
      (MarkedCurveFamily.ofPointedPullbackIso aα.left P_Un).symm ≪≫
      (MarkedCurveFamily.ofPointedFunctor (𝒲.X α) n).mapIso φQn.symm ≪≫
      eQC' ≪≫ ((MarkedCurveFamily.pullbackCompIso V.hom fα n).app C).symm
  obtain ⟨f_pt, ⟨hfu, hfv, hfe⟩, -⟩ := hToIso_bijective aα.left (fα ≫ V.hom)
    ((Over.w aα).trans (Category.assoc _ _ _).symm) eα
  refine ⟨yonedaEquiv.symm f_pt, ?_⟩
  have hhom : Over.homMk (U := Over.mk (AlgSpace.ofScheme.map (fα ≫ V.hom)).hom) (V := power)
      (yonedaEquiv.symm f_pt ≫ k)
      (by
        change (yonedaEquiv.symm f_pt ≫ k) ≫ power.hom = yoneda.map (fα ≫ V.hom)
        erw [Category.assoc, hk_base]
        apply yonedaEquiv.injective
        have hL : yonedaEquiv (yonedaEquiv.symm f_pt ≫ toBase) = toBase.app (op (𝒲.X α)) f_pt := by
          simp [yonedaEquiv]
        have hR : yonedaEquiv (yoneda.map (fα ≫ V.hom)) = fα ≫ V.hom := by
          simp [yonedaEquiv]
        exact hL.trans (hfv.trans hR.symm)) =
      Over.homMk (U := Over.mk (AlgSpace.ofScheme.map (fα ≫ V.hom)).hom) (V := power)
        (yoneda.map fα ≫ v.left)
        (by
          change (yoneda.map fα ≫ v.left) ≫ power.hom = yoneda.map (fα ≫ V.hom)
          erw [Category.assoc, Over.w v, ← yoneda.map_comp]) := by
    apply Pi.hom_ext
    intro i
    ext1
    change (yonedaEquiv.symm f_pt ≫ k) ≫ (Pi.π factors i).left =
      (yoneda.map fα ≫ v.left) ≫ (Pi.π factors i).left
    have hR : (yoneda.map fα ≫ v.left) ≫ (Pi.π factors i).left ≫ j =
        yoneda.map fα ≫ (E.marking (Fin.natAdd n i) ≫ e.hom.left).hom ≫
          pullback.fst C.space.hom.hom (AlgSpace.ofScheme.map V.hom).hom :=
      (Category.assoc _ _ _).trans (congrArg (yoneda.map fα ≫ ·) (hMarkM i).symm)
    rw [← cancel_mono j, Category.assoc (yonedaEquiv.symm f_pt ≫ k)]
    erw [Category.assoc (yoneda.map fα ≫ v.left), hR, hk_π f_pt i]
    have hgen : ∀ (u' : 𝒲.X α ⟶ M.left) (hu : u' = aα.left)
        (v' : 𝒲.X α ⟶ T.left) (hv : v' = fα ≫ V.hom)
        (eT : C_M.pullback u' ≅ C.pullback v'),
        eT.hom.1.left.hom = eqToHom (by rw [hu]) ≫ eα.hom.1.left.hom ≫ eqToHom (by rw [hv]) →
        yoneda.map ((P_U.pullback u').marking (Fin.natAdd n i)) ≫
          (MarkedCurveFamily.ofPointedPullbackIso u' P_Un ≪≫
            (MarkedCurveFamily.pullbackFunctor u' n).mapIso eMCF_UM ≪≫ eT).hom.1.left.hom ≫
          pullback.fst C.space.hom.hom (AlgSpace.ofScheme.map v').hom =
        yoneda.map fα ≫ (E.marking (Fin.natAdd n i) ≫ e.hom.left).hom ≫
          pullback.fst C.space.hom.hom (AlgSpace.ofScheme.map V.hom).hom := by
      rintro _ rfl _ rfl eT heT
      have heT_iso : eT = eα := by
        apply Iso.ext; apply MarkedCurveFamily.hom_ext
        simpa using heT
      rw [heT_iso]
      have hcancel : (MarkedCurveFamily.ofPointedPullbackIso aα.left P_Un ≪≫
          (MarkedCurveFamily.pullbackFunctor aα.left n).mapIso eMCF_UM ≪≫ eα).hom =
          ((MarkedCurveFamily.ofPointedFunctor (𝒲.X α) n).mapIso φQn.symm ≪≫
            eQC' ≪≫ ((MarkedCurveFamily.pullbackCompIso V.hom fα n).app C).symm).hom := by
        dsimp only [eα]
        erw [Iso.trans_hom, Iso.trans_hom, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Iso.symm_hom,
          ← Category.assoc ((MarkedCurveFamily.pullbackFunctor aα.left n).mapIso eMCF_UM).hom,
          Iso.hom_inv_id, Category.id_comp,
          ← Category.assoc (MarkedCurveFamily.ofPointedPullbackIso aα.left P_Un).hom,
          Iso.hom_inv_id, Category.id_comp]
        rfl
      have h1 : ((MarkedCurveFamily.pullbackCompIso V.hom fα n).inv.app C).1.left.hom ≫
          pullback.fst C.space.hom.hom (AlgSpace.ofScheme.map (fα ≫ V.hom)).hom =
          pullback.fst C'.space.hom.hom (AlgSpace.ofScheme.map fα).hom ≫
            pullback.fst C.space.hom.hom (AlgSpace.ofScheme.map V.hom).hom :=
        pullback.lift_fst _ _ _
      have h2 : eQC'.hom.1.left.hom ≫
          pullback.fst C'.space.hom.hom (AlgSpace.ofScheme.map fα).hom =
          eQ.inv ≫ pullback.fst E.space.hom.hom (AlgSpace.ofScheme.map fα).hom ≫ e.hom.left.hom :=
        (Category.assoc _ _ _).trans (congrArg (eQ.inv ≫ ·) heEC'_hom_fst)
      have h3 : yoneda.map ((P_U.pullback aα.left).marking (Fin.natAdd n i)) ≫
          ((MarkedCurveFamily.ofPointedFunctor (𝒲.X α) n).map φQn.inv).1.left.hom =
          yoneda.map (Q.marking (Fin.natAdd n i)) := by
        change yoneda.map ((P_U.pullback aα.left).marking (Fin.natAdd n i)) ≫
          yoneda.map φQ.inv.hom = _
        rw [← yoneda.map_comp, φQ.inv.marking_comp_hom]
      have hLHS_exp : ((MarkedCurveFamily.ofPointedFunctor (𝒲.X α) n).mapIso φQn.symm ≪≫
            eQC' ≪≫ ((MarkedCurveFamily.pullbackCompIso V.hom fα n).app C).symm).hom.1.left.hom =
          ((MarkedCurveFamily.ofPointedFunctor (𝒲.X α) n).map φQn.inv).1.left.hom ≫
            eQC'.hom.1.left.hom ≫
            ((MarkedCurveFamily.pullbackCompIso V.hom fα n).inv.app C).1.left.hom := by
        erw [Iso.trans_hom, MarkedCurveFamily.comp_left_hom, Iso.trans_hom,
          MarkedCurveFamily.comp_left_hom]
        rfl
      rw [hcancel, hLHS_exp]
      erw [Category.assoc, Category.assoc, h1, ← Category.assoc (eQC'.hom.1.left.hom), h2,
        ← Category.assoc (yoneda.map ((P_U.pullback aα.left).marking (Fin.natAdd n i))), h3,
        ← Category.assoc (yoneda.map (Q.marking (Fin.natAdd n i))),
        ← Category.assoc (yoneda.map (Q.marking (Fin.natAdd n i)) ≫ eQ.inv),
        heQ_mark (Fin.natAdd n i), Category.assoc, Category.assoc]
    exact hgen (toSrc.app (op (𝒲.X α)) f_pt) hfu (toBase.app (op (𝒲.X α)) f_pt) hfv
      (toIso f_pt) hfe
  exact congrArg CommaMorphism.left hhom

private lemma smcf_thickening_lift {T_left : Scheme.{u}} {n m : ℕ}
    (C : MarkedCurveFamily T_left n)
    (H : SchemePresheaf.{u}) (j : H ⟶ C.space.left.obj)
    (𝒰 : Scheme.Cover.{u} Scheme.etalePrecoverage T_left)
    (P_of : ∀ i : 𝒰.I₀, PointedPrestableFamily (𝒰.X i) n)
    (a_of : ∀ i : 𝒰.I₀, yoneda.obj (P_of i).total ⟶ C.space.left.obj)
    (b_of : ∀ i : 𝒰.I₀, yoneda.obj (↑(P_of i).toBase.smoothLocus : Scheme.{u}) ⟶ H)
    (ha_pb : ∀ i : 𝒰.I₀,
      IsPullback (a_of i) (yoneda.map (P_of i).toBase) C.space.hom.hom (yoneda.map (𝒰.f i)))
    (hb_pb : ∀ i : 𝒰.I₀,
      IsPullback (b_of i) (yoneda.map (P_of i).toBase.smoothLocus.ι) j (a_of i))
    (hm_of : ∀ (i : 𝒰.I₀) (r : Fin n),
      yoneda.map ((P_of i).marking r) ≫ a_of i = yoneda.map (𝒰.f i) ≫ (C.marking r).hom)
    {Rspace : SchemePresheaf.{u}} (hR_alg : IsAlgebraicSpace Rspace)
    (hPower_alg : IsAlgebraicSpace (∏ᶜ (fun _ : Fin m => Over.mk (j ≫ C.space.hom.hom))).left)
    (k : Rspace ⟶ (∏ᶜ (fun _ : Fin m => Over.mk (j ≫ C.space.hom.hom))).left)
    [Mono k]
    (hImageIff : ∀ (V : Over T_left)
        (v : (Over.post yoneda).obj V ⟶ ∏ᶜ (fun _ : Fin m => Over.mk (j ≫ C.space.hom.hom))),
      (∃ z : yoneda.obj V.left ⟶ Rspace, z ≫ k = v.left) ↔
      let C' := C.pullback V.hom
      ∃ (E : MarkedCurveFamily V.left (n + m)) (e : E.space ≅ C'.space),
        E.IsStable ∧
        (∀ i : Fin n, E.marking (Fin.castAdd m i) ≫ e.hom.left = C'.marking i) ∧
        ∀ i : Fin m,
          (E.marking (Fin.natAdd n i) ≫ e.hom.left).hom ≫
            pullback.fst C.space.hom.hom (AlgSpace.ofScheme.map V.hom).hom =
              v.left ≫ (Pi.π (fun _ : Fin m => Over.mk (j ≫ C.space.hom.hom)) i).left ≫ j)
    {T₀ T' : Scheme.{u}} [IsAffine T'] (i : T₀ ⟶ T') [IsFirstOrderThickening i]
    (v : yoneda.obj T' ⟶ (∏ᶜ (fun _ : Fin m => Over.mk (j ≫ C.space.hom.hom))).left) :
    (∃ g : yoneda.obj T₀ ⟶ Rspace, g ≫ k = yoneda.map i ≫ v) →
    ∃ l : yoneda.obj T' ⟶ Rspace, l ≫ k = v := by
  rintro ⟨g, hg⟩
  let factors := fun _ : Fin m => Over.mk (j ≫ C.space.hom.hom)
  let power := ∏ᶜ factors
  have : IsThickening i := IsFirstOrderThickening.isThickening i
  let f' : T' ⟶ T_left := yoneda.preimage (v ≫ power.hom)
  have hf' : yoneda.map f' = v ≫ power.hom := yoneda.map_preimage _
  have hstab : Scheme.etalePrecoverage.IsStableUnderBaseChange :=
    @Scheme.instIsStableUnderBaseChangePrecoverageOfIsJointlySurjectivePreservingOfIsStableUnderBaseChange
      @Etale.{u} (Scheme.isJointlySurjectivePreserving _) inferInstance
  refine smcf_descend_cover hR_alg hPower_alg k (𝒰.pullback₁ f') v fun idx0 => ?_
  let idx : 𝒰.I₀ := idx0
  let V' : Scheme.{u} := Limits.pullback f' (𝒰.f idx)
  let p₁' : V' ⟶ T' := Limits.pullback.fst f' (𝒰.f idx)
  let p₂' : V' ⟶ 𝒰.X idx := Limits.pullback.snd f' (𝒰.f idx)
  let fV' : V' ⟶ T_left := p₁' ≫ f'
  have hfV' : fV' = p₂' ≫ 𝒰.f idx := Limits.pullback.condition
  let V₀ : Scheme.{u} := Limits.pullback i p₁'
  let q₀ : V₀ ⟶ T₀ := Limits.pullback.fst i p₁'
  let i' : V₀ ⟶ V' := Limits.pullback.snd i p₁'
  have : Surjective i' :=
    (inferInstance : MorphismProperty.IsStableUnderBaseChange @Surjective).of_isPullback
      (IsPullback.of_hasPullback i p₁') inferInstance
  let P' : PointedPrestableFamily V' n := (P_of idx).pullback p₂'
  let aP' : yoneda.obj P'.total ⟶ C.space.left.obj :=
    yoneda.map (Limits.pullback.fst (P_of idx).toBase p₂') ≫ a_of idx
  have haP'_pb : IsPullback aP' (yoneda.map P'.toBase) C.space.hom.hom (yoneda.map fV') := by
    rw [hfV', Functor.map_comp]
    exact ((IsPullback.of_hasPullback (P_of idx).toBase p₂').map yoneda).paste_horiz (ha_pb idx)
  have hs_ex : ∀ r : Fin m,
      ∃ sr : V' ⟶ P'.total,
        sr ≫ P'.toBase = 𝟙 V' ∧
        Set.range sr.base ⊆ (P'.toBase.smoothLocus : Set P'.total) ∧
        yoneda.map sr ≫ aP' = yoneda.map p₁' ≫ v ≫ (Pi.π factors r).left ≫ j := by
    intro r
    have hcomm : (yoneda.map p₁' ≫ v ≫ (Pi.π factors r).left ≫ j) ≫ C.space.hom.hom =
        yoneda.map (𝟙 V') ≫ yoneda.map fV' := by
      rw [yoneda.map_id, Category.id_comp, Category.assoc, Category.assoc, Category.assoc]
      have hw : (Pi.π factors r).left ≫ j ≫ C.space.hom.hom = power.hom := Over.w (Pi.π factors r)
      erw [hw, ← hf', ← yoneda.map_comp]
    let sr : V' ⟶ P'.total :=
      yoneda.preimage (haP'_pb.lift (yoneda.map p₁' ≫ v ≫ (Pi.π factors r).left ≫ j)
        (yoneda.map (𝟙 V')) hcomm)
    have hsr_a : yoneda.map sr ≫ aP' = yoneda.map p₁' ≫ v ≫ (Pi.π factors r).left ≫ j := by
      dsimp only [sr]; rw [yoneda.map_preimage]; exact haP'_pb.lift_fst _ _ _
    have hsr_base : sr ≫ P'.toBase = 𝟙 V' := by
      apply Functor.map_injective yoneda
      rw [Functor.map_comp]; dsimp only [sr]; rw [yoneda.map_preimage]; exact haP'_pb.lift_snd _ _ _
    have hsm : P'.toBase.smoothLocus =
        (Limits.pullback.fst (P_of idx).toBase p₂') ⁻¹ᵁ (P_of idx).toBase.smoothLocus :=
      Stacks.AlgebraicGeometry.Scheme.Hom.smoothLocus_eq_preimage_of_isPullback
        (IsPullback.of_hasPullback (P_of idx).toBase p₂') (Or.inl inferInstance)
    let liftSm : V' ⟶ ↑(P_of idx).toBase.smoothLocus :=
      yoneda.preimage ((hb_pb idx).lift
        (yoneda.map p₁' ≫ v ≫ (Pi.π factors r).left)
        (yoneda.map (sr ≫ Limits.pullback.fst (P_of idx).toBase p₂'))
        (by
          erw [Category.assoc, Category.assoc, ← hsr_a, yoneda.map_comp, Category.assoc]))
    have hliftSm_ι : liftSm ≫ (P_of idx).toBase.smoothLocus.ι =
        sr ≫ Limits.pullback.fst (P_of idx).toBase p₂' := by
      apply Functor.map_injective yoneda
      rw [Functor.map_comp]; dsimp only [liftSm]; rw [yoneda.map_preimage, (hb_pb idx).lift_snd]
    have hsr_sm : Set.range sr.base ⊆ (P'.toBase.smoothLocus : Set P'.total) := by
      rintro _ ⟨x', rfl⟩
      rw [hsm]
      change Limits.pullback.fst (P_of idx).toBase p₂' (sr x') ∈
        ((P_of idx).toBase.smoothLocus : Set (P_of idx).total)
      erw [← Scheme.Hom.comp_apply, ← hliftSm_ι, Scheme.Hom.comp_apply,
        ← (P_of idx).toBase.smoothLocus.range_ι]
      exact ⟨liftSm x', rfl⟩
    exact ⟨sr, hsr_base, hsr_sm, hsr_a⟩
  let s (r : Fin m) : V' ⟶ P'.total := (hs_ex r).choose
  have hs_base (r : Fin m) : s r ≫ P'.toBase = 𝟙 V' := (hs_ex r).choose_spec.1
  have hs_sm (r : Fin m) : Set.range (s r).base ⊆ (P'.toBase.smoothLocus : Set P'.total) :=
    (hs_ex r).choose_spec.2.1
  have hs_a (r : Fin m) :
      yoneda.map (s r) ≫ aP' = yoneda.map p₁' ≫ v ≫ (Pi.π factors r).left ≫ j :=
    (hs_ex r).choose_spec.2.2
  let marks' : Fin (n + m) → (V' ⟶ P'.total) := Fin.addCases P'.marking s
  have hmarks'_base : ∀ r : Fin (n + m), marks' r ≫ P'.toBase = 𝟙 V' :=
    Fin.addCases
      (fun i => by dsimp only [marks']; rw [Fin.addCases_left]; exact P'.marking_comp_toBase i)
      (fun i => by dsimp only [marks']; rw [Fin.addCases_right]; exact hs_base i)
  have hmarks'_sm : ∀ r : Fin (n + m),
      Set.range (marks' r).base ⊆ (P'.toBase.smoothLocus : Set P'.total) :=
    Fin.addCases
      (fun i => by dsimp only [marks']; rw [Fin.addCases_left]; exact P'.range_marking_subset_smoothLocus i)
      (fun i => by dsimp only [marks']; rw [Fin.addCases_right]; exact hs_sm i)
  let vV₀ : (Over.post yoneda).obj (Over.mk (i' ≫ fV')) ⟶ power :=
    Over.homMk (U := (Over.post yoneda).obj (Over.mk (i' ≫ fV'))) (V := power)
      (yoneda.map (i' ≫ p₁') ≫ v)
      (by
        change (yoneda.map (i' ≫ p₁') ≫ v) ≫ power.hom = yoneda.map (i' ≫ p₁' ≫ f')
        erw [Category.assoc, ← hf', ← yoneda.map_comp, Category.assoc])
  have hvV₀_lift : ∃ z₀ : yoneda.obj V₀ ⟶ Rspace, z₀ ≫ k = vV₀.left := by
    refine ⟨yoneda.map q₀ ≫ g, ?_⟩
    change (yoneda.map q₀ ≫ g) ≫ k = yoneda.map (i' ≫ p₁') ≫ v
    rw [Category.assoc, hg, ← Category.assoc, ← yoneda.map_comp, Limits.pullback.condition]
  obtain ⟨E₀, e₀, hE₀_st, hE₀_markN, hE₀_markM⟩ := (hImageIff (Over.mk (i' ≫ fV')) vV₀).mp hvV₀_lift
  let P₀ : PointedPrestableFamily V₀ n := P'.pullback i'
  have haP₀_pb : IsPullback (yoneda.map (Limits.pullback.fst P'.toBase i') ≫ aP')
      (yoneda.map P₀.toBase) C.space.hom.hom (yoneda.map (i' ≫ fV')) := by
    rw [Functor.map_comp]
    exact ((IsPullback.of_hasPullback P'.toBase i').map yoneda).paste_horiz haP'_pb
  have hC₀_pb : IsPullback
      (pullback.fst C.space.hom.hom (AlgSpace.ofScheme.map (i' ≫ fV')).hom)
      (pullback.snd C.space.hom.hom (AlgSpace.ofScheme.map (i' ≫ fV')).hom)
      C.space.hom.hom (yoneda.map (i' ≫ fV')) :=
    IsPullback.of_hasPullback _ _
  let eP₀C₀ : yoneda.obj P₀.total ≅
      pullback C.space.hom.hom (AlgSpace.ofScheme.map (i' ≫ fV')).hom :=
    haP₀_pb.isoIsPullback _ _ hC₀_pb
  let eP₀E₀ : yoneda.obj P₀.total ≅ E₀.space.left.obj :=
    eP₀C₀ ≪≫
      { hom := e₀.inv.left.hom
        inv := e₀.hom.left.hom
        hom_inv_id := by
          have h := congrArg (fun φ => φ.left.hom) e₀.inv_hom_id
          exact h
        inv_hom_id := by
          have h := congrArg (fun φ => φ.left.hom) e₀.hom_inv_id
          exact h }
  have heP₀E₀_base : eP₀E₀.hom ≫ E₀.space.hom.hom = yoneda.map P₀.toBase := by
    simp only [eP₀E₀, Iso.trans_hom]
    erw [Category.assoc]
    have hw : e₀.inv.left.hom ≫ E₀.space.hom.hom = (C.pullback (i' ≫ fV')).space.hom.hom :=
      congrArg InducedCategory.Hom.hom (Over.w e₀.inv)
    erw [hw]
    exact haP₀_pb.isoIsPullback_hom_snd _ _ hC₀_pb
  let marks₀ (r : Fin (n + m)) : V₀ ⟶ P₀.total :=
    Limits.pullback.lift (i' ≫ marks' r) (𝟙 V₀)
      (by rw [Category.assoc, hmarks'_base r, Category.comp_id, Category.id_comp])
  have heP₀E₀_mark : ∀ r : Fin (n + m),
      yoneda.map (marks₀ r) ≫ eP₀E₀.hom = (E₀.marking r).hom := by
    have hC₀_eq : ∀ r : Fin (n + m),
        yoneda.map (marks₀ r) ≫ eP₀C₀.hom = (E₀.marking r ≫ e₀.hom.left).hom := by
      refine Fin.addCases (fun r => ?_) (fun r => ?_)
      · rw [hE₀_markN r]
        apply pullback.hom_ext
        · dsimp only [eP₀C₀]
          erw [Category.assoc, haP₀_pb.isoIsPullback_hom_fst _ _ hC₀_pb,
            ← Category.assoc (yoneda.map (marks₀ (Fin.castAdd m r))), ← yoneda.map_comp]
          dsimp only [marks₀, marks']
          erw [Limits.pullback.lift_fst, Fin.addCases_left, yoneda.map_comp, Category.assoc]
          dsimp only [aP']
          erw [← Category.assoc (yoneda.map (P'.marking r)), ← yoneda.map_comp,
            PointedPrestableFamily.pullback_marking_fst, yoneda.map_comp, Category.assoc,
            hm_of idx r, ← Category.assoc, ← yoneda.map_comp, ← Category.assoc,
            ← yoneda.map_comp, Category.assoc, ← hfV']
          exact (pullback.lift_fst _ _ _).symm
        · dsimp only [eP₀C₀]
          erw [Category.assoc, haP₀_pb.isoIsPullback_hom_snd _ _ hC₀_pb, ← yoneda.map_comp]
          change yoneda.map (marks₀ (Fin.castAdd m r) ≫ Limits.pullback.snd P'.toBase i') = _
          dsimp only [marks₀]
          erw [Limits.pullback.lift_snd, yoneda.map_id]
          exact (pullback.lift_snd _ _ _).symm
      · apply pullback.hom_ext
        · dsimp only [eP₀C₀]
          erw [Category.assoc, haP₀_pb.isoIsPullback_hom_fst _ _ hC₀_pb,
            ← Category.assoc (yoneda.map (marks₀ (Fin.natAdd n r))), ← yoneda.map_comp]
          dsimp only [marks₀, marks']
          erw [Limits.pullback.lift_fst, Fin.addCases_right, yoneda.map_comp, Category.assoc,
            hs_a r, ← Category.assoc (yoneda.map i'), ← yoneda.map_comp, hE₀_markM r]
          rfl
        · dsimp only [eP₀C₀]
          erw [Category.assoc, haP₀_pb.isoIsPullback_hom_snd _ _ hC₀_pb, ← yoneda.map_comp]
          change yoneda.map (marks₀ (Fin.natAdd n r) ≫ Limits.pullback.snd P'.toBase i') = _
          dsimp only [marks₀]
          erw [Limits.pullback.lift_snd, yoneda.map_id]
          have hw : (E₀.marking (Fin.natAdd n r)).hom ≫ E₀.space.hom.hom = 𝟙 (yoneda.obj V₀) :=
            congrArg InducedCategory.Hom.hom (E₀.marking_comp_hom (Fin.natAdd n r))
          have hwo : e₀.hom.left.hom ≫ (C.pullback (i' ≫ fV')).space.hom.hom = E₀.space.hom.hom :=
            congrArg InducedCategory.Hom.hom (Over.w e₀.hom)
          change 𝟙 (yoneda.obj V₀) = ((E₀.marking (Fin.natAdd n r)).hom ≫ e₀.hom.left.hom) ≫
            (C.pullback (i' ≫ fV')).space.hom.hom
          rw [Category.assoc, hwo, hw]
    intro r
    have hinv : e₀.hom.left.hom ≫ e₀.inv.left.hom = 𝟙 E₀.space.left.obj :=
      congrArg (fun φ => φ.left.hom) e₀.hom_inv_id
    have h1 : yoneda.map (marks₀ r) ≫ eP₀E₀.hom =
        (yoneda.map (marks₀ r) ≫ eP₀C₀.hom) ≫ e₀.inv.left.hom :=
      (Category.assoc _ _ _).symm
    have h2 : (yoneda.map (marks₀ r) ≫ eP₀C₀.hom) ≫ e₀.inv.left.hom =
        ((E₀.marking r).hom ≫ e₀.hom.left.hom) ≫ e₀.inv.left.hom :=
      congrArg (· ≫ e₀.inv.left.hom) (hC₀_eq r)
    have h3 : ((E₀.marking r).hom ≫ e₀.hom.left.hom) ≫ e₀.inv.left.hom = (E₀.marking r).hom := by
      rw [Category.assoc, hinv, Category.comp_id]
    exact h1.trans (h2.trans h3)
  have hmarks'_disj : Pairwise fun r₁ r₂ =>
      Disjoint (Set.range (marks' r₁)) (Set.range (marks' r₂)) := by
    intro r₁ r₂ hne
    rw [Set.disjoint_left]
    rintro _ ⟨x₁, rfl⟩ ⟨x₂, hx₂⟩
    have hx12 : x₁ = x₂ := by
      have h1 := congrArg (P'.toBase.base) hx₂
      rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hmarks'_base r₂, hmarks'_base r₁] at h1
      exact h1.symm
    subst hx12
    obtain ⟨v₀, rfl⟩ := i'.surjective x₁
    have h0eq : marks₀ r₁ v₀ = marks₀ r₂ v₀ :=
      smcf_section_eq_pullback P'.toBase (marks' r₁) (marks' r₂) (hmarks'_base r₁) (hmarks'_base r₂)
        i' v₀ hx₂.symm
    obtain ⟨𝒲₀, h𝒲₀⟩ := E₀.etaleLocally
    have : Scheme.JointlySurjective Scheme.etalePrecoverage :=
      Scheme.instJointlySurjectivePrecoverage (P := @Etale)
    obtain ⟨β, w₀, hw₀⟩ := Scheme.Cover.exists_eq 𝒲₀ v₀
    obtain ⟨Q₀, eQ₀, heQ₀_base, heQ₀_mark⟩ := h𝒲₀ β
    let fβ : 𝒲₀.X β ⟶ V₀ := 𝒲₀.f β
    have hpb_P₀ : IsPullback (yoneda.map (Limits.pullback.fst P₀.toBase fβ) ≫ eP₀E₀.hom)
        (yoneda.map (Limits.pullback.snd P₀.toBase fβ)) E₀.space.hom.hom (yoneda.map fβ) := by
      have h1 := (IsPullback.of_hasPullback P₀.toBase fβ).map yoneda
      have h2 : IsPullback eP₀E₀.hom (yoneda.map P₀.toBase) E₀.space.hom.hom
          (𝟙 (AlgSpace.ofScheme.obj V₀).obj) :=
        smcf_isPullback_of_iso_id eP₀E₀.hom (yoneda.map P₀.toBase) E₀.space.hom.hom heP₀E₀_base
      have h12 := h1.paste_horiz h2
      erw [Category.comp_id] at h12
      exact h12
    have hpb_Q₀ : IsPullback (eQ₀.inv ≫ pullback.fst E₀.space.hom.hom (yoneda.map fβ))
        (yoneda.map Q₀.toBase) E₀.space.hom.hom (yoneda.map fβ) := by
      have h1 : IsPullback eQ₀.inv (yoneda.map Q₀.toBase)
          (pullback.snd E₀.space.hom.hom (yoneda.map fβ))
          (𝟙 (AlgSpace.ofScheme.obj (𝒲₀.X β)).obj) :=
        smcf_isPullback_of_iso_id eQ₀.inv (yoneda.map Q₀.toBase)
          (pullback.snd E₀.space.hom.hom (yoneda.map fβ))
          ((Iso.inv_comp_eq eQ₀).2 heQ₀_base.symm)
      have h2 := IsPullback.of_hasPullback E₀.space.hom.hom (yoneda.map fβ)
      have h12 := h1.paste_horiz h2
      erw [Category.id_comp] at h12
      exact h12
    let ψ₀ : Limits.pullback P₀.toBase fβ ≅ Q₀.total :=
      yoneda.preimageIso (hpb_P₀.isoIsPullback _ _ hpb_Q₀)
    let liftβ (r : Fin (n + m)) : 𝒲₀.X β ⟶ Limits.pullback P₀.toBase fβ :=
      Limits.pullback.lift (fβ ≫ marks₀ r) (𝟙 (𝒲₀.X β))
        (by rw [Category.assoc]; erw [Limits.pullback.lift_snd]; simp)
    have hψ₀_mark : ∀ r : Fin (n + m), liftβ r ≫ ψ₀.hom = Q₀.marking r := by
      intro r
      apply Functor.map_injective yoneda
      apply hpb_Q₀.hom_ext
      · rw [yoneda.map_comp, Category.assoc]
        change yoneda.map (liftβ r) ≫ yoneda.map (yoneda.preimage _) ≫ _ = _
        erw [yoneda.map_preimage, hpb_P₀.isoIsPullback_hom_fst _ _ hpb_Q₀,
          ← Category.assoc (yoneda.map (liftβ r)), ← yoneda.map_comp,
          Limits.pullback.lift_fst, yoneda.map_comp,
          Category.assoc, heP₀E₀_mark r, heQ₀_mark r]
      · rw [yoneda.map_comp, Category.assoc]
        change yoneda.map (liftβ r) ≫ yoneda.map (yoneda.preimage _) ≫ _ = _
        erw [yoneda.map_preimage, hpb_P₀.isoIsPullback_hom_snd _ _ hpb_Q₀,
          ← yoneda.map_comp, Limits.pullback.lift_snd, yoneda.map_id, ← yoneda.map_comp,
          Q₀.marking_comp_toBase, yoneda.map_id]
    have hβeq : liftβ r₁ w₀ = liftβ r₂ w₀ :=
      smcf_section_eq_pullback P₀.toBase (marks₀ r₁) (marks₀ r₂)
        (Limits.pullback.lift_snd _ _ _) (Limits.pullback.lift_snd _ _ _) fβ w₀ (by rw [hw₀]; exact h0eq)
    have hQ₀eq : Q₀.marking r₁ w₀ = Q₀.marking r₂ w₀ := by
      rw [← hψ₀_mark r₁, ← hψ₀_mark r₂, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hβeq]
    exact Q₀.marking_apply_ne hne w₀ hQ₀eq
  let Q' : PointedPrestableFamily V' (n + m) :=
    { total := P'.total
      toBase := P'.toBase
      prestableFamily := P'.prestableFamily
      marking := marks'
      marking_comp_toBase := hmarks'_base
      pairwise_disjoint_range := hmarks'_disj
      range_marking_subset_smoothLocus := hmarks'_sm }
  have hQ'_st : PrestableMap.IsStableMap (q := 𝟙 V') ⟨Q', Q'.toBase, Category.comp_id _⟩ := by
    refine smcf_isStable_of_surjective_pullback Q' i' ?_
    have hpb_id : IsPullback (pullback.fst E₀.space.hom.hom (yoneda.map (𝟙 V₀)))
        (pullback.snd E₀.space.hom.hom (yoneda.map (𝟙 V₀))) E₀.space.hom.hom (yoneda.map (𝟙 V₀)) :=
      IsPullback.of_hasPullback _ _
    have hpb_Q' : IsPullback eP₀E₀.hom (yoneda.map (Q'.pullback i').toBase)
        E₀.space.hom.hom (yoneda.map (𝟙 V₀)) :=
      smcf_isPullback_of_iso_id eP₀E₀.hom (yoneda.map (Q'.pullback i').toBase)
        E₀.space.hom.hom heP₀E₀_base
    let eQ'₀ : (E₀.pullback (𝟙 V₀)).space.left.obj ≅ yoneda.obj (Q'.pullback i').total :=
      hpb_id.isoIsPullback _ _ hpb_Q'
    exact smcf_isStable_of_pullbackIso hE₀_st (𝟙 V₀) (Q'.pullback i') eQ'₀
      (hpb_id.isoIsPullback_hom_snd _ _ hpb_Q')
      (fun r => by
        have hinv : eQ'₀.inv ≫ pullback.fst E₀.space.hom.hom (yoneda.map (𝟙 V₀)) = eP₀E₀.hom :=
          hpb_Q'.isoIsPullback_hom_fst _ _ hpb_id
        erw [hinv, yoneda.map_id, Category.id_comp]
        exact heP₀E₀_mark r)
  let vV' : (Over.post yoneda).obj (Over.mk fV') ⟶ power :=
    Over.homMk (U := (Over.post yoneda).obj (Over.mk fV')) (V := power) (yoneda.map p₁' ≫ v)
      (by
        change (yoneda.map p₁' ≫ v) ≫ power.hom = yoneda.map (p₁' ≫ f')
        erw [Category.assoc, ← hf', ← yoneda.map_comp])
  refine (hImageIff (Over.mk fV') vV').mpr ?_
  let E' : MarkedCurveFamily V' (n + m) := MarkedCurveFamily.ofPointed Q'
  have hCV'_pb : IsPullback
      (pullback.fst C.space.hom.hom (AlgSpace.ofScheme.map fV').hom)
      (pullback.snd C.space.hom.hom (AlgSpace.ofScheme.map fV').hom)
      C.space.hom.hom (yoneda.map fV') :=
    IsPullback.of_hasPullback _ _
  let e'Obj : yoneda.obj Q'.total ≅
      pullback C.space.hom.hom (AlgSpace.ofScheme.map fV').hom :=
    haP'_pb.isoIsPullback _ _ hCV'_pb
  let e' : E'.space ≅ (C.pullback fV').space :=
    Over.isoMk
      { hom := InducedCategory.Hom.mk e'Obj.hom
        inv := InducedCategory.Hom.mk e'Obj.inv
        hom_inv_id := by ext1; exact e'Obj.hom_inv_id
        inv_hom_id := by ext1; exact e'Obj.inv_hom_id }
      (by ext1; exact haP'_pb.isoIsPullback_hom_snd _ _ hCV'_pb)
  refine ⟨E', e', smcf_ofPointed_isStable Q' hQ'_st, fun r => ?_, fun r => ?_⟩
  · ext1
    apply pullback.hom_ext
    · change (yoneda.map (marks' (Fin.castAdd m r)) ≫ e'Obj.hom) ≫
        pullback.fst C.space.hom.hom (AlgSpace.ofScheme.map fV').hom = _
      dsimp only [e'Obj]
      erw [Category.assoc, haP'_pb.isoIsPullback_hom_fst _ _ hCV'_pb]
      dsimp only [marks', aP']
      erw [Fin.addCases_left, ← Category.assoc, ← yoneda.map_comp,
        PointedPrestableFamily.pullback_marking_fst, yoneda.map_comp, Category.assoc,
        hm_of idx r, ← Category.assoc, ← yoneda.map_comp, ← hfV']
      exact (pullback.lift_fst _ _ _).symm
    · change (yoneda.map (marks' (Fin.castAdd m r)) ≫ e'Obj.hom) ≫
        pullback.snd C.space.hom.hom (AlgSpace.ofScheme.map fV').hom = _
      dsimp only [e'Obj]
      erw [Category.assoc, haP'_pb.isoIsPullback_hom_snd _ _ hCV'_pb, ← yoneda.map_comp,
        hmarks'_base, yoneda.map_id]
      exact (pullback.lift_snd _ _ _).symm
  · change (yoneda.map (marks' (Fin.natAdd n r)) ≫ e'Obj.hom) ≫
      pullback.fst C.space.hom.hom (AlgSpace.ofScheme.map fV').hom = _
    dsimp only [e'Obj]
    erw [Category.assoc, haP'_pb.isoIsPullback_hom_fst _ _ hCV'_pb]
    dsimp only [marks']
    rw [Fin.addCases_right, hs_a r]
    rfl

/-- One-chart form of `stableMarkingConfigurationFibres`: the fibres of a single
marking chart are open configuration spaces. -/
@[blueprint "stable_marking_configuration_fibres_single"]
theorem stableMarkingConfigurationFibres_single (S : Scheme.{u}) (n : ℕ) :
    let F := prestableCurveStack n S
    ∀ (hG : ∀ T : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨T⟩))
      (hS : F.IsStack (Scheme.fppfTopology.over S)),
      let B := StackOver.ofSlice F hG hS
      ∀ (m : ℕ), 3 ≤ n + m → ∀ (M : Over S)
        (q : StackInGroupoids.Hom (schemeStack M.left) B.X),
        (LocallyOfFinitePresentation M.hom ∧
          homOfStrongTrans (q.vcomp B.toBase) = yoneda.map M.hom ∧
          ∃ U : universalStableMarkedCurve M (n + m),
            let D := (markedCurveFamilies n).obj ⟨op M.left⟩
            let z := (q.app ⟨op M.left⟩).toFunctor.obj
              (show ULift.{u + 1} (Discrete (M.left ⟶ M.left)) from ⟨⟨𝟙 _⟩⟩)
            let z' : F.obj ⟨op (Over.mk (SliceExtension.g z))⟩ :=
              (SliceExtension.base_eq z).symm ▸ z.1.fiber
            let C := ((ShrinkHoms.inverse D).obj z').obj.of
            ∃ e : yoneda.obj U.family.obj.of.obj.curve.total ≅ C.space.left.obj,
              e.hom ≫ C.space.hom.hom = yoneda.map U.family.obj.of.obj.curve.toBase ∧
              ∀ i : Fin n,
                yoneda.map (U.family.obj.of.obj.curve.marking (Fin.castAdd m i)) ≫ e.hom =
                  (C.marking i).hom) →
        ∀ (T : Over S) (x : (markedCurveStack n).obj ⟨op T.left⟩),
          let D := (markedCurveFamilies n).obj ⟨op T.left⟩
          let C := ((ShrinkHoms.inverse D).obj x).obj.of
          ∃ t : StackInGroupoids.Hom (schemeStack T.left) B.X,
            Nonempty ((t.app ⟨op T.left⟩).toFunctor.obj ⟨⟨𝟙 _⟩⟩ ≅
              SliceExtension.mk (F := F) T.hom x) ∧
            ∃ R : SpaceRep q t,
              HoldsViaSome (@SmoothOfRelativeDimension m) R.toBase ∧
              HoldsViaSome @LocallyOfFinitePresentation R.toBase ∧
              ∃ (H : SchemePresheaf.{u}) (j : H ⟶ C.space.left.obj),
                IsAlgebraicSpace H ∧ (@IsOpenImmersion).presheaf j ∧
                (∃ 𝒰 : Scheme.Cover.{u} Scheme.etalePrecoverage T.left, ∀ i : 𝒰.I₀,
                  ∃ (P : PointedPrestableFamily (𝒰.X i) n)
                    (a : yoneda.obj P.total ⟶ C.space.left.obj)
                    (b : yoneda.obj (↑P.toBase.smoothLocus : Scheme.{u}) ⟶ H),
                    IsPullback a (yoneda.map P.toBase) C.space.hom.hom (yoneda.map (𝒰.f i)) ∧
                    IsPullback b (yoneda.map P.toBase.smoothLocus.ι) j a) ∧
                -- The empty product in the slice is the test scheme itself.
                let smoothCurve := Over.mk (j ≫ C.space.hom.hom)
                let factors := fun _ : Fin m => smoothCurve
                let power := ∏ᶜ factors
                ∃ k : R.space ⟶ power.left,
                  k ≫ power.hom = R.toBase ∧ (@IsOpenImmersion).presheaf k ∧
                  ∀ (V : Over T.left) (v : (Over.post yoneda).obj V ⟶ power),
                    (∃ z : yoneda.obj V.left ⟶ R.space, z ≫ k = v.left) ↔
                    -- A pointed prestable extension supplies disjoint smooth markings.
                    let C' := C.pullback V.hom
                    ∃ (E : MarkedCurveFamily V.left (n + m)) (e : E.space ≅ C'.space),
                      E.IsStable ∧
                      (∀ i : Fin n,
                        E.marking (Fin.castAdd m i) ≫ e.hom.left = C'.marking i) ∧
                      ∀ i : Fin m,
                        (E.marking (Fin.natAdd n i) ≫ e.hom.left).hom ≫
                          pullback.fst C.space.hom.hom (AlgSpace.ofScheme.map V.hom).hom =
                            v.left ≫ (Pi.π factors i).left ≫ j := by
  classical
  intro F hG hS B m hm M q hM T x D C
  obtain ⟨hMlfp, hqBase, U, eU_id, heU_base, heU_mark⟩ := hM
  let P_U : PointedPrestableFamily M.left (n + m) := U.family.obj.of.obj.curve
  let P_Un : PointedPrestableFamily M.left n := P_U.reindex (Fin.castAddEmb m)
  let C_U : MarkedCurveFamily M.left n := MarkedCurveFamily.ofPointed P_Un
  let D_M := (markedCurveFamilies n).obj ⟨op M.left⟩
  let zM := (q.app ⟨op M.left⟩).toFunctor.obj
    (show ULift.{u + 1} (Discrete (M.left ⟶ M.left)) from ⟨⟨𝟙 _⟩⟩)
  let zM' : F.obj ⟨op (Over.mk (SliceExtension.g zM))⟩ :=
    (SliceExtension.base_eq zM).symm ▸ zM.1.fiber
  let C_M : MarkedCurveFamily M.left n := ((ShrinkHoms.inverse D_M).obj zM').obj.of
  let eMCF_UM : C_U ≅ C_M :=
    { hom := MarkedCurveFamily.homMk eU_id.hom heU_base heU_mark
      inv := MarkedCurveFamily.homMk eU_id.inv
        ((Iso.inv_comp_eq eU_id).2 heU_base.symm)
        (fun i => (Iso.comp_inv_eq eU_id).2 (heU_mark i).symm)
      hom_inv_id := MarkedCurveFamily.hom_ext eU_id.hom_inv_id
      inv_hom_id := MarkedCurveFamily.hom_ext eU_id.inv_hom_id }
  obtain ⟨t, ht_id, R, hR_lfp, toSrc, hBaseEq, toIso, hToIso_nat, hToIso_bijective⟩ :=
    prestableChartFiberSpaceRep S n hG hS M q hMlfp hqBase T x
  obtain ⟨H, j, hH_alg, hj_open, ⟨𝒰, h𝒰⟩, hPowerAll⟩ := markedCurveSmoothLocus C
  let P_of (i : 𝒰.I₀) : PointedPrestableFamily (𝒰.X i) n := (h𝒰 i).choose
  let a_of (i : 𝒰.I₀) : yoneda.obj (P_of i).total ⟶ C.space.left.obj :=
    (h𝒰 i).choose_spec.choose
  let b_of (i : 𝒰.I₀) : yoneda.obj (↑(P_of i).toBase.smoothLocus : Scheme.{u}) ⟶ H :=
    (h𝒰 i).choose_spec.choose_spec.choose
  have ha_pb (i : 𝒰.I₀) :
      IsPullback (a_of i) (yoneda.map (P_of i).toBase) C.space.hom.hom (yoneda.map (𝒰.f i)) :=
    (h𝒰 i).choose_spec.choose_spec.choose_spec.1
  have hb_pb (i : 𝒰.I₀) :
      IsPullback (b_of i) (yoneda.map (P_of i).toBase.smoothLocus.ι) j (a_of i) :=
    (h𝒰 i).choose_spec.choose_spec.choose_spec.2.1
  have hm_of (i : 𝒰.I₀) (r : Fin n) :
      yoneda.map ((P_of i).marking r) ≫ a_of i = yoneda.map (𝒰.f i) ≫ (C.marking r).hom :=
    (h𝒰 i).choose_spec.choose_spec.choose_spec.2.2 r
  let smoothCurve := Over.mk (j ≫ C.space.hom.hom)
  let factors := fun _ : Fin m => smoothCurve
  let power := ∏ᶜ factors
  obtain ⟨hPower_alg, ⟨E_tot, U_tot, q_tot, u_tot, aTot, hq_lft, hu_et, hu_surj, haTot_atlas,
    haTot_pb⟩, hOpenPower⟩ := hPowerAll m
  obtain ⟨k, hk_base, hk_π⟩ :=
    smcf_build_k U C_M eMCF_UM C toSrc R.toBase toIso hToIso_nat
      H j hH_alg hj_open 𝒰 P_of a_of b_of ha_pb hb_pb
  have : Mono k :=
    smcf_mono_k U C_M eMCF_UM C toSrc R.toBase hBaseEq toIso hToIso_bijective H j k hk_base hk_π
  have hImageIff : ∀ (V : Over T.left) (v : (Over.post yoneda).obj V ⟶ power),
      (∃ z : yoneda.obj V.left ⟶ R.space, z ≫ k = v.left) ↔
      let C' := C.pullback V.hom
      ∃ (E : MarkedCurveFamily V.left (n + m)) (e : E.space ≅ C'.space),
        E.IsStable ∧
        (∀ i : Fin n, E.marking (Fin.castAdd m i) ≫ e.hom.left = C'.marking i) ∧
        ∀ i : Fin m,
          (E.marking (Fin.natAdd n i) ≫ e.hom.left).hom ≫
            pullback.fst C.space.hom.hom (AlgSpace.ofScheme.map V.hom).hom =
              v.left ≫ (Pi.π factors i).left ≫ j :=
    fun V v =>
      ⟨smcf_image_mp U C_M eMCF_UM C toSrc R.toBase hBaseEq toIso H j k hk_base hk_π V v,
       smcf_image_mpr U C_M eMCF_UM x R.isAlgebraicSpace toSrc R.toBase toIso hToIso_bijective
         H j hj_open hPower_alg k hk_base hk_π V v⟩
  have hLift : ∀ {T₀ T' : Scheme.{u}} [IsAffine T'] (i : T₀ ⟶ T') [IsFirstOrderThickening i]
      (v : yoneda.obj T' ⟶ power.left),
      (∃ g : yoneda.obj T₀ ⟶ R.space, g ≫ k = yoneda.map i ≫ v) →
      ∃ l : yoneda.obj T' ⟶ R.space, l ≫ k = v :=
    fun i _ v => smcf_thickening_lift C H j 𝒰 P_of a_of b_of ha_pb hb_pb hm_of
      R.isAlgebraicSpace hPower_alg k hImageIff i v
  have : LocallyOfFiniteType q_tot := hq_lft
  have : Etale u_tot := hu_et
  have : Surjective u_tot := hu_surj
  have hk_open : (@IsOpenImmersion).presheaf k :=
    presheafOpenImmersion_of_lfp_formallyEtale_mono power.hom hPower_alg R.isAlgebraicSpace
      q_tot u_tot aTot haTot_atlas haTot_pb k (hk_base.symm ▸ hR_lfp) hLift
  obtain ⟨_, hSm, hLfp'⟩ := hOpenPower R.space k hk_open
  exact ⟨t, ht_id, R, hk_base ▸ hSm, hk_base ▸ hLfp', H, j, hH_alg, hj_open,
    ⟨𝒰, fun i => ⟨P_of i, a_of i, b_of i, ha_pb i, hb_pb i⟩⟩,
    k, hk_base, hk_open, hImageIff⟩

/-- The fibres of the marking charts are open configuration spaces. -/
@[blueprint "stable_marking_configuration_fibres"]
theorem stableMarkingConfigurationFibres (S : Scheme.{u}) (n : ℕ) :
    let F := prestableCurveStack n S
    let I := {m : ℕ // 3 ≤ n + m}
    ∀ (hG : ∀ T : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨T⟩))
      (hS : F.IsStack (Scheme.fppfTopology.over S)),
      let B := StackOver.ofSlice F hG hS
      ∀ (M : I → Over S)
        (q : ∀ m, StackInGroupoids.Hom (schemeStack (M m).left) B.X),
        (∀ m, LocallyOfFinitePresentation (M m).hom ∧
          homOfStrongTrans ((q m).vcomp B.toBase) = yoneda.map (M m).hom ∧
          ∃ U : universalStableMarkedCurve (M m) (n + m.val),
            let D := (markedCurveFamilies n).obj ⟨op (M m).left⟩
            let z := ((q m).app ⟨op (M m).left⟩).toFunctor.obj
              (show ULift.{u + 1} (Discrete ((M m).left ⟶ (M m).left)) from ⟨⟨𝟙 _⟩⟩)
            let z' : F.obj ⟨op (Over.mk (SliceExtension.g z))⟩ :=
              (SliceExtension.base_eq z).symm ▸ z.1.fiber
            let C := ((ShrinkHoms.inverse D).obj z').obj.of
            ∃ e : yoneda.obj U.family.obj.of.obj.curve.total ≅ C.space.left.obj,
              e.hom ≫ C.space.hom.hom = yoneda.map U.family.obj.of.obj.curve.toBase ∧
              ∀ i : Fin n,
                yoneda.map (U.family.obj.of.obj.curve.marking (Fin.castAdd m.val i)) ≫ e.hom =
                  (C.marking i).hom) →
        (∀ (m : I) (T : Over S) (x : (markedCurveStack n).obj ⟨op T.left⟩),
          let D := (markedCurveFamilies n).obj ⟨op T.left⟩
          let C := ((ShrinkHoms.inverse D).obj x).obj.of
          ∃ t : StackInGroupoids.Hom (schemeStack T.left) B.X,
            Nonempty ((t.app ⟨op T.left⟩).toFunctor.obj ⟨⟨𝟙 _⟩⟩ ≅
              SliceExtension.mk (F := F) T.hom x) ∧
            ∃ R : SpaceRep (q m) t,
              HoldsViaSome (@SmoothOfRelativeDimension m.val) R.toBase ∧
              HoldsViaSome @LocallyOfFinitePresentation R.toBase ∧
              ∃ (H : SchemePresheaf.{u}) (j : H ⟶ C.space.left.obj),
                IsAlgebraicSpace H ∧ (@IsOpenImmersion).presheaf j ∧
                (∃ 𝒰 : Scheme.Cover.{u} Scheme.etalePrecoverage T.left, ∀ i : 𝒰.I₀,
                  ∃ (P : PointedPrestableFamily (𝒰.X i) n)
                    (a : yoneda.obj P.total ⟶ C.space.left.obj)
                    (b : yoneda.obj (↑P.toBase.smoothLocus : Scheme.{u}) ⟶ H),
                    IsPullback a (yoneda.map P.toBase) C.space.hom.hom (yoneda.map (𝒰.f i)) ∧
                    IsPullback b (yoneda.map P.toBase.smoothLocus.ι) j a) ∧
                -- The empty product in the slice is the test scheme itself.
                let smoothCurve := Over.mk (j ≫ C.space.hom.hom)
                let factors := fun _ : Fin m.val => smoothCurve
                let power := ∏ᶜ factors
                ∃ k : R.space ⟶ power.left,
                  k ≫ power.hom = R.toBase ∧ (@IsOpenImmersion).presheaf k ∧
                  ∀ (V : Over T.left) (v : (Over.post yoneda).obj V ⟶ power),
                    (∃ z : yoneda.obj V.left ⟶ R.space, z ≫ k = v.left) ↔
                    -- A pointed prestable extension supplies disjoint smooth markings.
                    let C' := C.pullback V.hom
                    ∃ (E : MarkedCurveFamily V.left (n + m.val)) (e : E.space ≅ C'.space),
                      E.IsStable ∧
                      (∀ i : Fin n,
                        E.marking (Fin.castAdd m.val i) ≫ e.hom.left = C'.marking i) ∧
                      ∀ i : Fin m.val,
                        (E.marking (Fin.natAdd n i) ≫ e.hom.left).hom ≫
                          pullback.fst C.space.hom.hom (AlgSpace.ofScheme.map V.hom).hom =
                            v.left ≫ (Pi.π factors i).left ≫ j) := by
  classical
  intro F I hG hS B M q hM m T x D C
  exact stableMarkingConfigurationFibres_single S n hG hS m.val m.property (M m) (q m) (hM m) T x

end HodgeAtoms.Stack
