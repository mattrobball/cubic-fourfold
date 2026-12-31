module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.linearized_coherent_sheaf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism_public.BirationalCobordism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.orbit_limits
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points
public import TauCeti.AlgebraicGeometry.LineBundle.RelativelyAmple
public import Mathlib.AlgebraicGeometry.Birational.Birational
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Basic.Complex.Basic
import Mathlib.AlgebraicGeometry.Noetherian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.invertible_sheaf_stacks_is_invertible
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactification_exists.equivariant_embedding
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactification_exists.stacks_relatively_ample
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactification_exists.two_ends_limits
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactification_exists.two_ends_endpoint_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactification_exists.two_ends_iso

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

local notation "𝐒" => Spec (CommRingCat.of ℂ)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))
local notation "𝐀" => Scheme.asOver (Spec (CommRingCat.of (Polynomial ℂ))) 𝐒

/-- The complement of the two ends in a smooth proper two-ended model, with a birational cobordism
on it cut out by the two contracted pieces, has compactified-cobordism data. -/
theorem exists_compactifiedCobordismNodeData
    {Z : Scheme} (z : Z ⟶ 𝐒) [AlgebraicGeometry.IsIntegral Z] [IsProper z] [Smooth z]
    [ModObj 𝐆 (Over.mk z)]
    (heff : ∀ u : ℂˣ, (ClosedPointAction.translation z u).hom = 𝟙 (Over.mk z) → u = 1)
    (O : Z.Opens) [AlgebraicGeometry.IsIntegral O.toScheme] [QuasiCompact (O.ι ≫ z)]
    (normalO : ∀ x : O.toScheme, IsIntegrallyClosed (O.toScheme.presheaf.stalk x))
    [ModObj 𝐆 (Over.mk (O.ι ≫ z))]
    [IsModHom 𝐆 (Over.homMk (U := Over.mk (O.ι ≫ z)) (V := Over.mk z) O.ι rfl)]
    {X₁ X₂ : Scheme} (x₁ : X₁ ⟶ 𝐒) (x₂ : X₂ ⟶ 𝐒)
    [AlgebraicGeometry.IsIntegral X₁] [IsProper x₁] [AlgebraicGeometry.IsIntegral X₂] [IsProper x₂]
    (φ : X₁.PartialIso X₂) (hφ : φ.IsOver x₁ x₂) (f : X₁ ⟶ X₂) (hf_over : f ≫ x₂ = x₁)
    (hf_rational : f.toRationalMap = φ.toRationalMap)
    (B : BirationalCobordism (O.ι ≫ z) normalO x₁ x₂ φ hφ)
    {L0 L1 : Over 𝐒} [ModObj 𝐆 L0] [ModObj 𝐆 L1]
    (k0 : L0 ⟶ Over.mk z) (k1 : L1 ⟶ Over.mk z) [IsModHom 𝐆 k0] [IsModHom 𝐆 k1]
    [IsOpenImmersion k0.left] [IsOpenImmersion k1.left]
    (p0 : L0 ⟶ Over.mk x₁) (p1 : L1 ⟶ Over.mk x₂) (s0 : Over.mk x₁ ⟶ L0) (s1 : Over.mk x₂ ⟶ L1)
    (hfix0 : (𝐆 ◁ s0) ≫ γ[𝐆, L0] = snd 𝐆 (Over.mk x₁) ≫ s0)
    (hfix1 : (𝐆 ◁ s1) ≫ γ[𝐆, L1] = snd 𝐆 (Over.mk x₂) ≫ s1)
    (hsp0 : s0 ≫ p0 = 𝟙 _) (hsp1 : s1 ≫ p1 = 𝟙 _)
    (hcl0 : IsClosedImmersion (s0 ≫ k0).left) (hcl1 : IsClosedImmersion (s1 ≫ k1).left)
    (c0 : 𝐀 ⊗ L0 ⟶ L0) (c1 : 𝐀 ⊗ L1 ⟶ L1)
    (hc0 : (OrbitLimits.construction (O.ι ≫ z) normalO).val.1 false ▷ L0 ≫ c0 = γ[𝐆, L0])
    (hc1 : (OrbitLimits.construction (O.ι ≫ z) normalO).val.1 true ▷ L1 ≫ c1 = γ[𝐆, L1])
    (h0c0 : ((λ_ L0).inv ≫ (OrbitLimits.construction (O.ι ≫ z) normalO).val.2.1 ▷ L0) ≫ c0 =
      p0 ≫ s0)
    (h0c1 : ((λ_ L1).inv ≫ (OrbitLimits.construction (O.ι ≫ z) normalO).val.2.1 ▷ L1) ≫ c1 =
      p1 ≫ s1)
    (hO : ∀ t : Z, t ∈ O ↔
      t ∉ Set.range (s0 ≫ k0).left ∧ t ∉ Set.range (s1 ≫ k1).left)
    (hdis01 : Disjoint (Set.range k0.left) (Set.range (s1 ≫ k1).left))
    (π₂ : Over.mk z ⟶ Over.mk x₂)
    (hπ₂inv : γ[𝐆, Over.mk z] ≫ π₂ = snd 𝐆 (Over.mk z) ≫ π₂)
    (hπ0 : k0.left ≫ π₂.left = p0.left ≫ f) (hπ1 : k1.left ≫ π₂.left = p1.left)
    (M : InvertibleSheaf Z) (hM : (LineBundleClass.mk M).IsRelativelyAmple π₂.left)
    (lin : CoherentLinearizationGeneral (G := 𝐆) z M.obj)
    (hsrc : B.sourceOpen = O.ι ⁻¹ᵁ k0.left.opensRange)
    (htgt : B.targetOpen = O.ι ⁻¹ᵁ k1.left.opensRange)
    (hminus : ∀ {T : Scheme} (a : T ⟶ B.sourceOpen.toScheme) (b : T ⟶ L0.left),
      a ≫ B.sourceOpen.ι ≫ O.ι = b ≫ k0.left → a ≫ B.piMinus.left ≫ B.kappa1.hom = b ≫ p0.left)
    (hplus : ∀ {T : Scheme} (a : T ⟶ B.targetOpen.toScheme) (b : T ⟶ L1.left),
      a ≫ B.targetOpen.ι ≫ O.ι = b ≫ k1.left → a ≫ B.piPlus.left ≫ B.kappa2.hom = b ≫ p1.left) :
    Nonempty (CompactifiedCobordismNodeData (O.ι ≫ z) normalO x₁ x₂ φ hφ B) := by
  have : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian z
  have : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace z
  have : AlgebraicGeometry.IsNoetherian Z := {}
  have : QuasiCompact O.ι := inferInstance
  have hOrange : Set.range O.ι = (O : Set Z) := Scheme.Opens.range_ι O
  have hsub0 : Set.range (s0 ≫ k0).left ⊆ Set.range k0.left := by
    rintro _ ⟨a, rfl⟩
    exact ⟨s0.left a, rfl⟩
  have hsub1 : Set.range (s1 ≫ k1).left ⊆ Set.range k1.left := by
    rintro _ ⟨a, rfl⟩
    exact ⟨s1.left a, rfl⟩
  have hfixed : ∀ {X L : Over 𝐒} [ModObj 𝐆 L] (s : X ⟶ L) (k : L ⟶ Over.mk z) [IsModHom 𝐆 k],
      (𝐆 ◁ s) ≫ γ[𝐆, L] = snd 𝐆 X ≫ s →
        (𝐆 ◁ (s ≫ k)) ≫ γ[𝐆, Over.mk z] = snd 𝐆 X ≫ s ≫ k := by
    intro X L _ s k _ hs
    have hk : γ[𝐆, L] ≫ k = (𝐆 ◁ k) ≫ γ[𝐆, Over.mk z] := IsModHom.smul_hom
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, ← hk, reassoc_of% hs]
  have he0π : (s0 ≫ k0).left ≫ π₂.left = f := by
    have h : s0.left ≫ p0.left = 𝟙 X₁ := congrArg CommaMorphism.left hsp0
    change (s0.left ≫ k0.left) ≫ π₂.left = f
    rw [Category.assoc, hπ0, reassoc_of% h]
    exact Category.id_comp f
  have he1π : (s1 ≫ k1).left ≫ π₂.left = 𝟙 X₂ := by
    have h : s1.left ≫ p1.left = 𝟙 X₂ := congrArg CommaMorphism.left hsp1
    change (s1.left ≫ k1.left) ≫ π₂.left = 𝟙 X₂
    rw [Category.assoc, hπ1, h]
  -- the morphism to X₂ is proper
  have hπz : π₂.left ≫ x₂ = z := Over.w π₂
  have : IsProper π₂.left := by
    have : IsProper (π₂.left ≫ x₂) := by rw [hπz]; infer_instance
    exact IsProper.of_comp π₂.left x₂
  have : Stacks.Ample.IsInvertibleModule Z M.obj :=
    BlowupCoefficientRings.invertibleSheafStacksIsInvertible M
  have : Stacks.Ample.IsInvertibleModule (Over.mk z).left M.obj :=
    ‹Stacks.Ample.IsInvertibleModule Z M.obj›
  have hinv : (γ[𝐆, Over.mk z]).left ≫ π₂.left = (snd 𝐆 (Over.mk z)).left ≫ π₂.left :=
    congrArg CommaMorphism.left hπ₂inv
  obtain ⟨actX, E, hE, linE, actB, emb, h1, h2, h3, h4, h5, h6, h7, -, h9⟩ :=
    exists_equivariant_projective_embedding z x₂ π₂.left hπz hinv M
      (stacksIsRelativelyAmple_of_isRelativelyAmple π₂.left M hM) lin
  have hres : φ.source.ι ≫ f = φ.toPartialMap.hom :=
    source_ι_comp_eq_of_toRationalMap_eq x₁ x₂ φ hφ f hf_over hf_rational
  -- lifts of the two pieces of the cobordism
  have hr0 : Set.range (B.sourceOpen.ι ≫ O.ι) ⊆ Set.range k0.left := by
    rintro _ ⟨y, rfl⟩
    have h : B.sourceOpen.ι y ∈ O.ι ⁻¹ᵁ k0.left.opensRange := hsrc.le y.2
    exact h
  have hr1 : Set.range (B.targetOpen.ι ≫ O.ι) ⊆ Set.range k1.left := by
    rintro _ ⟨y, rfl⟩
    have h : B.targetOpen.ι y ∈ O.ι ⁻¹ᵁ k1.left.opensRange := htgt.le y.2
    exact h
  have hb0 := IsOpenImmersion.lift_fac k0.left _ hr0
  have hb1 := IsOpenImmersion.lift_fac k1.left _ hr1
  have hm0 := hminus (𝟙 _) (IsOpenImmersion.lift k0.left _ hr0)
    ((Category.id_comp _).trans hb0.symm)
  have hm1 := hplus (𝟙 _) (IsOpenImmersion.lift k1.left _ hr1)
    ((Category.id_comp _).trans hb1.symm)
  rw [Category.id_comp] at hm0 hm1
  -- limits of the orbits of closed points
  have hlimit : ∀ {X L : Over 𝐒} [ModObj 𝐆 L] (k : L ⟶ Over.mk z) [IsModHom 𝐆 k]
      [IsOpenImmersion k.left] (p : L ⟶ X) (s : X ⟶ L) (j : 𝐆 ⟶ 𝐀) (z0 : 𝟙_ (Over 𝐒) ⟶ 𝐀)
      (c : 𝐀 ⊗ L ⟶ L) (_ : j ▷ L ≫ c = γ[𝐆, L]) (_ : ((λ_ L).inv ≫ z0 ▷ L) ≫ c = p ≫ s)
      (x : closedPoints O.toScheme) (_ : O.ι x.val ∈ Set.range k.left) (y : L.left)
      (_ : k.left y = O.ι x.val),
      ∃ g : 𝐀 ⟶ Over.mk z,
        j ≫ g = ClosedPointAction.orbit (O.ι ≫ z) x ≫
          Over.homMk (U := Over.mk (O.ι ≫ z)) (V := Over.mk z) O.ι rfl ∧
        (z0 ≫ g).left (IsLocalRing.closedPoint ℂ) = (s ≫ k).left (p.left y) := by
    intro X L _ k _ _ p s j z0 c hc h0 x hx y hy
    obtain ⟨ζ, g, hζ, hj, hz⟩ := exists_orbit_extension_to_end (O.ι ≫ z)
      (Over.homMk (U := Over.mk (O.ι ≫ z)) (V := Over.mk z) O.ι rfl) k p s j z0 c hc h0 x hx
    have hζy : ζ.left (IsLocalRing.closedPoint ℂ) = y := by
      apply k.left.isOpenEmbedding.injective
      exact hζ.trans hy.symm
    refine ⟨g, hj, ?_⟩
    rw [hz]
    change (s ≫ k).left (p.left (ζ.left (IsLocalRing.closedPoint ℂ))) = _
    rw [hζy]
  let D : CompactifiedCobordism (O.ι ≫ z) normalO x₁ x₂ φ hφ B :=
    { compactification := TauCeti.Compactification.ofHom (f := O.ι ≫ z) O.ι z rfl
      isIntegralVbar := ‹AlgebraicGeometry.IsIntegral Z›
      smoothVbar := ‹Smooth z›
      actionVbar := ‹ModObj 𝐆 (Over.mk z)›
      actionVbar_effective := heff
      denseRange_compactification := by
        change DenseRange O.ι
        obtain ⟨a⟩ : Nonempty O.toScheme := inferInstance
        have hd : Dense (O : Set Z) := O.isOpen.dense ⟨_, a.2⟩
        rw [DenseRange, hOrange]
        exact hd
      equivariant_compactification :=
        ‹IsModHom 𝐆 (Over.homMk (U := Over.mk (O.ι ≫ z)) (V := Over.mk z) O.ι rfl)›
      endpoint₁ := s0 ≫ k0
      endpoint₂ := s1 ≫ k1
      endpoint₁_closedImmersion := hcl0
      endpoint₂_closedImmersion := hcl1
      endpoints_disjoint := hdis01.mono_left hsub0
      endpoint₁_boundary := by
        change Disjoint (Set.range (s0 ≫ k0).left) (Set.range O.ι)
        rw [Set.disjoint_left, hOrange]
        exact fun t ht htO => ((hO t).mp htO).1 ht
      endpoint₂_boundary := by
        change Disjoint (Set.range (s1 ≫ k1).left) (Set.range O.ι)
        rw [Set.disjoint_left, hOrange]
        exact fun t ht htO => ((hO t).mp htO).2 ht
      compactification_complement := by
        change Set.range O.ι = (Set.range (s0 ≫ k0).left ∪ Set.range (s1 ≫ k1).left)ᶜ
        rw [hOrange, Set.compl_union]
        ext t
        exact hO t
      endpoint₁_fixed := hfixed s0 k0 hfix0
      endpoint₂_fixed := hfixed s1 k1 hfix1
      sourceOpen_limit_endpoint₁ := by
        intro x hx
        have hx' : O.ι x.val ∈ Set.range k0.left := hsrc.le hx
        have hy : k0.left (IsOpenImmersion.lift k0.left _ hr0 ⟨x.val, hx⟩) = O.ι x.val :=
          congrArg (fun q : B.sourceOpen.toScheme ⟶ Z => q ⟨x.val, hx⟩) hb0
        obtain ⟨g, hg, hg0⟩ := hlimit k0 p0 s0 _ _ c0 hc0 h0c0 x hx' _ hy
        refine ⟨g, hg, hg0.trans ?_⟩
        exact congrArg (fun q : B.sourceOpen.toScheme ⟶ X₁ => (s0 ≫ k0).left (q ⟨x.val, hx⟩))
          hm0.symm
      targetOpen_limit_endpoint₂ := by
        intro x hx
        have hx' : O.ι x.val ∈ Set.range k1.left := htgt.le hx
        have hy : k1.left (IsOpenImmersion.lift k1.left _ hr1 ⟨x.val, hx⟩) = O.ι x.val :=
          congrArg (fun q : B.targetOpen.toScheme ⟶ Z => q ⟨x.val, hx⟩) hb1
        obtain ⟨g, hg, hg0⟩ := hlimit k1 p1 s1 _ _ c1 hc1 h0c1 x hx' _ hy
        refine ⟨g, hg, hg0.trans ?_⟩
        exact congrArg (fun q : B.targetOpen.toScheme ⟶ X₂ => (s1 ≫ k1).left (q ⟨x.val, hx⟩))
          hm1.symm
      actionX₂ := actX
      actionX₂_trivial := h1
      E := E
      isCoherentE := hE
      linearization := linE
      actionBundle := actB
      actionBundle_over_X₂ := h2
      actionBundle_linearization := h3
      projectiveEmbedding := emb
      projectiveEmbedding_closedImmersion := h4
      projectiveEmbedding_projective := h5
      projectiveEmbedding_equivariant := h6
      pi₂ := π₂
      pi₂_projective := h7
      pi₂_invariant := hπ₂inv
      projectiveEmbedding_over_X₂ := h9
      pi₂_endpoint₂ := he1π
      pi₂_endpoint₁_restricts := (congrArg (φ.source.ι ≫ ·) he0π).trans hres
      pi₂_endpoint₁ := (congrArg Scheme.Hom.toRationalMap he0π).trans hf_rational
      pi₂_sourceOpen := by
        change B.sourceOpen.ι ≫ O.ι ≫ π₂.left =
          B.piMinus.left ≫ B.kappa1.hom ≫ (s0 ≫ k0).left ≫ π₂.left
        rw [he0π, ← Category.assoc, ← hb0, Category.assoc, hπ0, ← Category.assoc, ← hm0,
          Category.assoc]
      pi₂_targetOpen := by
        change B.targetOpen.ι ≫ O.ι ≫ π₂.left = B.piPlus.left ≫ B.kappa2.hom
        rw [← Category.assoc, ← hb1, Category.assoc, hπ1, ← hm1] }
  obtain ⟨hD⟩ := exists_endpointLimitData (O.ι ≫ z) normalO x₁ x₂ φ hφ B D k0 k1
    (show IsModHom 𝐆 k0 from inferInstance) (show IsModHom 𝐆 k1 from inferInstance)
    p0 p1 s0 s1 rfl rfl c0 c1 hc0 hc1 h0c0 h0c1 hsrc htgt hminus hplus
  exact ⟨⟨D, hD⟩⟩

end HodgeAtoms
