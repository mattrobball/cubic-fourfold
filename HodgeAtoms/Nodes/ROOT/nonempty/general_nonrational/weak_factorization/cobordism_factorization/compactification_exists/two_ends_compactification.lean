module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.relative_git_chamber_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.linearized_coherent_sheaf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.marked_open_condition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism_public.respectsOpen
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.orbit_limits
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism_public.BirationalCobordism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points
public import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.affine_good_quotient
public import TauCeti.AlgebraicGeometry.LineBundle.RelativelyAmple
public import Mathlib.AlgebraicGeometry.Birational.Birational
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Basic.Complex.Basic
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactification_exists.cobordism_of_two_ends
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactification_exists.compactified_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactification_exists.orbit_limits_independent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactification_exists.two_ends_free
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactification_exists.weight_stabilizer

public section

open AlgebraicGeometry CategoryTheory
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

local notation "𝐒" => Spec (CommRingCat.of ℂ)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))
local notation "𝐀" => Scheme.asOver (Spec (CommRingCat.of (Polynomial ℂ))) 𝐒

/-- The compactified-cobordism data and the marked open over `U` for a birational cobordism cut
out by the two pieces of a two-ended model. -/
theorem exists_data_and_markedOpen_of_two_ends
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
      a ≫ B.targetOpen.ι ≫ O.ι = b ≫ k1.left → a ≫ B.piPlus.left ≫ B.kappa2.hom = b ≫ p1.left)
    (U : X₁.Opens)
    (hfree : letI := ClosedPointAction.action (O.ι ≫ z)
      ∀ y : closedPoints O.toScheme, O.ι y.val ∈ k0.left.opensRange →
        MulAction.stabilizer ℂˣ y = ⊥)
    (hover : ∀ u : X₁, u ∈ U → ∃ (a : L0.left) (b : L1.left),
      k0.left a = k1.left b ∧ p0.left a = u ∧ k0.left a ∈ O) :
    ∃ (_data : CompactifiedCobordismNodeData (O.ι ≫ z) normalO x₁ x₂ φ hφ B),
    let overlap :=
      (quotients (O.ι ≫ z) normalO).2.2.2
        B.sourceOpen B.targetOpen B.sourceOpen_nonempty B.targetOpen_nonempty
        B.sourceOpen_invariant B.targetOpen_invariant
        B.qminus B.qplus B.piMinus B.piPlus
        B.geometricMinus B.geometricPlus B.overlapOpenMinus B.overlapOpenPlus
        B.theta B.theta_compatible
    (@respectsOpen ℂ _ B.Qminus B.Qplus X₁ B.geometricMinus.1 B.geometricPlus.1 _ B.qminus x₁
        overlap.1 B.kappa1 B.kappa1_over U) ∧
      ∃ UB : (B.sourceOpen ⊓ B.targetOpen).toScheme.Opens,
        markedOpenCondition (O.ι ≫ z) normalO x₁ x₂ φ hφ B U UB := by
  obtain ⟨data⟩ := exists_compactifiedCobordismNodeData z heff O normalO x₁ x₂ φ hφ f hf_over
    hf_rational B k0 k1 p0 p1 s0 s1 hfix0 hfix1 hsp0 hsp1 hcl0 hcl1 c0 c1 hc0 hc1 h0c0 h0c1 hO
    hdis01 π₂ hπ₂inv hπ0 hπ1 M hM lin hsrc htgt hminus hplus
  exact ⟨data, exists_markedOpen_of_two_ends z O normalO x₁ x₂ φ hφ B U k0 k1 p0 hsrc htgt hminus
    hfree hover⟩

/-- A resolved two-ended model over `ℂ` gives a smooth birational cobordism with
compactified-cobordism data and a marked open over every open where the map is defined. -/
theorem exists_compactification_of_twoEnds
    {Z : Scheme} (z : Z ⟶ 𝐒) [AlgebraicGeometry.IsIntegral Z] [IsProper z] [Smooth z]
    (normal : ∀ x : Z, IsIntegrallyClosed (Z.presheaf.stalk x)) [ModObj 𝐆 (Over.mk z)]
    (O : Z.Opens) [AlgebraicGeometry.IsIntegral O.toScheme] [QuasiCompact (O.ι ≫ z)]
    (normalO : ∀ x : O.toScheme, IsIntegrallyClosed (O.toScheme.presheaf.stalk x))
    (X : Bool → Scheme) (x : ∀ e, X e ⟶ 𝐒) [hxi : ∀ e, AlgebraicGeometry.IsIntegral (X e)]
    [hxp : ∀ e, IsProper (x e)]
    (L : Bool → Over 𝐒) [actL : ∀ e, ModObj 𝐆 (L e)] (P : Bool → Scheme) (w : ∀ e, P e ⟶ 𝐒)
    [actP : ∀ e, ModObj 𝐆 (Over.mk (w e))]
    (k : ∀ e, L e ⟶ Over.mk z) [hkHom : ∀ e, IsModHom 𝐆 (k e)]
    [hkOpen : ∀ e, IsOpenImmersion (k e).left]
    (p : ∀ e, L e ⟶ Over.mk (x e)) [hpaff : ∀ e, IsAffineHom (p e).left]
    (hp : ∀ e, γ[𝐆, L e] ≫ p e = snd 𝐆 (L e) ≫ p e)
    (s : ∀ e, Over.mk (x e) ⟶ L e)
    (hsp : ∀ e, s e ≫ p e = 𝟙 (Over.mk (x e)))
    (hscl : ∀ e, IsClosedImmersion (s e ≫ k e).left)
    (hs : ∀ e, (𝐆 ◁ s e) ≫ γ[𝐆, L e] = snd 𝐆 (Over.mk (x e)) ≫ s e)
    (c : ∀ e, 𝐀 ⊗ L e ⟶ L e)
    (hc : ∀ e, (OrbitLimits.construction z normal).val.1 e ▷ L e ≫ c e = γ[𝐆, L e])
    (h0 : ∀ e, ((λ_ (L e)).inv ≫ (OrbitLimits.construction z normal).val.2.1 ▷ L e) ≫ c e =
      p e ≫ s e)
    (hO : ∀ t : Z, t ∈ O ↔ ∀ e, t ∉ Set.range (s e ≫ k e).left)
    (hdis : ∀ e e', e ≠ e' → Disjoint (Set.range (k e).left) (Set.range (s e' ≫ k e').left))
    (m : ∀ e, Over.mk (w e) ⟶ L e)
    [hmHom : ∀ e, IsModHom 𝐆 (m e)] [hmOpen : ∀ e, IsOpenImmersion (m e).left]
    (hm : ∀ e, Set.range (m e).left = (Set.range (s e).left)ᶜ)
    (hq0 : ∀ e, γ[𝐆, Over.mk (w e)] ≫ m e ≫ p e = snd 𝐆 (Over.mk (w e)) ≫ m e ≫ p e)
    (hgood : ∀ e, affineGoodQuotient 𝐆 (Over.mk (w e)) (Over.mk (x e)) inferInstance (m e ≫ p e)
      (hq0 e))
    (H : ∀ e (y : X e), ∃ (A : (X e).Opens) (h : Γ(P e, (m e ≫ p e).left ⁻¹ᵁ A))
      (hle : (snd 𝐆 (Over.mk (w e))).left ⁻¹ᵁ ((m e ≫ p e).left ⁻¹ᵁ A) ≤
        (γ[𝐆, Over.mk (w e)]).left ⁻¹ᵁ ((m e ≫ p e).left ⁻¹ᵁ A)), y ∈ A ∧ IsAffineOpen A ∧
      (m e ≫ p e).left ⁻¹ᵁ A ≤ (P e).basicOpen h ∧
      (γ[𝐆, Over.mk (w e)]).left.appLE ((m e ≫ p e).left ⁻¹ᵁ A)
          ((snd 𝐆 (Over.mk (w e))).left ⁻¹ᵁ ((m e ≫ p e).left ⁻¹ᵁ A)) hle h =
        (fst 𝐆 (Over.mk (w e))).left.appLE ⊤
            ((snd 𝐆 (Over.mk (w e))).left ⁻¹ᵁ ((m e ≫ p e).left ⁻¹ᵁ A)) le_top
            (rankOneTorusCharacterOnOpen (𝟙 𝐆.left) ⊤ 1) *
          (snd 𝐆 (Over.mk (w e))).left.appLE ((m e ≫ p e).left ⁻¹ᵁ A)
            ((snd 𝐆 (Over.mk (w e))).left ⁻¹ᵁ ((m e ≫ p e).left ⁻¹ᵁ A)) le_rfl h)
    (φ : (X false).PartialIso (X true)) (hφ : φ.IsOver (x false) (x true))
    (f : X false ⟶ X true) (hf_over : f ≫ x true = x false)
    (hf_rational : f.toRationalMap = φ.toRationalMap)
    (hcomp : ∀ {T : Scheme} (a : T ⟶ (L false).left) (b : T ⟶ (L true).left),
      a ≫ (k false).left = b ≫ (k true).left → a ≫ (p false).left ≫ f = b ≫ (p true).left)
    (π₂ : Over.mk z ⟶ Over.mk (x true))
    (hπ₂inv : γ[𝐆, Over.mk z] ≫ π₂ = snd 𝐆 (Over.mk z) ≫ π₂)
    (hπ0 : (k false).left ≫ π₂.left = (p false).left ≫ f)
    (hπ1 : (k true).left ≫ π₂.left = (p true).left)
    (M : InvertibleSheaf Z) (hM : (LineBundleClass.mk M).IsRelativelyAmple π₂.left)
    (lin : CoherentLinearizationGeneral (G := 𝐆) z M.obj)
    (hover : ∀ u : X false, u ∈ φ.source → ∃ (a : (L false).left) (b : (L true).left),
      (k false).left a = (k true).left b ∧ (p false).left a = u)
    (U : (X false).Opens) (hU : U ≤ φ.toPartialMap.domain) :
    ∃ (V : Scheme) (v : V ⟶ 𝐒) (hInt : IsIntegral V) (hSep : IsSeparated v)
      (hFT : LocallyOfFiniteType v) (hQC : QuasiCompact v) (_hSmooth : Smooth v)
      (normal : ∀ x : V, IsIntegrallyClosed (V.presheaf.stalk x))
      (hMod : ModObj 𝐆 (Over.mk v)),
      ∃ (B : @BirationalCobordism ℂ _ _ V v hInt hSep hFT hQC normal hMod (X false) (X true) (x false) (x true) _ _ _ _ _ _ _ _ φ hφ),
        ∃ (_data : @CompactifiedCobordismNodeData ℂ _ _ V v hInt hSep hFT hQC normal hMod (X false) (X true) (x false) (x true) _ _ _ _ _ _ _ _ φ hφ B),
          let overlap :=
            (@quotients ℂ _ _ V v hInt hSep hFT hQC normal hMod).2.2.2
              B.sourceOpen B.targetOpen B.sourceOpen_nonempty B.targetOpen_nonempty
              B.sourceOpen_invariant B.targetOpen_invariant
              B.qminus B.qplus B.piMinus B.piPlus
              B.geometricMinus B.geometricPlus B.overlapOpenMinus B.overlapOpenPlus
              B.theta B.theta_compatible
          (@respectsOpen ℂ _ B.Qminus B.Qplus (X false) B.geometricMinus.1 B.geometricPlus.1 _ B.qminus (x false) overlap.1 B.kappa1 B.kappa1_over U) ∧
          letI : IsIntegral V := hInt
          letI : IsSeparated v := hSep
          letI : LocallyOfFiniteType v := hFT
          letI : QuasiCompact v := hQC
          letI : ModObj 𝐆 (Over.mk v) := hMod
          ∃ UB : (B.sourceOpen ⊓ B.targetOpen).toScheme.Opens,
            markedOpenCondition v normal (x false) (x true) φ hφ B U UB := by
  have hxs : ∀ e, AlgebraicGeometry.IsSeparated (x e) := fun e => (hxp e).toIsSeparated
  have hxf : ∀ e, LocallyOfFiniteType (x e) := fun e => (hxp e).toLocallyOfFiniteType
  have hxq : ∀ e, QuasiCompact (x e) := fun e => inferInstance
  refine Exists.elim (exists_birationalCobordism_of_twoEnds z normal O normalO X x L P w k p hp s
    hs c hc h0 hO hdis m hm hq0 hgood H φ hφ f hf_rational hcomp) fun stableO hB => ?_
  refine Exists.elim hB fun B hB' => ?_
  have hsrc := hB'.1
  have htgt := hB'.2.1
  letI := ClosedPointAction.openAction z O stableO
  have : IsModHom 𝐆 (Over.homMk (U := Over.mk (O.ι ≫ z)) (V := Over.mk z) O.ι rfl) :=
    ClosedPointAction.openAction_equivariant z O stableO
  have : Smooth (O.ι ≫ z) := inferInstance
  have : AlgebraicGeometry.IsSeparated (O.ι ≫ z) := inferInstance
  have : LocallyOfFiniteType (O.ι ≫ z) := inferInstance
  -- a point of the first piece away from its section
  have hpunct : ∀ e, ∀ l : (L e).left, (k e).left l ∈ O → l ∈ Set.range (m e).left := by
    intro e l hl
    rw [hm e]
    rintro ⟨y, rfl⟩
    exact (hO _).mp hl e ⟨y, Scheme.Hom.comp_apply _ _ _⟩
  have hboth : ∀ (a : (L false).left) (b : (L true).left), (k false).left a = (k true).left b →
      (k false).left a ∈ O := by
    intro a b hab
    refine (hO _).mpr fun e => ?_
    cases e
    · rw [hab]
      exact Set.disjoint_left.mp (hdis true false (by decide)) ⟨b, rfl⟩
    · exact Set.disjoint_left.mp (hdis false true (by decide)) ⟨a, rfl⟩
  have : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian z
  have : JacobsonSpace Z := LocallyOfFiniteType.jacobsonSpace z
  have : LocallyOfFiniteType (w false) := by
    have h : (m false ≫ k false).left ≫ z = w false := Over.w (m false ≫ k false)
    have : IsOpenImmersion (m false ≫ k false).left :=
      inferInstanceAs (IsOpenImmersion ((m false).left ≫ (k false).left))
    rw [← h]
    infer_instance
  -- the weight-one cover of the first end, and the free points
  have hfreeZ : ∀ (a : closedPoints (P false)) (u : ℂˣ),
      (ClosedPointAction.translation z u).hom.left ((m false ≫ k false).left a.val) =
        (m false ≫ k false).left a.val → u = 1 := by
    intro a u hu
    have : IsOpenImmersion (m false ≫ k false).left :=
      inferInstanceAs (IsOpenImmersion ((m false).left ≫ (k false).left))
    refine eq_one_of_translation_fixes_of_weight_one_cover z (w false) (m false ≫ k false)
      (m false ≫ p false) (hq0 false) (fun y => ?_) a u hu
    obtain ⟨A, h, hle, hy, -, h1, h2⟩ := H false y
    exact ⟨A, h, hle, hy, h1, h2⟩
  have heff : ∀ u : ℂˣ, (ClosedPointAction.translation z u).hom = 𝟙 (Over.mk z) → u = 1 := by
    intro u hu
    obtain ⟨u₁, hu₁⟩ : ∃ u₁ : X false, u₁ ∈ φ.source := by
      obtain ⟨y⟩ : Nonempty (X false) := inferInstance
      obtain ⟨u₁, -, hu₁⟩ := φ.dense_source.inter_open_nonempty Set.univ isOpen_univ ⟨y, trivial⟩
      exact ⟨u₁, hu₁⟩
    obtain ⟨a, b, hab, -⟩ := hover u₁ hu₁
    obtain ⟨a₀, -⟩ := hpunct false a (hboth a b hab)
    have : JacobsonSpace (P false) := LocallyOfFiniteType.jacobsonSpace (w false)
    obtain ⟨a₁, -, ha₁⟩ := nonempty_inter_closedPoints (X := P false) (Z := Set.univ)
      ⟨a₀, trivial⟩ isOpen_univ.isLocallyClosed
    refine hfreeZ ⟨a₁, ha₁⟩ u ?_
    rw [hu]
    rfl
  have hj := orbitLimits_affineLine_maps_eq z (O.ι ≫ z) normal normalO
  have hc' := hc
  have h0' := h0
  rw [hj.1] at hc'
  rw [hj.2] at h0'
  have hfree := stabilizer_eq_bot_of_mem_piece z O stableO (w false) (k false) (m false) hfreeZ
    (hpunct false)
  obtain ⟨data, hmarked⟩ := exists_data_and_markedOpen_of_two_ends z heff O normalO (x false)
    (x true) φ hφ f hf_over hf_rational B (k false) (k true) (p false) (p true) (s false) (s true)
    (hs false) (hs true) (hsp false) (hsp true) (hscl false) (hscl true) (c false) (c true)
    (hc' false) (hc' true) (h0' false) (h0' true) (fun t => (hO t).trans Bool.forall_bool)
    (hdis false true (by decide)) π₂ hπ₂inv hπ0 hπ1 M hM lin hsrc htgt (fun a b h => hB'.2.2.1 a b h) (fun a b h => hB'.2.2.2 a b h) U hfree
    (fun u₁ hu₁ => by
      obtain ⟨a, b, hab, hau⟩ := hover u₁ (hU hu₁)
      exact ⟨a, b, hab, hau, hboth a b hab⟩)
  exact ⟨O.toScheme, O.ι ≫ z, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, normalO, ClosedPointAction.openAction z O stableO, B, data, hmarked⟩

end HodgeAtoms

end
