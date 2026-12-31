module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.affine_good_quotient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.relative_git_chamber_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.linearized_coherent_sheaf
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
public import TauCeti.AlgebraicGeometry.LineBundle.RelativelyAmple
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
public import Mathlib.Basic.Complex.Basic
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.CohenMacaulaySlice.SmoothSliceSeparablePoint
import StacksFrontier.RingTheory.IntegrallyClosed.Stability
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactification_exists.affine_line_model
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactification_exists.affine_line_hom_ext

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

local notation "𝐒" => Spec (CommRingCat.of ℂ)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))
local notation "𝐀" => Scheme.asOver (Spec (CommRingCat.of (Polynomial ℂ))) 𝐒

/-- Package the two ends of a smooth proper model into the indexed two-ended data: the complement
of the two closed ends is a normal integral quasi-compact open, and the two affine-line
contractions are contractions for the orbit-limit charts of the model. -/
theorem twoEnds_assembly
    {X₁ X₂ : Scheme.{0}} (x₂ : X₂ ⟶ 𝐒) (f : X₁ ⟶ X₂) [AlgebraicGeometry.IsIntegral X₁]
    [AlgebraicGeometry.IsIntegral X₂]
    {Z : Scheme.{0}} (z : Z ⟶ 𝐒) [AlgebraicGeometry.IsIntegral Z] [IsProper z] [Smooth z]
    [ModObj 𝐆 (Over.mk z)]
    {L0 L1 : Over 𝐒} [actL0 : ModObj 𝐆 L0] [actL1 : ModObj 𝐆 L1]
    (k0 : L0 ⟶ Over.mk z) (k1 : L1 ⟶ Over.mk z) [hk0mod : IsModHom 𝐆 k0] [hk1mod : IsModHom 𝐆 k1]
    [hk0open : IsOpenImmersion k0.left] [hk1open : IsOpenImmersion k1.left]
    (p0 : L0 ⟶ Over.mk (f ≫ x₂)) (p1 : L1 ⟶ Over.mk x₂) [haff0 : IsAffineHom p0.left]
    [haff1 : IsAffineHom p1.left]
    (hp0 : γ[𝐆, L0] ≫ p0 = snd 𝐆 L0 ≫ p0) (hp1 : γ[𝐆, L1] ≫ p1 = snd 𝐆 L1 ≫ p1)
    (σ0 : Over.mk (f ≫ x₂) ⟶ L0) (σ1 : Over.mk x₂ ⟶ L1)
    (hfix0 : (𝐆 ◁ σ0) ≫ γ[𝐆, L0] = snd 𝐆 (Over.mk (f ≫ x₂)) ≫ σ0)
    (hfix1 : (𝐆 ◁ σ1) ≫ γ[𝐆, L1] = snd 𝐆 (Over.mk x₂) ≫ σ1)
    (hσ0 : σ0 ≫ p0 = 𝟙 _) (hσ1 : σ1 ≫ p1 = 𝟙 _)
    (hcl0 : IsClosedImmersion (σ0 ≫ k0).left) (hcl1 : IsClosedImmersion (σ1 ≫ k1).left)
    (c0 : 𝐀 ⊗ L0 ⟶ L0) (c1 : 𝐀 ⊗ L1 ⟶ L1)
    (jA : Bool → (𝐆 ⟶ 𝐀)) (zA : 𝟙_ (Over 𝐒) ⟶ 𝐀)
    (hzA : zA.left.appTop ((Scheme.ΓSpecIso (CommRingCat.of (Polynomial ℂ))).inv Polynomial.X) = 0)
    (hjfA : (jA false).left.appTop
        ((Scheme.ΓSpecIso (CommRingCat.of (Polynomial ℂ))).inv Polynomial.X) =
      rankOneTorusCharacterOnOpen (𝟙 𝐆.left) ⊤ 1)
    (hjtA : (jA true).left.appTop
          ((Scheme.ΓSpecIso (CommRingCat.of (Polynomial ℂ))).inv Polynomial.X) *
        rankOneTorusCharacterOnOpen (𝟙 𝐆.left) ⊤ 1 = 1)
    (hc0 : jA false ▷ L0 ≫ c0 = γ[𝐆, L0]) (hc1 : jA true ▷ L1 ≫ c1 = γ[𝐆, L1])
    (h0c0 : ((λ_ L0).inv ≫ zA ▷ L0) ≫ c0 = p0 ≫ σ0)
    (h0c1 : ((λ_ L1).inv ≫ zA ▷ L1) ≫ c1 = p1 ≫ σ1)
    (hdis01 : Disjoint (Set.range k0.left) (Set.range (σ1 ≫ k1).left))
    (hdis10 : Disjoint (Set.range k1.left) (Set.range (σ0 ≫ k0).left))
    {P0 P1 : Scheme.{0}} (w0 : P0 ⟶ 𝐒) (w1 : P1 ⟶ 𝐒)
    [actP0 : ModObj 𝐆 (Over.mk w0)] [actP1 : ModObj 𝐆 (Over.mk w1)]
    (m0 : Over.mk w0 ⟶ L0) (m1 : Over.mk w1 ⟶ L1) [hm0mod : IsModHom 𝐆 m0]
    [hm1mod : IsModHom 𝐆 m1] [hm0open : IsOpenImmersion m0.left]
    [hm1open : IsOpenImmersion m1.left]
    (hm0range : Set.range m0.left = (Set.range σ0.left)ᶜ)
    (hm1range : Set.range m1.left = (Set.range σ1.left)ᶜ)
    (hq00 : γ[𝐆, Over.mk w0] ≫ m0 ≫ p0 = snd 𝐆 (Over.mk w0) ≫ m0 ≫ p0)
    (hq01 : γ[𝐆, Over.mk w1] ≫ m1 ≫ p1 = snd 𝐆 (Over.mk w1) ≫ m1 ≫ p1)
    (hgood0 : affineGoodQuotient 𝐆 (Over.mk w0) (Over.mk (f ≫ x₂)) inferInstance (m0 ≫ p0) hq00)
    (hgood1 : affineGoodQuotient 𝐆 (Over.mk w1) (Over.mk x₂) inferInstance (m1 ≫ p1) hq01)
    (H0 : ∀ y : X₁, ∃ (A : X₁.Opens) (h : Γ(P0, (m0 ≫ p0).left ⁻¹ᵁ A))
      (hle : (snd 𝐆 (Over.mk w0)).left ⁻¹ᵁ ((m0 ≫ p0).left ⁻¹ᵁ A) ≤
        (γ[𝐆, Over.mk w0]).left ⁻¹ᵁ ((m0 ≫ p0).left ⁻¹ᵁ A)), y ∈ A ∧ IsAffineOpen A ∧
      (m0 ≫ p0).left ⁻¹ᵁ A ≤ P0.basicOpen h ∧
      (γ[𝐆, Over.mk w0]).left.appLE ((m0 ≫ p0).left ⁻¹ᵁ A)
          ((snd 𝐆 (Over.mk w0)).left ⁻¹ᵁ ((m0 ≫ p0).left ⁻¹ᵁ A)) hle h =
        (fst 𝐆 (Over.mk w0)).left.appLE ⊤
            ((snd 𝐆 (Over.mk w0)).left ⁻¹ᵁ ((m0 ≫ p0).left ⁻¹ᵁ A)) le_top
            (rankOneTorusCharacterOnOpen (𝟙 𝐆.left) ⊤ 1) *
          (snd 𝐆 (Over.mk w0)).left.appLE ((m0 ≫ p0).left ⁻¹ᵁ A)
            ((snd 𝐆 (Over.mk w0)).left ⁻¹ᵁ ((m0 ≫ p0).left ⁻¹ᵁ A)) le_rfl h)
    (H1 : ∀ y : X₂, ∃ (A : X₂.Opens) (h : Γ(P1, (m1 ≫ p1).left ⁻¹ᵁ A))
      (hle : (snd 𝐆 (Over.mk w1)).left ⁻¹ᵁ ((m1 ≫ p1).left ⁻¹ᵁ A) ≤
        (γ[𝐆, Over.mk w1]).left ⁻¹ᵁ ((m1 ≫ p1).left ⁻¹ᵁ A)), y ∈ A ∧ IsAffineOpen A ∧
      (m1 ≫ p1).left ⁻¹ᵁ A ≤ P1.basicOpen h ∧
      (γ[𝐆, Over.mk w1]).left.appLE ((m1 ≫ p1).left ⁻¹ᵁ A)
          ((snd 𝐆 (Over.mk w1)).left ⁻¹ᵁ ((m1 ≫ p1).left ⁻¹ᵁ A)) hle h =
        (fst 𝐆 (Over.mk w1)).left.appLE ⊤
            ((snd 𝐆 (Over.mk w1)).left ⁻¹ᵁ ((m1 ≫ p1).left ⁻¹ᵁ A)) le_top
            (rankOneTorusCharacterOnOpen (𝟙 𝐆.left) ⊤ 1) *
          (snd 𝐆 (Over.mk w1)).left.appLE ((m1 ≫ p1).left ⁻¹ᵁ A)
            ((snd 𝐆 (Over.mk w1)).left ⁻¹ᵁ ((m1 ≫ p1).left ⁻¹ᵁ A)) le_rfl h)
    (hcomp0 : ∀ {T : Scheme.{0}} (a : T ⟶ L0.left) (b : T ⟶ L1.left),
      a ≫ k0.left = b ≫ k1.left → a ≫ p0.left ≫ f = b ≫ p1.left)
    (π₂ : Over.mk z ⟶ Over.mk x₂)
    (hπ₂inv : γ[𝐆, Over.mk z] ≫ π₂ = snd 𝐆 (Over.mk z) ≫ π₂)
    (hπ0 : k0.left ≫ π₂.left = p0.left ≫ f) (hπ1 : k1.left ≫ π₂.left = p1.left)
    (M : InvertibleSheaf Z) (hMample : (LineBundleClass.mk M).IsRelativelyAmple π₂.left)
    (hMlin : Nonempty (CoherentLinearizationGeneral (G := 𝐆) z M.obj))
    (S : Set X₁) (hov : ∀ u ∈ S, ∃ (a : L0.left) (b : L1.left),
      k0.left a = k1.left b ∧ p0.left a = u) :
    ∃ (Z : Scheme) (z : Z ⟶ 𝐒) (hInt : IsIntegral Z) (hProp : IsProper z) (_ : Smooth z)
      (normal : ∀ x : Z, IsIntegrallyClosed (Z.presheaf.stalk x))
      (hMod : ModObj 𝐆 (Over.mk z)),
      ∃ (O : Z.Opens) (_ : IsIntegral O.toScheme) (_ : QuasiCompact (O.ι ≫ z))
        (normalO : ∀ x : O.toScheme, IsIntegrallyClosed (O.toScheme.presheaf.stalk x)),
      letI : IsIntegral Z := hInt
      letI : IsSeparated z := inferInstance
      letI : IsProper z := hProp
      letI : ModObj 𝐆 (Over.mk z) := hMod
      let X : Bool → Scheme := fun e => Bool.rec X₁ X₂ e
      let x : ∀ e, X e ⟶ 𝐒 := fun e => Bool.rec (f ≫ x₂) x₂ e
      ∃ (L : Bool → Over 𝐒) (actL : ∀ e, ModObj 𝐆 (L e)) (P : Bool → Scheme)
        (w : ∀ e, P e ⟶ 𝐒) (actP : ∀ e, ModObj 𝐆 (Over.mk (w e)))
        (k : ∀ e, L e ⟶ Over.mk z) (hkHom : ∀ e, IsModHom 𝐆 (k e))
        (hkOpen : ∀ e, IsOpenImmersion (k e).left)
        (p : ∀ e, L e ⟶ Over.mk (x e))
        (hpaff : ∀ e, IsAffineHom (p e).left)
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
        (hmHom : ∀ e, IsModHom 𝐆 (m e)) (hmOpen : ∀ e, IsOpenImmersion (m e).left)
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
        (hcomp : ∀ {T : Scheme} (a : T ⟶ (L false).left) (b : T ⟶ (L true).left),
          a ≫ (k false).left = b ≫ (k true).left →
            a ≫ (p false).left ≫ f = b ≫ (p true).left),
      ∃ (π₂ : Over.mk z ⟶ Over.mk x₂),
        (ModObj.smul (M := 𝐆) (X := Over.mk z) ≫ π₂ = snd 𝐆 (Over.mk z) ≫ π₂) ∧
        (k false).left ≫ π₂.left = (p false).left ≫ f ∧
        (k true).left ≫ π₂.left = (p true).left ∧
        ∃ (M : InvertibleSheaf Z),
          (LineBundleClass.mk M).IsRelativelyAmple π₂.left ∧
          Nonempty (CoherentLinearizationGeneral (G := 𝐆) z M.obj) ∧
          ∀ u : X₁, u ∈ S → ∃ (a : (L false).left) (b : (L true).left),
            (k false).left a = (k true).left b ∧ (p false).left a = (show X false from u) := by
  have : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian z
  have : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace z
  have : AlgebraicGeometry.IsNoetherian Z := {}
  have hZnorm : ∀ x : Z, IsIntegrallyClosed (Z.presheaf.stalk x) := fun x => by
    have := Stacks.AlgebraicGeometry.isRegularLocalRing_stalk_of_smooth_over_field z x
    exact Stacks.isIntegrallyClosed_of_isRegularLocalRing _
  have hc0' : IsClosed (Set.range (σ0 ≫ k0).left) :=
    (σ0 ≫ k0).left.isClosedEmbedding.isClosed_range
  have hc1' : IsClosed (Set.range (σ1 ≫ k1).left) :=
    (σ1 ≫ k1).left.isClosedEmbedding.isClosed_range
  let O : Z.Opens :=
    ⟨(Set.range (σ0 ≫ k0).left ∪ Set.range (σ1 ≫ k1).left)ᶜ, (hc0'.union hc1').isOpen_compl⟩
  have hne1 : ∃ t : Z, t ∉ Set.range (σ0 ≫ k0).left := by
    obtain ⟨a⟩ : Nonempty X₂ := inferInstance
    exact ⟨_, Set.disjoint_left.mp hdis10 ⟨σ1.left a, rfl⟩⟩
  have hne0 : ∃ t : Z, t ∉ Set.range (σ1 ≫ k1).left := by
    obtain ⟨a⟩ : Nonempty X₁ := inferInstance
    exact ⟨_, Set.disjoint_left.mp hdis01 ⟨σ0.left a, rfl⟩⟩
  haveI : AlgebraicGeometry.IsIntegral (Over.mk z).left := ‹AlgebraicGeometry.IsIntegral Z›
  have hOne : Nonempty O.toScheme := by
    obtain ⟨t, ht0, ht1⟩ := nonempty_preirreducible_inter hc0'.isOpen_compl hc1'.isOpen_compl
      hne1 hne0
    exact ⟨⟨t, fun h => h.elim ht0 ht1⟩⟩
  have : AlgebraicGeometry.IsIntegral O.toScheme := inferInstance
  have hOqc : QuasiCompact (O.ι ≫ z) := inferInstance
  have hOnorm : ∀ x : O.toScheme, IsIntegrallyClosed (O.toScheme.presheaf.stalk x) := fun x => by
    have := hZnorm (O.ι x)
    exact IsIntegrallyClosed.of_equiv (asIso (O.ι.stalkMap x)).commRingCatIsoToRingEquiv
  have hzZ := affineLine_model z hZnorm
  dsimp only at hzZ
  have hj : ∀ e, (OrbitLimits.construction z hZnorm).val.1 e = jA e := by
    intro e
    apply affineLine_hom_ext
    cases e
    · exact hzZ.2.1.trans hjfA.symm
    · have hu : IsUnit (rankOneTorusCharacterOnOpen (𝟙 𝐆.left) ⊤ 1) :=
        IsUnit.of_mul_eq_one_right _ hzZ.2.2.1
      exact hu.mul_right_cancel (hzZ.2.2.1.trans hjtA.symm)
  have hz : (OrbitLimits.construction z hZnorm).val.2.1 = zA := by
    apply affineLine_hom_ext
    exact hzZ.1.trans hzA.symm
  -- ## Step 12: assemble
  refine ⟨Z, z, inferInstance, inferInstance, inferInstance, hZnorm, inferInstance, O,
    inferInstance, hOqc, hOnorm, ?_⟩
  intro X x
  let L : Bool → Over 𝐒 := fun e => match e with
    | false => L0
    | true => L1
  letI actL : ∀ e, ModObj 𝐆 (L e) := fun e => match e with
    | false => actL0
    | true => actL1
  let P : Bool → Scheme := fun e => match e with
    | false => P0
    | true => P1
  let w : ∀ e, P e ⟶ 𝐒 := fun e => match e with
    | false => w0
    | true => w1
  letI actP : ∀ e, ModObj 𝐆 (Over.mk (w e)) := fun e => match e with
    | false => actP0
    | true => actP1
  let k : ∀ e, L e ⟶ Over.mk z := fun e => match e with
    | false => k0
    | true => k1
  let p : ∀ e, L e ⟶ Over.mk (x e) := fun e => match e with
    | false => p0
    | true => p1
  let s : ∀ e, Over.mk (x e) ⟶ L e := fun e => match e with
    | false => σ0
    | true => σ1
  let c : ∀ e, 𝐀 ⊗ L e ⟶ L e := fun e => match e with
    | false => c0
    | true => c1
  let m : ∀ e, Over.mk (w e) ⟶ L e := fun e => match e with
    | false => m0
    | true => m1
  have hkHom : ∀ e, IsModHom 𝐆 (k e) := fun e => match e with
    | false => hk0mod
    | true => hk1mod
  have hkOpen : ∀ e, IsOpenImmersion (k e).left := fun e => match e with
    | false => hk0open
    | true => hk1open
  have hpaff : ∀ e, IsAffineHom (p e).left := fun e => match e with
    | false => haff0
    | true => haff1
  have hp : ∀ e, γ[𝐆, L e] ≫ p e = snd 𝐆 (L e) ≫ p e := fun e => match e with
    | false => hp0
    | true => hp1
  have hs : ∀ e, (𝐆 ◁ s e) ≫ γ[𝐆, L e] = snd 𝐆 (Over.mk (x e)) ≫ s e := fun e => match e with
    | false => hfix0
    | true => hfix1
  have hsp : ∀ e, s e ≫ p e = 𝟙 (Over.mk (x e)) := fun e => match e with
    | false => hσ0
    | true => hσ1
  have hscl : ∀ e, IsClosedImmersion (s e ≫ k e).left := fun e => match e with
    | false => hcl0
    | true => hcl1
  have hc : ∀ e, (OrbitLimits.construction z hZnorm).val.1 e ▷ L e ≫ c e = γ[𝐆, L e] :=
    fun e => match e with
    | false => by rw [hj false]; exact hc0
    | true => by rw [hj true]; exact hc1
  have h0 : ∀ e, ((λ_ (L e)).inv ≫ (OrbitLimits.construction z hZnorm).val.2.1 ▷ L e) ≫ c e =
      p e ≫ s e := fun e => match e with
    | false => by rw [hz]; exact h0c0
    | true => by rw [hz]; exact h0c1
  have hO : ∀ t : Z, t ∈ O ↔ ∀ e, t ∉ Set.range (s e ≫ k e).left := by
    intro t
    constructor
    · intro h e
      cases e
      · exact fun h' => h (Or.inl h')
      · exact fun h' => h (Or.inr h')
    · intro h h'
      exact h'.elim (h false) (h true)
  have hdis : ∀ e e', e ≠ e' → Disjoint (Set.range (k e).left) (Set.range (s e' ≫ k e').left) := by
    intro e e' hee
    cases e <;> cases e'
    · exact absurd rfl hee
    · exact hdis01
    · exact hdis10
    · exact absurd rfl hee
  have hmHom : ∀ e, IsModHom 𝐆 (m e) := fun e => match e with
    | false => hm0mod
    | true => hm1mod
  have hmOpen : ∀ e, IsOpenImmersion (m e).left := fun e => match e with
    | false => hm0open
    | true => hm1open
  have hm : ∀ e, Set.range (m e).left = (Set.range (s e).left)ᶜ := fun e => match e with
    | false => hm0range
    | true => hm1range
  have hq0 : ∀ e, γ[𝐆, Over.mk (w e)] ≫ m e ≫ p e = snd 𝐆 (Over.mk (w e)) ≫ m e ≫ p e :=
    fun e => match e with
    | false => hq00
    | true => hq01
  have hgood : ∀ e, affineGoodQuotient 𝐆 (Over.mk (w e)) (Over.mk (x e)) inferInstance (m e ≫ p e)
      (hq0 e) := fun e => match e with
    | false => hgood0
    | true => hgood1
  refine ⟨L, actL, P, w, actP, k, hkHom, hkOpen, p, hpaff, hp, s, hsp, hscl, hs, c, hc, h0, hO,
    hdis, m, hmHom, hmOpen, hm, hq0, hgood, ?_, ?_, π₂, hπ₂inv, ?_, ?_, M, ?_, hMlin, ?_⟩
  · intro e
    cases e
    · exact H0
    · exact H1
  · intro T a b hab
    exact hcomp0 a b hab
  · exact hπ0
  · exact hπ1
  · exact hMample
  · exact fun u hu => hov u hu

end HodgeAtoms
