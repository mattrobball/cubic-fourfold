module

public import HodgeAtoms.Nodes.«def».normalized_blow_up
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_variety_over_to_complex
public import Hironaka.Scheme.IdealSheaf.Defs
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import StacksFrontier.AlgebraicGeometry.Properties.Normal
import HodgeAtoms.Nodes.«def».normalized_blow_up.geometry
import HodgeAtoms.Nodes.«def».normalized_blow_up.universal_property
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.canonical_toroidal_lifting.square_over_target
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.canonical_toroidal_lifting.toric_lift_over_target
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-!
# Toric charts of a lifted morphism over the normalized blow-up of the target
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory

local notation "𝐒" => Spec (CommRingCat.of ℂ)

namespace HodgeAtoms

/-- Two pullback squares with the same vertical morphism `a : P' ⟶ QV`, one along an open immersion
`k : P' ⟶ P`, can be written with the image of `k` in place of `P'`. -/
theorem exists_opensRange_squares {P P' Q QV Y₁ Y₂ : Scheme} {r : P ⟶ Q} {a : P' ⟶ QV} {k : P' ⟶ P}
    {j : QV ⟶ Q} [IsOpenImmersion k] (hk : IsPullback k a r j) {θ : P' ⟶ Y₁} {κ : QV ⟶ Y₂}
    {τ : Y₁ ⟶ Y₂} (h : IsPullback θ a τ κ) :
    ∃ (η : k.opensRange.toScheme ⟶ Y₁) (s : k.opensRange.toScheme ⟶ QV),
      IsPullback k.opensRange.ι s r j ∧ IsPullback η s τ κ := by
  have h1 : IsPullback k.isoOpensRange.inv (k.isoOpensRange.inv ≫ a) a (𝟙 QV) :=
    IsPullback.of_horiz_isIso ⟨(Category.comp_id _).symm⟩
  have h2 := h1.paste_horiz hk
  have h3 := h1.paste_horiz h
  rw [Category.id_comp] at h2 h3
  rw [Scheme.Hom.isoOpensRange_inv_comp] at h2
  exact ⟨_, _, h2, h3⟩

/-- Two pullback squares with the same vertical morphism `b : ZV ⟶ NV` can be restricted to an open
subset of `NV`. -/
theorem exists_restrict_squares {Z ZV N NV Y₁ Y₂ : Scheme} {F : Z ⟶ N} {b : ZV ⟶ NV} {kZ : ZV ⟶ Z}
    {k : NV ⟶ N} (hk : IsPullback kZ b F k) {θ : ZV ⟶ Y₁} {κ : NV ⟶ Y₂} {m : Y₁ ⟶ Y₂}
    (h : IsPullback θ b m κ) (U : NV.Opens) :
    ∃ (b' : (b ⁻¹ᵁ U).toScheme ⟶ U.toScheme),
      IsPullback ((b ⁻¹ᵁ U).ι ≫ kZ) b' F (U.ι ≫ k) ∧ IsPullback ((b ⁻¹ᵁ U).ι ≫ θ) b' m (U.ι ≫ κ) :=
  ⟨b ∣_ U, (isPullback_morphismRestrict b U).flip.paste_horiz hk,
    (isPullback_morphismRestrict b U).flip.paste_horiz h⟩

/-- Let `r : N ⟶ Q` be the normalized blow-up along `J`, let `QV` be an open subscheme of `Q` over
which `s : W ⟶ Q` is an étale base change of a proper toric morphism `τ : Y₁ ⟶ Y₂` that is an
isomorphism over the torus, and let `J` be étale locally the torus invariant ideal `J₂` of `Y₂`.
Let `f : Wt ⟶ W` and `h : Z ⟶ Wt` be étale base changes over the corresponding open subset of `W`
of toric morphisms `σ : W₁ ⟶ Y₁` and `τZ : Z₁ ⟶ W₁` such that `J₂` becomes invertible on `W₁`. Then
over the preimage `NV` of `QV` in `N` the induced morphism `h ≫ g : Z ⟶ N` is an étale base change
of a proper toric morphism that is an isomorphism over the torus. -/
theorem IsNormalizedBlowUp.exists_toric_square_over_target {W Wt Z Q N QV : Scheme} [IsIntegral Q]
    [Stacks.AlgebraicGeometry.IsNormal Q] [IsIntegral QV] [IsIntegral Wt] {J : Q.IdealSheafData}
    {s : W ⟶ Q} {f : Wt ⟶ W} {r : N ⟶ Q} {g : Wt ⟶ N} (h : Z ⟶ Wt) (hg : g ≫ r = f ≫ s)
    (hr : IsNormalizedBlowUp J r) (j : QV ⟶ Q) [IsOpenImmersion j] (V : W.Opens)
    (hne : ((f ⁻¹ᵁ V : Wt.Opens) : Set Wt).Nonempty) {sV : V.toScheme ⟶ QV}
    (hsV : IsPullback V.ι sV s j) (Y₁ Y₂ : ToricVarietyOver 𝐒) (τ : Y₁.X ⟶ Y₂.X)
    (hτ : IsToricMorphism (X := Y₁.toComplex) (X' := Y₂.toComplex) τ) [IsProper τ.left]
    (O : Y₂.X.left.Opens) (hO : (O : Set Y₂.X.left) = Set.range Y₂.embedding.left)
    [IsIso (τ.left ∣_ O)] (hτO : ∀ y, y ∈ Set.range Y₁.embedding.left ↔ τ.left y ∈ O)
    {ηV : V.toScheme ⟶ Y₁.X.left} {κ : QV ⟶ Y₂.X.left} [Etale κ] (hηV : IsPullback ηV sV τ.left κ)
    {J₂ : Y₂.X.left.IdealSheafData} (hinv₂ : J₂.comap Y₂.action.smul.left =
      J₂.comap (snd (splitTorusOver 𝐒 (ULift.{0} (Fin Y₂.rank))).X Y₂.X).left)
    (hT₂ : ∀ x ∈ Set.range Y₂.embedding.left, x ∉ J₂.support) (hJ : J₂.comap κ = J.comap j)
    (Z₁ W₁ : ToricVarietyOver 𝐒) (τZ : Z₁.X ⟶ W₁.X) (σ : W₁.X ⟶ Y₁.X)
    {ηVW : (f ⁻¹ᵁ V).toScheme ⟶ W₁.X.left} [Etale ηVW]
    {ηVZ : (h ⁻¹ᵁ f ⁻¹ᵁ V).toScheme ⟶ Z₁.X.left}
    (hτZ : IsToricMorphism (X := Z₁.toComplex) (X' := W₁.toComplex) τZ)
    (sq₁ : IsPullback ηVZ (h ∣_ f ⁻¹ᵁ V) τZ.left ηVW)
    (hσ : IsToricMorphism (X := W₁.toComplex) (X' := Y₁.toComplex) σ)
    (sq₂ : IsPullback ηVW (f ∣_ V) σ.left ηV) (hinv : ((J₂.comap τ.left).comap σ.left).IsInvertible)
    [IsProper (τZ ≫ σ).left]
    (hiso : ∀ O : Y₁.X.left.Opens, (O : Set Y₁.X.left) = Set.range Y₁.embedding.left →
      IsIso ((τZ ≫ σ).left ∣_ O))
    (hmem : ∀ z, (τZ ≫ σ).left z ∈ Set.range Y₁.embedding.left ↔ z ∈ Set.range Z₁.embedding.left) :
    ∃ (NV ZV : Scheme) (kN : NV ⟶ N) (kZ : ZV ⟶ Z) (aN : NV ⟶ QV) (b : ZV ⟶ NV)
      (N₁ : ToricVarietyOver 𝐒) (m : Z₁.X ⟶ N₁.X) (O' : N₁.X.left.Opens) (θ : ZV ⟶ Z₁.X.left)
      (κ' : NV ⟶ N₁.X.left),
      IsPullback kN aN r j ∧ IsPullback kZ b (h ≫ g) kN ∧
      IsToricMorphism (X := Z₁.toComplex) (X' := N₁.toComplex) m ∧
      (O' : Set N₁.X.left) = Set.range N₁.embedding.left ∧ IsIso (m.left ∣_ O') ∧
      (∀ z, z ∈ Set.range Z₁.embedding.left ↔ m.left z ∈ O') ∧ IsProper m.left ∧
      IsPullback θ b m.left κ' ∧ Etale κ' ∧ κ' ≫ N₁.X.hom = aN ≫ κ ≫ Y₂.X.hom ∧
      ∀ z, κ' z ∈ O' ↔ κ (aN z) ∈ O := by
  have i₁ : IsIntegral Y₂.X.left := Y₂.integral
  have i₂ : TauCeti.AlgebraicGeometry.IsNormalScheme Y₂.X.left := Y₂.normal
  have i₃ : Stacks.AlgebraicGeometry.IsNormal Y₂.X.left :=
    ⟨fun _ => inferInstance, i₂.isIntegrallyClosed_stalk⟩
  have i₄ : LocallyOfFiniteType Y₂.X.hom := Y₂.locallyOfFiniteType
  have i₅ : IsSeparated Y₂.X.hom := Y₂.separated
  have hinv' : (J₂.comap (σ.left ≫ τ.left)).IsInvertible := by
    rw [Scheme.IdealSheafData.comap_comp]
    exact hinv
  obtain ⟨t, ht⟩ : (Set.range Y₂.embedding.left).Nonempty :=
    Set.range_nonempty_iff_nonempty.mpr Y₂.embedding_dense.nonempty
  obtain ⟨N₂, f₂, hf₂⟩ := exists_isNormalizedBlowUp Y₂.X.hom (hT₂ t ht)
  have i₆ : IsProper f₂ := hf₂.isProper Y₂.X.hom
  obtain ⟨N₁, i, m₀, m, O', hm₀, hm, hmt, hO', hmO, hmem', hmp, hiS, hpts⟩ :=
    ToricVarietyOver.exists_toric_lift_over_target Z₁ W₁ Y₁ Y₂ τZ σ τ hτZ hσ hτ hiso hmem O hO hτO
      hinv₂ hT₂ hinv' hf₂
  obtain ⟨NV, k, a, κ₀, b, p1, p2, p3, p4⟩ :=
    IsNormalizedBlowUp.exists_square_over_target h hg hr j V hne hsV hηV sq₁ sq₂ hJ hf₂ hm₀ hinv'
  have hκ₀ : Etale κ₀ := MorphismProperty.of_isPullback p2.flip ‹Etale κ›
  have hsq : IsPullback (𝟙 Z₁.X.left) (τZ.left ≫ m₀) m.left i.inv :=
    IsPullback.of_horiz_isIso ⟨by rw [hm, Category.id_comp, Category.assoc]⟩
  have p5 := p4.paste_horiz hsq
  rw [Category.comp_id] at p5
  refine ⟨NV, _, k, _, a, b, N₁, m, O', ηVZ, κ₀ ≫ i.inv, p1, p3, hmt, hO', hmO, hmem', hmp, p5,
    inferInstance, ?_, fun z => (hpts _).trans (iff_of_eq (congrArg (· ∈ O) ?_))⟩
  · rw [← hiS, Category.assoc, i.inv_hom_id_assoc, ← Category.assoc, p2.w, Category.assoc]
  · have h2 : (κ₀ ≫ i.inv) ≫ i.hom ≫ f₂ = a ≫ κ := by
      rw [Category.assoc, i.inv_hom_id_assoc, p2.w]
    exact congrArg (fun g : NV ⟶ Y₂.X.left => g z) h2

end HodgeAtoms
