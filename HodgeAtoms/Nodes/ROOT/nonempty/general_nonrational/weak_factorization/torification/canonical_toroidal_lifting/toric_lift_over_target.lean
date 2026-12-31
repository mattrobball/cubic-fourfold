module

public import HodgeAtoms.Nodes.«def».normalized_blow_up
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_variety_over_to_complex
public import Hironaka.Scheme.IdealSheaf.Defs
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
import HodgeAtoms.Nodes.«def».normalized_blow_up.geometry
import HodgeAtoms.Nodes.«def».normalized_blow_up.iso_complement
import HodgeAtoms.Nodes.«def».normalized_blow_up.universal_property
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.canonical_toroidal_lifting.invariant_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.canonical_toroidal_lifting.toric_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.canonical_toroidal_lifting.toric_normalized_blow_up
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.geometric_factorization.smooth_common_toroidal_resolution.toric_morphism_comp
import StacksFrontier.AlgebraicGeometry.Topologies.HTopology.AlmostBlowUpSquareIndependence

/-!
# Toric morphisms to the normalized blow-up of the target of a toric morphism
-/

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory

local notation "𝐒" => Spec (CommRingCat.of ℂ)

namespace HodgeAtoms

/-- Every point of an open set over which a morphism is an isomorphism is in the image. -/
private theorem exists_apply_eq_of_isIso_restrict {X Y : Scheme} (f : X ⟶ Y) (O : Y.Opens)
    [IsIso (f ∣_ O)] {y : Y} (hy : y ∈ O) : ∃ x, f x = y := by
  obtain ⟨x, hx⟩ := (f ∣_ O).surjective ⟨y, hy⟩
  refine ⟨x.1, ?_⟩
  have h : ((f ∣_ O) ≫ O.ι) x = ((f ⁻¹ᵁ O).ι ≫ f) x :=
    congrArg (fun g : (f ⁻¹ᵁ O).toScheme ⟶ Y => g x) (morphismRestrict_ι f O)
  rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hx] at h
  exact h.symm

/-- If `c` is an isomorphism over a dense open set `O` and `a ≫ b` is one over the preimage of `O`,
then `b ≫ c` is dominant. -/
private theorem isDominant_comp_of_isIso_restrict {Z W Y₁ Y₂ : Scheme} (a : Z ⟶ W) (b : W ⟶ Y₁)
    (c : Y₁ ⟶ Y₂) (O : Y₂.Opens) (hO : Dense (O : Set Y₂)) [IsIso (c ∣_ O)]
    [IsIso ((a ≫ b) ∣_ c ⁻¹ᵁ O)] : IsDominant (b ≫ c) := by
  refine ⟨hO.mono fun y hy => ?_⟩
  obtain ⟨y₁, hy₁⟩ := exists_apply_eq_of_isIso_restrict c O hy
  have hy₂ : y₁ ∈ c ⁻¹ᵁ O := (congrArg (· ∈ O) hy₁).mpr hy
  obtain ⟨z, hz⟩ := exists_apply_eq_of_isIso_restrict (a ≫ b) (c ⁻¹ᵁ O) hy₂
  refine ⟨a z, ?_⟩
  rw [Scheme.Hom.comp_apply, ← hy₁, ← hz, Scheme.Hom.comp_apply]

/-- In a commutative square `m ≫ ρ = t ≫ c` where `ρ` and `c` are isomorphisms over `O` and `t` is
one over the preimage of `O`, also `m` is an isomorphism over the preimage of `O`. -/
private theorem isIso_restrict_of_square {Z N Y₁ Y₂ : Scheme} {m : Z ⟶ N} {ρ : N ⟶ Y₂} {t : Z ⟶ Y₁}
    {c : Y₁ ⟶ Y₂} (h : m ≫ ρ = t ≫ c) (O : Y₂.Opens) (hρ : IsIso (ρ ∣_ O)) (hc : IsIso (c ∣_ O))
    (ht : IsIso (t ∣_ c ⁻¹ᵁ O)) : IsIso (m ∣_ ρ ⁻¹ᵁ O) := by
  have h1 : IsIso ((m ≫ ρ) ∣_ O) := by
    rw [h, morphismRestrict_comp]
    exact IsIso.comp_isIso' ht hc
  exact Stacks.AlgebraicGeometry.isIso_morphismRestrict_of_comp m ρ O h1 hρ

/-- An isomorphism followed by a morphism that is an isomorphism over `O` is one over `O`. -/
private theorem isIso_restrict_iso_comp {N₁ N Y : Scheme} (i : N₁ ≅ N) (f : N ⟶ Y) (O : Y.Opens)
    (hf : IsIso (f ∣_ O)) : IsIso ((i.hom ≫ f) ∣_ O) := by
  have h1 : ∀ U, IsIso (i.hom ∣_ U) := fun U => inferInstance
  rw [morphismRestrict_comp]
  exact IsIso.comp_isIso' (h1 _) hf

/-- A proper morphism is proper after cancelling a separated one in a square. -/
private theorem isProper_of_square {Z N Y₁ Y₂ : Scheme} {m : Z ⟶ N} {ρ : N ⟶ Y₂} {t : Z ⟶ Y₁}
    {c : Y₁ ⟶ Y₂} (h : m ≫ ρ = t ≫ c) [IsProper ρ] [IsProper c] [IsProper t] : IsProper m := by
  have h1 : IsProper (m ≫ ρ) := by
    rw [h]
    infer_instance
  exact IsProper.of_comp m ρ

/-- The lift of a toric morphism to a toric variety over its target is toric. -/
private theorem ToricVarietyOver.exists_toric_hom_of_comp_eq (W N₁ Y₂ : ToricVarietyOver 𝐒)
    (t : W.X ⟶ Y₂.X) (ht : IsToricMorphism (X := W.toComplex) (X' := Y₂.toComplex) t)
    (ρ : N₁.X ⟶ Y₂.X)
    (gρ : splitTorusOver 𝐒 (ULift.{0} (Fin N₁.rank)) ⟶ splitTorusOver 𝐒 (ULift.{0} (Fin Y₂.rank)))
    [IsIso gρ] (hρ₁ : N₁.embedding ≫ ρ = (Grp.forget (Over 𝐒)).map gρ ≫ Y₂.embedding)
    (hρ₂ : ((Grp.forget (Over 𝐒)).map gρ ⊗ₘ ρ) ≫ Y₂.action.smul = N₁.action.smul ≫ ρ)
    [IsSeparated ρ.left] (O : Y₂.X.left.Opens) (hO : (O : Set Y₂.X.left) = Set.range
    Y₂.embedding.left) [IsIso (ρ.left ∣_ O)] (m : W.X.left ⟶ N₁.X.left) (hm : m ≫ ρ.left = t.left) :
    ∃ m₁ : W.X ⟶ N₁.X, m₁.left = m ∧
      IsToricMorphism (X := W.toComplex) (X' := N₁.toComplex) m₁ := by
  let m₁ : W.X ⟶ N₁.X := Over.homMk m (by
    rw [← Over.w ρ, ← Category.assoc, hm]
    exact Over.w t)
  have hm₁ : m₁ ≫ ρ = t := Over.OverMorphism.ext hm
  obtain ⟨g, hg₁, hg₂⟩ := W.exists_hom_of_isToricMorphism Y₂ t ht
  exact ⟨m₁, rfl, ToricVarietyOver.isToricMorphism_of_comp_eq W N₁ Y₂ t g hg₁ hg₂ ρ gρ hρ₁ hρ₂ O
    hO m₁ hm₁⟩

/-- Let `τZ : Z ⟶ W`, `σ : W ⟶ Y₁` and `τ : Y₁ ⟶ Y₂` be toric morphisms such that `τZ ≫ σ` and `τ`
are proper and isomorphisms over the tori, and let `J` be a torus invariant ideal on `Y₂` without
zeros on the torus that becomes invertible on `W`. Then the normalized blow-up `f` of `Y₂` along
`J` is a toric variety and `σ ≫ τ` factors through it by a morphism `m₀` such that `τZ ≫ m₀` is a
proper toric morphism that is an isomorphism over the torus. -/
theorem ToricVarietyOver.exists_toric_lift_over_target (Z W Y₁ Y₂ : ToricVarietyOver 𝐒)
    (τZ : Z.X ⟶ W.X) (σ : W.X ⟶ Y₁.X) (τ : Y₁.X ⟶ Y₂.X)
    (hτZ : IsToricMorphism (X := Z.toComplex) (X' := W.toComplex) τZ)
    (hσ : IsToricMorphism (X := W.toComplex) (X' := Y₁.toComplex) σ)
    (hτ : IsToricMorphism (X := Y₁.toComplex) (X' := Y₂.toComplex) τ) [IsProper (τZ ≫ σ).left]
    [IsProper τ.left]
    (hiso : ∀ O : Y₁.X.left.Opens, (O : Set Y₁.X.left) = Set.range Y₁.embedding.left →
      IsIso ((τZ ≫ σ).left ∣_ O))
    (hmem : ∀ z, (τZ ≫ σ).left z ∈ Set.range Y₁.embedding.left ↔ z ∈ Set.range Z.embedding.left)
    (O : Y₂.X.left.Opens) (hO : (O : Set Y₂.X.left) = Set.range Y₂.embedding.left)
    [IsIso (τ.left ∣_ O)] (hτO : ∀ y, y ∈ Set.range Y₁.embedding.left ↔ τ.left y ∈ O)
    {J : Y₂.X.left.IdealSheafData} (hJ : J.comap Y₂.action.smul.left =
      J.comap (snd (splitTorusOver 𝐒 (ULift.{0} (Fin Y₂.rank))).X Y₂.X).left)
    (hT : ∀ x ∈ Set.range Y₂.embedding.left, x ∉ J.support)
    (hinv : (J.comap (σ.left ≫ τ.left)).IsInvertible) {N : Scheme} {f : N ⟶ Y₂.X.left}
    (hf : IsNormalizedBlowUp J f) :
    ∃ (N₁ : ToricVarietyOver 𝐒) (i : N₁.X.left ≅ N) (m₀ : W.X.left ⟶ N) (m : Z.X ⟶ N₁.X)
      (O' : N₁.X.left.Opens),
      m₀ ≫ f = σ.left ≫ τ.left ∧ m.left = τZ.left ≫ m₀ ≫ i.inv ∧
      IsToricMorphism (X := Z.toComplex) (X' := N₁.toComplex) m ∧
      (O' : Set N₁.X.left) = Set.range N₁.embedding.left ∧ IsIso (m.left ∣_ O') ∧
      (∀ z, z ∈ Set.range Z.embedding.left ↔ m.left z ∈ O') ∧ IsProper m.left ∧
      i.hom ≫ f ≫ Y₂.X.hom = N₁.X.hom ∧ ∀ x, x ∈ O' ↔ f (i.hom x) ∈ O := by
  have : IsIntegral W.X.left := W.integral
  have : IsIntegral Y₂.X.left := Y₂.integral
  have : TauCeti.AlgebraicGeometry.IsNormalScheme Y₂.X.left := Y₂.normal
  have hWn : TauCeti.AlgebraicGeometry.IsNormalScheme W.X.left := W.normal
  have : LocallyOfFiniteType Y₂.X.hom := Y₂.locallyOfFiniteType
  have hOJ : ∀ x ∈ O, x ∉ J.support := fun x hx => hT x (hO.le hx)
  obtain ⟨N₁, i, ρ, gρ, _, hρ, hρ₁, hρ₂, hρ₃⟩ := Y₂.exists_normalizedBlowUp hJ hT hf
  have hfp : IsProper f := hf.isProper Y₂.X.hom
  have hρp : IsProper ρ.left := by
    rw [hρ]
    infer_instance
  have hρO : IsIso (ρ.left ∣_ O) := by
    rw [hρ]
    exact isIso_restrict_iso_comp i f O (hf.isIso_restrict O hOJ)
  have hτZO : IsIso ((τZ.left ≫ σ.left) ∣_ τ.left ⁻¹ᵁ O) :=
    hiso _ (Set.ext fun y => (hτO y).symm)
  have hτZp : IsProper (τZ.left ≫ σ.left) := ‹IsProper (τZ ≫ σ).left›
  have hdom : IsDominant (σ.left ≫ τ.left) := isDominant_comp_of_isIso_restrict τZ.left σ.left
    τ.left O (by rw [hO]; exact Y₂.embedding_dense)
  obtain ⟨m₀, hm₀⟩ := hf.exists_lift hWn.isIntegrallyClosed_stalk (σ.left ≫ τ.left) hinv
  have hm₁ρ : (m₀ ≫ i.inv) ≫ ρ.left = σ.left ≫ τ.left := by
    rw [hρ, Category.assoc, i.inv_hom_id_assoc, hm₀]
  obtain ⟨m₁, hm₁, hm₁t⟩ := W.exists_toric_hom_of_comp_eq N₁ Y₂ (σ ≫ τ) (IsToricMorphism.comp hσ hτ)
    ρ gρ hρ₁ hρ₂ O hO (m₀ ≫ i.inv) hm₁ρ
  have hm : (τZ ≫ m₁).left = τZ.left ≫ m₀ ≫ i.inv := by
    rw [Over.comp_left, hm₁]
  have hsq : (τZ ≫ m₁).left ≫ ρ.left = (τZ.left ≫ σ.left) ≫ τ.left := by
    rw [hm, Category.assoc, hm₁ρ, Category.assoc]
  refine ⟨N₁, i, m₀, τZ ≫ m₁, ρ.left ⁻¹ᵁ O, hm₀, hm, IsToricMorphism.comp hτZ hm₁t,
    Set.ext fun y => (Set.ext_iff.mp hO (ρ.left y)).trans (hρ₃ y),
    isIso_restrict_of_square hsq O hρO inferInstance hτZO, fun z => ?_, isProper_of_square hsq,
    ?_, fun x => ?_⟩
  · have h1 : ρ.left ((τZ ≫ m₁).left z) = τ.left ((τZ.left ≫ σ.left) z) :=
      congrArg (fun k : Z.X.left ⟶ Y₂.X.left => k z) hsq
    exact (hmem z).symm.trans ((hτO _).trans (iff_of_eq (congrArg (· ∈ O) h1.symm)))
  · rw [← Over.w ρ, hρ, Category.assoc]
  · exact iff_of_eq (congrArg (· ∈ O) (congrArg (fun k : N₁.X.left ⟶ Y₂.X.left => k x) hρ))

end HodgeAtoms
