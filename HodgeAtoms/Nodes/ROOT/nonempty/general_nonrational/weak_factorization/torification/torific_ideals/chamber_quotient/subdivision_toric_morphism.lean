module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_variety_over_to_complex
public import TauCeti.Geometry.Toric.Algebraic.Fan.DenseTorus
public import TauCeti.Geometry.Toric.Algebraic.Fan.Subdivision
public import TauCeti.Geometry.Toric.Algebraic.Fan.Over
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_relatively_affine.chart_gluing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_exists.chart_preimage
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_unique_local_package.toric_equivariance
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_unique_source_chart

/-!
# The toric morphism of a subdivision is an isomorphism over the torus
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open TauCeti.Toric

namespace HodgeAtoms

/-- Let `g : X ⟶ Y` be a morphism and `T` an open subscheme of both, embedded compatibly with `g`.
If `T` is the whole preimage of its image `O` in `Y`, then `g` is an isomorphism over `O`. -/
private theorem isIso_morphismRestrict_of_comp_eq {T X Y : Scheme.{0}} (g : X ⟶ Y) (jX : T ⟶ X)
    (jY : T ⟶ Y) [IsOpenImmersion jX] [IsOpenImmersion jY] (h : jX ≫ g = jY)
    (hr : ∀ x, g x ∈ Set.range jY → x ∈ Set.range jX) (O : Y.Opens)
    (hO : (O : Set Y) = Set.range jY) : IsIso (g ∣_ O) := by
  obtain rfl : O = jY.opensRange := TopologicalSpace.Opens.ext hO
  have h1 : IsPullback jX (𝟙 T) g jY :=
    isPullback_of_opensRange_eq_preimage jX (𝟙 T) g jY (h.trans (Category.id_comp _).symm) hr
  have h2 : IsIso (pullback.snd g jY) := by
    have h3 : h1.isoPullback.inv = pullback.snd g jY := by
      rw [← h1.isoPullback_inv_snd, Category.comp_id]
    rw [← h3]
    infer_instance
  exact ((MorphismProperty.isomorphisms Scheme).arrow_mk_iso_iff
    (morphismRestrictOpensRange g jY)).mpr h2

local notation "𝐒" => Spec (CommRingCat.of ℂ)

variable {N V : Type} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}
  {Φ Ψ : TauCeti.Toric.Fan i}

/-- The preimage of the dense torus under the toric morphism of a subdivision is the dense torus. -/
private theorem algebraicMap_mem_range_denseTorusι_iff (h : Φ.IsSubdivision Ψ)
    (hΦ : Nonempty Φ.cones) (hΨ : Nonempty Ψ.cones) (x : Φ.algebraicRealization) :
    h.toFanHom.algebraicMap x ∈ Set.range (Ψ.denseTorusι hΨ) ↔ x ∈ Set.range (Φ.denseTorusι hΦ) := by
  have h₁ : (⊥ : PointedCone ℝ V) ∈ Φ.cones := Φ.bot_mem hΦ.some.property
  have h₂ : (⊥ : PointedCone ℝ V) ∈ Ψ.cones := Ψ.bot_mem hΨ.some.property
  rw [Φ.denseTorusι_eq_affineToricChartι hΦ h₁, Ψ.denseTorusι_eq_affineToricChartι hΨ h₂]
  refine algebraicMap_mem_range_affineToricChartι_iff h.toFanHom ?_ ⟨⊥, h₁⟩ ⟨⊥, h₂⟩ ?_ x
  · rw [h.toFanHom_realMap]
    exact Function.injective_id
  · rw [h.toFanHom_realMap]
    exact (PointedCone.map_id _).symm

/-- Let the fan `Φ` subdivide the fan `Ψ`. The toric morphism of their toric varieties is an
isomorphism over the torus `O`, whose preimage is the torus. -/
theorem exists_toricMorphism_of_isSubdivision (h : Φ.IsSubdivision Ψ) (hΦ : Nonempty Φ.cones)
    (hΨ : Nonempty Ψ.cones) {idx : Type} [Finite idx] (L : (N →+ ℤ) ≃+ (idx →₀ ℤ)) :
    ∃ (Y₁ Y₂ : ToricVarietyOver 𝐒) (θ₁ : Y₁.X ≅ Φ.algebraicRealization.asOver 𝐒)
      (θ₂ : Y₂.X ≅ Ψ.algebraicRealization.asOver 𝐒) (τ : Y₁.X ⟶ Y₂.X) (O : Y₂.X.left.Opens),
      @IsToricMorphism Y₁.toComplex Y₂.toComplex τ ∧
      τ ≫ θ₂.hom = θ₁.hom ≫ h.toFanHom.algebraicMap.asOver 𝐒 ∧
      (O : Set Y₂.X.left) = Set.range Y₂.embedding.left ∧ IsIso (τ.left ∣_ O) ∧
      (∀ y, y ∈ Set.range Y₁.embedding.left ↔ τ.left y ∈ O) ∧
      ∀ y, y ∈ O ↔ θ₂.hom.left y ∈ Set.range (Ψ.denseTorusι hΨ) := by
  obtain ⟨Y₁, Y₂, θ₁, θ₂, τ, h₁, h₂, hτ, hsq⟩ :=
    exists_toricVarieties_of_isSubdivision h hΦ hΨ L
  have hsq' : τ.left ≫ θ₂.hom.left = θ₁.hom.left ≫ h.toFanHom.algebraicMap :=
    congrArg CommaMorphism.left hsq
  have hτθ : ∀ y, θ₂.hom.left (τ.left y) = h.toFanHom.algebraicMap (θ₁.hom.left y) := fun y => by
    rw [← Scheme.Hom.comp_apply, hsq']
    exact Scheme.Hom.comp_apply _ _ _
  have hoi : IsOpenImmersion Y₂.embedding.left := Y₂.embedding_isOpenImmersion
  have hpre : ∀ y, y ∈ Set.range Y₁.embedding.left ↔ τ.left y ∈ Set.range Y₂.embedding.left :=
    fun y => by
      rw [h₁, h₂, hτθ]
      exact (algebraicMap_mem_range_denseTorusι_iff h hΦ hΨ _).symm
  have hinv₂ : ∀ x, θ₂.hom.left (θ₂.inv.left x) = x := fun x => by
    rw [← Scheme.Hom.comp_apply, ← Over.comp_left, Iso.inv_hom_id]
    rfl
  have hinv₁' : ∀ x, θ₁.inv.left (θ₁.hom.left x) = x := fun x => by
    rw [← Scheme.Hom.comp_apply, ← Over.comp_left, Iso.hom_inv_id]
    rfl
  have hinv₂' : ∀ x, θ₂.inv.left (θ₂.hom.left x) = x := fun x => by
    rw [← Scheme.Hom.comp_apply, ← Over.comp_left, Iso.hom_inv_id]
    rfl
  let a₁ : Φ.algebraicRealization ⟶ Y₁.X.left := θ₁.inv.left
  let a₂ : Ψ.algebraicRealization ⟶ Y₂.X.left := θ₂.inv.left
  have ha₁ : IsIso a₁ := inferInstanceAs (IsIso θ₁.inv.left)
  have ha₂ : IsIso a₂ := inferInstanceAs (IsIso θ₂.inv.left)
  have e₂ : ∀ x, θ₂.hom.left (a₂ x) = x := hinv₂
  have e₁' : ∀ x, a₁ (θ₁.hom.left x) = x := hinv₁'
  have e₂' : ∀ x, a₂ (θ₂.hom.left x) = x := hinv₂'
  refine ⟨Y₁, Y₂, θ₁, θ₂, τ, Y₂.embedding.left.opensRange, hτ, hsq, rfl, ?_, hpre, h₂⟩
  refine isIso_morphismRestrict_of_comp_eq τ.left (Φ.denseTorusι hΦ ≫ a₁)
    (Ψ.denseTorusι hΨ ≫ a₂) ?_ ?_ _ ?_
  · have h3 : a₁ ≫ τ.left = h.toFanHom.algebraicMap ≫ a₂ := by
      have h4 : θ₁.inv ≫ τ = h.toFanHom.algebraicMap.asOver 𝐒 ≫ θ₂.inv := by
        rw [Iso.inv_comp_eq, ← Category.assoc, ← hsq, Category.assoc, Iso.hom_inv_id,
          Category.comp_id]
      exact congrArg CommaMorphism.left h4
    rw [Category.assoc, h3, ← Category.assoc, denseTorusι_comp_toFanHom h hΦ hΨ]
  · rintro x ⟨t, ht⟩
    have h3 : x ∈ Set.range Y₁.embedding.left := by
      rw [hpre, h₂, ← ht, Scheme.Hom.comp_apply, e₂]
      exact ⟨t, rfl⟩
    obtain ⟨u, hu⟩ := (h₁ x).mp h3
    exact ⟨u, by rw [Scheme.Hom.comp_apply, hu, e₁']⟩
  · ext y
    refine (h₂ y).trans ⟨?_, ?_⟩
    · rintro ⟨t, ht⟩
      exact ⟨t, by rw [Scheme.Hom.comp_apply, ht, e₂']⟩
    · rintro ⟨t, ht⟩
      rw [← ht, Scheme.Hom.comp_apply, e₂]
      exact ⟨t, rfl⟩

end HodgeAtoms
