module

public import HodgeAtoms.Nodes.«def».normalized_blow_up
public import Hironaka.Scheme.IdealSheaf.Defs
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import StacksFrontier.AlgebraicGeometry.Properties.Normal
import HodgeAtoms.Nodes.«def».normalized_blow_up.api
import HodgeAtoms.Nodes.«def».normalized_blow_up.smooth_base_change
import HodgeAtoms.Nodes.«def».normalized_blow_up.universal_property
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.canonical_toroidal_lifting.lift_chart
import Hironaka.Scheme.BlowUp.FlatBaseChange
import TauCeti.AlgebraicGeometry.Scheme.Normal

/-!
# Base change squares over the normalized blow-up of the target
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms

/-- Let `r : N ⟶ Q` be the normalized blow-up along `J` and let `QV` be an open subscheme of `Q`
with an étale morphism `κ` to `Y` such that `J` is on `QV` the pullback of an ideal `J'` of `Y`.
Then the part of `N` over `QV` is the base change along `κ` of the normalized blow-up of `Y` along
`J'`. -/
theorem IsNormalizedBlowUp.exists_isPullback_of_etale {Q N QV Y N₂ : Scheme} [IsIntegral Q]
    [Stacks.AlgebraicGeometry.IsNormal Q] [IsIntegral QV] [IsIntegral Y]
    [Stacks.AlgebraicGeometry.IsNormal Y] {J : Q.IdealSheafData} {r : N ⟶ Q}
    (hr : IsNormalizedBlowUp J r) (j : QV ⟶ Q) [IsOpenImmersion j] (κ : QV ⟶ Y) [Etale κ]
    {J' : Y.IdealSheafData} (hJ : J'.comap κ = J.comap j) {f : N₂ ⟶ Y}
    (hf : IsNormalizedBlowUp J' f) :
    ∃ (NV : Scheme) (k : NV ⟶ N) (a : NV ⟶ QV) (κ₀ : NV ⟶ N₂),
      IsPullback k a r j ∧ IsPullback κ₀ a f κ := by
  have h1 := hr.of_isPullback (IsPullback.of_hasPullback r j)
  have h2 := hf.of_isPullback (IsPullback.of_hasPullback f κ)
  rw [← hJ] at h1
  obtain ⟨φ, hφ⟩ := h1.exists_iso h2
  have h3 : IsPullback φ.hom (pullback.snd r j) (pullback.snd f κ) (𝟙 QV) :=
    IsPullback.of_horiz_isIso ⟨by rw [hφ, Category.comp_id]⟩
  have h4 := h3.paste_horiz (IsPullback.of_hasPullback f κ)
  rw [Category.id_comp] at h4
  exact ⟨_, _, _, _, IsPullback.of_hasPullback r j, h4⟩

/-- Let `r : N ⟶ Q` be the normalized blow-up along `J`, and let `g : Wt ⟶ N` be a morphism over
`s : W ⟶ Q`. Suppose that over an open subscheme `QV` of `Q` the morphism `s` is the base change of
`τ : Y₁ ⟶ Y₂` along an étale morphism `κ`, that `f : Wt ⟶ W` is the base change of `σ : W₁ ⟶ Y₁` and
`h : Z ⟶ Wt` the base change of `τZ : Z₁ ⟶ W₁`, that `J` is on `QV` the pullback of an ideal `J'` of
`Y₂`, and that `σ ≫ τ` factors as `m₀ ≫ f₂` through the normalized blow-up `f₂` of `Y₂` along `J'`.
Then over `QV` the composite `h ≫ g` is the base change of `τZ ≫ m₀` along an étale morphism. -/
theorem IsNormalizedBlowUp.exists_square_over_target {W Wt Z Q N QV : Scheme} [IsIntegral Q]
    [Stacks.AlgebraicGeometry.IsNormal Q] [IsIntegral QV] [IsIntegral Wt] {J : Q.IdealSheafData}
    {s : W ⟶ Q} {f : Wt ⟶ W} {r : N ⟶ Q} {g : Wt ⟶ N} (h : Z ⟶ Wt) (hg : g ≫ r = f ≫ s)
    (hr : IsNormalizedBlowUp J r) (j : QV ⟶ Q) [IsOpenImmersion j] (V : W.Opens)
    (hne : ((f ⁻¹ᵁ V : Wt.Opens) : Set Wt).Nonempty) {sV : V.toScheme ⟶ QV}
    (hsV : IsPullback V.ι sV s j) {Y₁ Y₂ Z₁ W₁ N₂ : Scheme} [IsIntegral Y₂]
    [Stacks.AlgebraicGeometry.IsNormal Y₂] {τ : Y₁ ⟶ Y₂} {ηV : V.toScheme ⟶ Y₁} {κ : QV ⟶ Y₂}
    [Etale κ] (hηV : IsPullback ηV sV τ κ) {τZ : Z₁ ⟶ W₁} {σ : W₁ ⟶ Y₁}
    {ηVW : (f ⁻¹ᵁ V).toScheme ⟶ W₁} [Etale ηVW] {ηVZ : (h ⁻¹ᵁ f ⁻¹ᵁ V).toScheme ⟶ Z₁}
    (sq₁ : IsPullback ηVZ (h ∣_ f ⁻¹ᵁ V) τZ ηVW) (sq₂ : IsPullback ηVW (f ∣_ V) σ ηV)
    {J' : Y₂.IdealSheafData} (hJ : J'.comap κ = J.comap j) {f₂ : N₂ ⟶ Y₂} [IsSeparated f₂]
    (hf₂ : IsNormalizedBlowUp J' f₂) {m₀ : W₁ ⟶ N₂} (hm₀ : m₀ ≫ f₂ = σ ≫ τ)
    (hinv : (J'.comap (σ ≫ τ)).IsInvertible) :
    ∃ (NV : Scheme) (k : NV ⟶ N) (a : NV ⟶ QV) (κ₀ : NV ⟶ N₂)
      (b : (h ⁻¹ᵁ f ⁻¹ᵁ V).toScheme ⟶ NV),
      IsPullback k a r j ∧ IsPullback κ₀ a f₂ κ ∧
      IsPullback (h ⁻¹ᵁ f ⁻¹ᵁ V).ι b (h ≫ g) k ∧ IsPullback ηVZ b (τZ ≫ m₀) κ₀ := by
  obtain ⟨NV, k, a, κ₀, hk, hκ₀⟩ := hr.exists_isPullback_of_etale j κ hJ hf₂
  have h1 : IsPullback (f ⁻¹ᵁ V).ι ((f ∣_ V) ≫ sV) (g ≫ r) j := by
    rw [hg]
    exact (isPullback_morphismRestrict f V).flip.paste_vert hsV
  let b₀ : (f ⁻¹ᵁ V).toScheme ⟶ NV := hk.lift ((f ⁻¹ᵁ V).ι ≫ g) ((f ∣_ V) ≫ sV)
    ((Category.assoc _ _ _).trans h1.w)
  have hb₁ : b₀ ≫ k = (f ⁻¹ᵁ V).ι ≫ g := hk.lift_fst _ _ _
  have hb₂ : b₀ ≫ a = (f ∣_ V) ≫ sV := hk.lift_snd _ _ _
  have h2 : IsPullback (f ⁻¹ᵁ V).ι b₀ g k := IsPullback.of_bot (hb₂ ▸ h1) hb₁.symm hk
  have h3 : IsPullback ηVW (b₀ ≫ a) (m₀ ≫ f₂) κ := by
    rw [hb₂, hm₀]
    exact sq₂.paste_vert hηV
  have : Nonempty (f ⁻¹ᵁ V).toScheme := hne.to_subtype
  have : IsIntegral (f ⁻¹ᵁ V).toScheme := isIntegral_of_isOpenImmersion (f ⁻¹ᵁ V).ι
  have : TauCeti.AlgebraicGeometry.IsNormalScheme Y₂ :=
    ⟨fun _ => inferInstance, Stacks.AlgebraicGeometry.IsNormal.stalk_normal⟩
  have h4 : ηVW ≫ m₀ = b₀ ≫ κ₀ := by
    refine hf₂.eq_of_comp_eq _ _ ?_ ?_
    · rw [Category.assoc, h3.w, Category.assoc, Category.assoc, hκ₀.w]
    · rw [Category.assoc, hm₀, Scheme.IdealSheafData.comap_comp]
      exact Scheme.IdealSheafData.IsInvertible.comap_of_flat ηVW hinv
  have h5 : IsPullback ηVW b₀ m₀ κ₀ := IsPullback.of_bot h3 h4 hκ₀
  exact ⟨NV, k, a, κ₀, (h ∣_ f ⁻¹ᵁ V) ≫ b₀, hk, hκ₀,
    (isPullback_morphismRestrict h (f ⁻¹ᵁ V)).flip.paste_vert h2, sq₁.paste_vert h5⟩

end HodgeAtoms
