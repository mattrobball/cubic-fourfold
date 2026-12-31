module

public import Mathlib.CategoryTheory.Bicategory.Basic
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic
import Mathlib.Tactic.CategoryTheory.BicategoricalComp

public section

namespace HodgeAtoms.Stack

open CategoryTheory Bicategory

universe w v u

variable {B : Type u} [Bicategory.{w, v} B]

/-- In a bicategory, let `c : p ≫ f ⟶ q ≫ g` and `c' : p' ≫ f' ⟶ q' ≫ g'` be squares with corners
`x` and `y`, let `s`, `b`, `i` compare the two cospans with 2-cells `γ` and `ε`, and let
`t : x ⟶ y` have projection 2-cells `μ₁` and `μ₂`. The proposition says that the two pastings of
this cube agree: `t` is the map induced by the comparison of the cospans. -/
def IsInducedCell {x y e h k e' h' k' : B} {p : x ⟶ e} {q : x ⟶ h} {f : e ⟶ k} {g : h ⟶ k}
    (c : p ≫ f ⟶ q ≫ g) {p' : y ⟶ e'} {q' : y ⟶ h'} {f' : e' ⟶ k'} {g' : h' ⟶ k'}
    (c' : p' ≫ f' ⟶ q' ≫ g') (t : x ⟶ y) {s : e ⟶ e'} {b : k ⟶ k'} {i : h ⟶ h'}
    (γ : s ≫ f' ⟶ f ≫ b) (ε : g ≫ b ⟶ i ≫ g')
    (μ₁ : t ≫ p' ⟶ p ≫ s) (μ₂ : t ≫ q' ⟶ q ≫ i) : Prop :=
  μ₁ ▷ f' ≫ (α_ p s f').hom ≫ p ◁ γ ≫ (α_ p f b).inv ≫ c ▷ b ≫ (α_ q g b).hom ≫ q ◁ ε =
    (α_ t p' f').hom ≫ t ◁ c' ≫ (α_ t q' g').inv ≫ μ₂ ▷ g' ≫ (α_ q i g').hom

/-- The equation of the cube that defines `IsInducedCell`. -/
theorem isInducedCell_iff {x y e h k e' h' k' : B} {p : x ⟶ e} {q : x ⟶ h} {f : e ⟶ k} {g : h ⟶ k}
    (c : p ≫ f ⟶ q ≫ g) {p' : y ⟶ e'} {q' : y ⟶ h'} {f' : e' ⟶ k'} {g' : h' ⟶ k'}
    (c' : p' ≫ f' ⟶ q' ≫ g') (t : x ⟶ y) {s : e ⟶ e'} {b : k ⟶ k'} {i : h ⟶ h'}
    (γ : s ≫ f' ⟶ f ≫ b) (ε : g ≫ b ⟶ i ≫ g')
    (μ₁ : t ≫ p' ⟶ p ≫ s) (μ₂ : t ≫ q' ⟶ q ≫ i) :
    IsInducedCell c c' t γ ε μ₁ μ₂ ↔
      μ₁ ▷ f' ≫ (α_ p s f').hom ≫ p ◁ γ ≫ (α_ p f b).inv ≫ c ▷ b ≫ (α_ q g b).hom ≫ q ◁ ε =
        (α_ t p' f').hom ≫ t ◁ c' ≫ (α_ t q' g').inv ≫ μ₂ ▷ g' ≫ (α_ q i g').hom :=
  Iff.rfl

/-- Induced maps compose: the composite of two induced maps is induced by the pasted comparison
data. -/
theorem IsInducedCell.comp {x y z e h k e' h' k' e'' h'' k'' : B}
    {p : x ⟶ e} {q : x ⟶ h} {f : e ⟶ k} {g : h ⟶ k} {c : p ≫ f ⟶ q ≫ g}
    {p' : y ⟶ e'} {q' : y ⟶ h'} {f' : e' ⟶ k'} {g' : h' ⟶ k'} {c' : p' ≫ f' ⟶ q' ≫ g'}
    {p'' : z ⟶ e''} {q'' : z ⟶ h''} {f'' : e'' ⟶ k''} {g'' : h'' ⟶ k''}
    {c'' : p'' ≫ f'' ⟶ q'' ≫ g''} {t : x ⟶ y} {t' : y ⟶ z}
    {s : e ⟶ e'} {b : k ⟶ k'} {i : h ⟶ h'} {γ : s ≫ f' ⟶ f ≫ b} {ε : g ≫ b ⟶ i ≫ g'}
    {μ₁ : t ≫ p' ⟶ p ≫ s} {μ₂ : t ≫ q' ⟶ q ≫ i}
    {s' : e' ⟶ e''} {b' : k' ⟶ k''} {i' : h' ⟶ h''} {γ' : s' ≫ f'' ⟶ f' ≫ b'}
    {ε' : g' ≫ b' ⟶ i' ≫ g''} {μ₁' : t' ≫ p'' ⟶ p' ≫ s'} {μ₂' : t' ≫ q'' ⟶ q' ≫ i'}
    (H : IsInducedCell c c' t γ ε μ₁ μ₂) (H' : IsInducedCell c' c'' t' γ' ε' μ₁' μ₂') :
    IsInducedCell c c'' (t ≫ t')
      ((α_ s s' f'').hom ≫ s ◁ γ' ≫ (α_ s f' b').inv ≫ γ ▷ b' ≫ (α_ f b b').hom)
      ((α_ g b b').inv ≫ ε ▷ b' ≫ (α_ i g' b').hom ≫ i ◁ ε' ≫ (α_ i i' g'').inv)
      ((α_ t t' p'').hom ≫ t ◁ μ₁' ≫ (α_ t p' s').inv ≫ μ₁ ▷ s' ≫ (α_ p s s').hom)
      ((α_ t t' q'').hom ≫ t ◁ μ₂' ≫ (α_ t q' i').inv ≫ μ₂ ▷ i' ≫ (α_ q i i').hom) := by
  unfold IsInducedCell at H H' ⊢
  calc
    _ = 𝟙 _ ⊗≫ t ◁ (μ₁' ▷ f'') ⊗≫ (μ₁ ▷ (s' ≫ f'') ≫ (p ≫ s) ◁ γ') ⊗≫ p ◁ (γ ▷ b') ⊗≫
          (c ▷ b) ▷ b' ⊗≫ q ◁ (ε ▷ b') ⊗≫ q ◁ (i ◁ ε') ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ t ◁ (μ₁' ▷ f'') ⊗≫ ((t ≫ p') ◁ γ' ≫ μ₁ ▷ (f' ≫ b')) ⊗≫ p ◁ (γ ▷ b') ⊗≫
          (c ▷ b) ▷ b' ⊗≫ q ◁ (ε ▷ b') ⊗≫ q ◁ (i ◁ ε') ⊗≫ 𝟙 _ := by rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ t ◁ (μ₁' ▷ f'') ⊗≫ t ◁ (p' ◁ γ') ⊗≫
          (μ₁ ▷ f' ≫ (α_ p s f').hom ≫ p ◁ γ ≫ (α_ p f b).inv ≫ c ▷ b ≫ (α_ q g b).hom ≫
            q ◁ ε) ▷ b' ⊗≫ q ◁ (i ◁ ε') ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ t ◁ (μ₁' ▷ f'') ⊗≫ t ◁ (p' ◁ γ') ⊗≫
          ((α_ t p' f').hom ≫ t ◁ c' ≫ (α_ t q' g').inv ≫ μ₂ ▷ g' ≫ (α_ q i g').hom) ▷ b' ⊗≫
            q ◁ (i ◁ ε') ⊗≫ 𝟙 _ := by rw [H]
    _ = 𝟙 _ ⊗≫ t ◁ (μ₁' ▷ f'') ⊗≫ t ◁ (p' ◁ γ') ⊗≫ t ◁ (c' ▷ b') ⊗≫
          (μ₂ ▷ (g' ≫ b') ≫ (q ≫ i) ◁ ε') ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ t ◁ (μ₁' ▷ f'') ⊗≫ t ◁ (p' ◁ γ') ⊗≫ t ◁ (c' ▷ b') ⊗≫
          ((t ≫ q') ◁ ε' ≫ μ₂ ▷ (i' ≫ g'')) ⊗≫ 𝟙 _ := by rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ t ◁ (μ₁' ▷ f'' ≫ (α_ p' s' f'').hom ≫ p' ◁ γ' ≫ (α_ p' f' b').inv ≫ c' ▷ b' ≫
          (α_ q' g' b').hom ≫ q' ◁ ε') ⊗≫ μ₂ ▷ (i' ≫ g'') ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ t ◁ ((α_ t' p'' f'').hom ≫ t' ◁ c'' ≫ (α_ t' q'' g'').inv ≫ μ₂' ▷ g'' ≫
          (α_ q' i' g'').hom) ⊗≫ μ₂ ▷ (i' ≫ g'') ⊗≫ 𝟙 _ := by rw [H']
    _ = _ := by bicategory

/-- The comparison data of an induced map may be replaced along 2-cells `σ`, `τ`, `ι` that carry
`γ₁` to `γ₂` and `ε₁` to `ε₂`. -/
theorem IsInducedCell.change {x y e h k e' h' k' : B}
    {p : x ⟶ e} {q : x ⟶ h} {f : e ⟶ k} {g : h ⟶ k} {c : p ≫ f ⟶ q ≫ g}
    {p' : y ⟶ e'} {q' : y ⟶ h'} {f' : e' ⟶ k'} {g' : h' ⟶ k'} {c' : p' ≫ f' ⟶ q' ≫ g'}
    {t : x ⟶ y} {s₁ s₂ : e ⟶ e'} {b₁ b₂ : k ⟶ k'} {i₁ i₂ : h ⟶ h'}
    {γ₁ : s₁ ≫ f' ⟶ f ≫ b₁} {ε₁ : g ≫ b₁ ⟶ i₁ ≫ g'}
    {γ₂ : s₂ ≫ f' ⟶ f ≫ b₂} {ε₂ : g ≫ b₂ ⟶ i₂ ≫ g'}
    {μ₁ : t ≫ p' ⟶ p ≫ s₁} {μ₂ : t ≫ q' ⟶ q ≫ i₁} (H : IsInducedCell c c' t γ₁ ε₁ μ₁ μ₂)
    (σ : s₁ ⟶ s₂) (τ : b₁ ⟶ b₂) (ι : i₁ ⟶ i₂)
    (hγ : γ₁ ≫ f ◁ τ = σ ▷ f' ≫ γ₂) (hε : ε₁ ≫ ι ▷ g' = g ◁ τ ≫ ε₂) :
    IsInducedCell c c' t γ₂ ε₂ (μ₁ ≫ p ◁ σ) (μ₂ ≫ q ◁ ι) := by
  unfold IsInducedCell at H ⊢
  calc
    _ = μ₁ ▷ f' ⊗≫ p ◁ (σ ▷ f' ≫ γ₂) ⊗≫ c ▷ b₂ ⊗≫ q ◁ ε₂ := by bicategory
    _ = μ₁ ▷ f' ⊗≫ p ◁ (γ₁ ≫ f ◁ τ) ⊗≫ c ▷ b₂ ⊗≫ q ◁ ε₂ := by rw [hγ]
    _ = μ₁ ▷ f' ⊗≫ p ◁ γ₁ ⊗≫ ((p ≫ f) ◁ τ ≫ c ▷ b₂) ⊗≫ q ◁ ε₂ := by bicategory
    _ = μ₁ ▷ f' ⊗≫ p ◁ γ₁ ⊗≫ (c ▷ b₁ ≫ (q ≫ g) ◁ τ) ⊗≫ q ◁ ε₂ := by rw [whisker_exchange]
    _ = μ₁ ▷ f' ⊗≫ p ◁ γ₁ ⊗≫ c ▷ b₁ ⊗≫ q ◁ (g ◁ τ ≫ ε₂) := by bicategory
    _ = μ₁ ▷ f' ⊗≫ p ◁ γ₁ ⊗≫ c ▷ b₁ ⊗≫ q ◁ (ε₁ ≫ ι ▷ g') := by rw [hε]
    _ = (μ₁ ▷ f' ≫ (α_ p s₁ f').hom ≫ p ◁ γ₁ ≫ (α_ p f b₁).inv ≫ c ▷ b₁ ≫
          (α_ q g b₁).hom ≫ q ◁ ε₁) ⊗≫ q ◁ (ι ▷ g') := by bicategory
    _ = ((α_ t p' f').hom ≫ t ◁ c' ≫ (α_ t q' g').inv ≫ μ₂ ▷ g' ≫ (α_ q i₁ g').hom) ⊗≫
          q ◁ (ι ▷ g') := by rw [H]
    _ = _ := by bicategory

/-- Two maps induced by the same comparison data have isomorphic projections, compatibly with the
square of the target. This is the hypothesis of the uniqueness part of a 2-fibre product. -/
theorem IsInducedCell.unique {x y P e h k e' h' k' : B}
    {p : x ⟶ e} {q : x ⟶ h} {f : e ⟶ k} {g : h ⟶ k} {c : p ≫ f ⟶ q ≫ g}
    {r : y ⟶ P} {p' : P ⟶ e'} {q' : P ⟶ h'} {f' : e' ⟶ k'} {g' : h' ⟶ k'}
    {c' : p' ≫ f' ⟶ q' ≫ g'}
    {t₁ t₂ : x ⟶ y} {s : e ⟶ e'} {b : k ⟶ k'} {i : h ⟶ h'}
    {γ : s ≫ f' ⟶ f ≫ b} {ε : g ≫ b ⟶ i ≫ g'}
    {μ₁ : t₁ ≫ r ≫ p' ⟶ p ≫ s} {μ₂ : t₁ ≫ r ≫ q' ⟶ q ≫ i}
    {ν₁ : t₂ ≫ r ≫ p' ⟶ p ≫ s} {ν₂ : t₂ ≫ r ≫ q' ⟶ q ≫ i}
    [IsIso μ₁] [IsIso μ₂] [IsIso ν₁] [IsIso ν₂]
    (H₁ : IsInducedCell c ((α_ r p' f').hom ≫ r ◁ c' ≫ (α_ r q' g').inv) t₁ γ ε μ₁ μ₂)
    (H₂ : IsInducedCell c ((α_ r p' f').hom ≫ r ◁ c' ≫ (α_ r q' g').inv) t₂ γ ε ν₁ ν₂) :
    ∃ (m₁ : (t₁ ≫ r) ≫ p' ≅ (t₂ ≫ r) ≫ p') (m₂ : (t₁ ≫ r) ≫ q' ≅ (t₂ ≫ r) ≫ q'),
      m₁.hom ▷ f' ≫ (α_ (t₂ ≫ r) p' f').hom ≫ (t₂ ≫ r) ◁ c' ≫ (α_ (t₂ ≫ r) q' g').inv =
        (α_ (t₁ ≫ r) p' f').hom ≫ (t₁ ≫ r) ◁ c' ≫ (α_ (t₁ ≫ r) q' g').inv ≫ m₂.hom ▷ g' := by
  refine ⟨α_ t₁ r p' ≪≫ asIso μ₁ ≪≫ (asIso ν₁).symm ≪≫ (α_ t₂ r p').symm,
    α_ t₁ r q' ≪≫ asIso μ₂ ≪≫ (asIso ν₂).symm ≪≫ (α_ t₂ r q').symm, ?_⟩
  unfold IsInducedCell at H₁ H₂
  simp only [Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv]
  calc
    _ = (α_ t₁ r p').hom ▷ f' ≫ μ₁ ▷ f' ≫ inv ν₁ ▷ f' ≫
          ((α_ t₂ (r ≫ p') f').hom ≫ t₂ ◁ ((α_ r p' f').hom ≫ r ◁ c' ≫ (α_ r q' g').inv) ≫
            (α_ t₂ (r ≫ q') g').inv ≫ (ν₂ ≫ inv ν₂) ▷ g' ≫ (α_ t₂ r q').inv ▷ g') := by
        rw [IsIso.hom_inv_id]; bicategory
    _ = (α_ t₁ r p').hom ▷ f' ≫ μ₁ ▷ f' ≫ inv ν₁ ▷ f' ≫
          ((α_ t₂ (r ≫ p') f').hom ≫ t₂ ◁ ((α_ r p' f').hom ≫ r ◁ c' ≫ (α_ r q' g').inv) ≫
            (α_ t₂ (r ≫ q') g').inv ≫ ν₂ ▷ g' ≫ (α_ q i g').hom) ≫ (α_ q i g').inv ≫
            inv ν₂ ▷ g' ≫ (α_ t₂ r q').inv ▷ g' := by bicategory
    _ = (α_ t₁ r p').hom ▷ f' ≫ μ₁ ▷ f' ≫ inv ν₁ ▷ f' ≫
          (ν₁ ▷ f' ≫ (α_ p s f').hom ≫ p ◁ γ ≫ (α_ p f b).inv ≫ c ▷ b ≫ (α_ q g b).hom ≫
            q ◁ ε) ≫ (α_ q i g').inv ≫ inv ν₂ ▷ g' ≫ (α_ t₂ r q').inv ▷ g' := by rw [H₂]
    _ = (α_ t₁ r p').hom ▷ f' ≫ μ₁ ▷ f' ≫ (inv ν₁ ≫ ν₁) ▷ f' ≫
          ((α_ p s f').hom ≫ p ◁ γ ≫ (α_ p f b).inv ≫ c ▷ b ≫ (α_ q g b).hom ≫
            q ◁ ε) ≫ (α_ q i g').inv ≫ inv ν₂ ▷ g' ≫ (α_ t₂ r q').inv ▷ g' := by bicategory
    _ = (α_ t₁ r p').hom ▷ f' ≫ (μ₁ ▷ f' ≫
          (α_ p s f').hom ≫ p ◁ γ ≫ (α_ p f b).inv ≫ c ▷ b ≫ (α_ q g b).hom ≫
            q ◁ ε) ≫ (α_ q i g').inv ≫ inv ν₂ ▷ g' ≫ (α_ t₂ r q').inv ▷ g' := by
        rw [IsIso.inv_hom_id]; bicategory
    _ = _ := by rw [H₁]; bicategory

end HodgeAtoms.Stack
