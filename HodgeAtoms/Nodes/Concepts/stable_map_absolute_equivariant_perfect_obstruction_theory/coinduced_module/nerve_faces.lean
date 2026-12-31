module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Category.Basic
import Mathlib.Tactic.CategoryTheory.Reassoc

/-!
# Faces and degeneracies of the nerve of an action, in an arbitrary category
-/

public section

open CategoryTheory

universe v u

namespace HodgeAtoms

variable {C : Type u} [Category.{v} C]

/-- The faces of the triple product of an action in a category: `U` is the product of the group
`Γ` with `X` over `S`, `T` is the product of two copies of `Γ` with `X` over `S`, and `b`, `q`, `m`
send `(g, h, x)` to `(g, h x)`, `(h, x)` and `(g h, x)`. -/
structure ActionNerveFaces {S Γ X U T : C} (γ : Γ ⟶ S) (β : X ⟶ S) (g : U ⟶ Γ) (p a : U ⟶ X)
    (b q m : T ⟶ U) (mul : ∀ {W : C} (A B : W ⟶ Γ), A ≫ γ = B ≫ γ → (W ⟶ Γ)) : Prop where
  /-- The two projections to the base agree. -/
  g_base : g ≫ γ = p ≫ β
  /-- The action is a map over the base. -/
  a_base : a ≫ β = p ≫ β
  /-- Maps to the product are determined by their two coordinates. -/
  ext : ∀ {W : C} (s t : W ⟶ U), s ≫ g = t ≫ g → s ≫ p = t ≫ p → s = t
  /-- The point of `(g, h x)`. -/
  b_p : b ≫ p = q ≫ a
  /-- The point of `(g h, x)`. -/
  m_p : m ≫ p = q ≫ p
  /-- Acting by a product is acting twice. -/
  m_a : m ≫ a = b ≫ a
  /-- The group coordinate of `(g h, x)`. -/
  m_g : ∀ {W : C} (t : W ⟶ T) (h : (t ≫ b ≫ g) ≫ γ = (t ≫ q ≫ g) ≫ γ),
    t ≫ m ≫ g = mul (t ≫ b ≫ g) (t ≫ q ≫ g) h
  /-- Maps to the triple product with prescribed coordinates exist. -/
  triple : ∀ {W : C} (A B : W ⟶ Γ) (x : W ⟶ X), A ≫ γ = x ≫ β → B ≫ γ = x ≫ β →
    ∃ t : W ⟶ T, t ≫ b ≫ g = A ∧ t ≫ q ≫ g = B ∧ t ≫ q ≫ p = x
  /-- The multiplication is associative. -/
  assoc : ∀ {W : C} (A B D : W ⟶ Γ) (hAB : A ≫ γ = B ≫ γ) (hBD : B ≫ γ = D ≫ γ)
    (h₁ : mul A B hAB ≫ γ = D ≫ γ) (h₂ : A ≫ γ = mul B D hBD ≫ γ),
    mul (mul A B hAB) D h₁ = mul A (mul B D hBD) h₂

namespace ActionNerveFaces

variable {S Γ X U T : C} {γ : Γ ⟶ S} {β : X ⟶ S} {g : U ⟶ Γ} {p a : U ⟶ X} {b q m : T ⟶ U}
  {mul : ∀ {W : C} (A B : W ⟶ Γ), A ≫ γ = B ≫ γ → (W ⟶ Γ)}

/-- The group coordinates of the two outer faces have the same image in the base. -/
theorem base_eq (N : ActionNerveFaces γ β g p a b q m mul) {W : C} (t : W ⟶ T) :
    (t ≫ b ≫ g) ≫ γ = (t ≫ q ≫ g) ≫ γ := by
  simp only [Category.assoc, N.g_base, reassoc_of% N.b_p, N.a_base]

/-- The group coordinate of `(g h, x)` when those of the two outer faces are known. -/
theorem m_g_of_eq (N : ActionNerveFaces γ β g p a b q m mul) {W : C} (t : W ⟶ T) {A B : W ⟶ Γ}
    (hA : t ≫ b ≫ g = A) (hB : t ≫ q ≫ g = B) (h : A ≫ γ = B ≫ γ) :
    t ≫ m ≫ g = mul A B h := by
  subst hA hB
  exact N.m_g t h

/-- The three further maps from the quadruple product to the triple product, with their
simplicial identities. -/
theorem exists_quadruple (N : ActionNerveFaces γ β g p a b q m mul) {Q : C} (r : Q ⟶ T)
    (g₀ : Q ⟶ Γ) (h₀ : g₀ ≫ γ = r ≫ (b ≫ a) ≫ β) :
    ∃ m' b' n : Q ⟶ T, r ≫ b = b' ≫ q ∧ r ≫ m = m' ≫ q ∧ m' ≫ b = b' ≫ b ∧ b' ≫ m = n ≫ b ∧
      n ≫ q = r ≫ q ∧ n ≫ m = m' ≫ m ∧ (m' ≫ b) ≫ g = g₀ := by
  have hS : g₀ ≫ γ = (r ≫ q ≫ p) ≫ β := by
    rw [h₀]
    simp only [Category.assoc, N.a_base, reassoc_of% N.b_p]
  obtain ⟨m', m₁, m₂, m₃⟩ := N.triple g₀ (r ≫ m ≫ g) (r ≫ q ≫ p) hS
    (by simp only [Category.assoc, N.g_base, reassoc_of% N.m_p])
  obtain ⟨b', b₁, b₂, b₃⟩ := N.triple g₀ (r ≫ b ≫ g) (r ≫ q ≫ a)
    (by rw [hS]; simp only [Category.assoc, N.a_base])
    (by simp only [Category.assoc, N.g_base, reassoc_of% N.b_p])
  obtain ⟨n, n₁, n₂, n₃⟩ := N.triple (b' ≫ m ≫ g) (r ≫ q ≫ g) (r ≫ q ≫ p)
    (by
      simp only [Category.assoc, N.g_base, reassoc_of% N.m_p]
      rw [reassoc_of% b₃, N.a_base])
    (by simp only [Category.assoc, N.g_base])
  have e₁ : r ≫ b = b' ≫ q :=
    N.ext _ _ (by simp only [Category.assoc, b₂]) (by simp only [Category.assoc, b₃, N.b_p])
  have e₂ : r ≫ m = m' ≫ q :=
    N.ext _ _ (by simp only [Category.assoc, m₂]) (by simp only [Category.assoc, m₃, N.m_p])
  have e₅ : n ≫ q = r ≫ q :=
    N.ext _ _ (by simp only [Category.assoc, n₂]) (by simp only [Category.assoc, n₃])
  have e₃ : m' ≫ b = b' ≫ b := N.ext _ _ (by simp only [Category.assoc, m₁, b₁]) (by
    simp only [Category.assoc, N.b_p]
    rw [← reassoc_of% e₂, ← reassoc_of% e₁, N.m_a])
  have e₄ : b' ≫ m = n ≫ b := N.ext _ _ (by simp only [Category.assoc, n₁]) (by
    simp only [Category.assoc, N.b_p, N.m_p, b₃]
    rw [reassoc_of% e₅])
  refine ⟨m', b', n, e₁, e₂, e₃, e₄, e₅, N.ext _ _ ?_ ?_, by rw [Category.assoc, m₁]⟩
  · have hbr := N.base_eq r
    have hb' := N.m_g_of_eq b' b₁ b₂ ((congrArg (· ≫ γ) b₁).symm.trans
      ((N.base_eq b').trans (congrArg (· ≫ γ) b₂)))
    have hr := N.m_g r hbr
    have hm' := N.m_g_of_eq m' m₁ (m₂.trans hr) ((congrArg (· ≫ γ) m₁).symm.trans
      ((N.base_eq m').trans (congrArg (· ≫ γ) (m₂.trans hr))))
    have hn := N.m_g_of_eq n (n₁.trans hb') n₂ ((congrArg (· ≫ γ) (n₁.trans hb')).symm.trans
      ((N.base_eq n).trans (congrArg (· ≫ γ) n₂)))
    rw [Category.assoc, Category.assoc, hn, hm']
    exact N.assoc _ _ _ _ _ _ _
  · simp only [Category.assoc, N.m_p, n₃, m₃]

/-- The maps `(g, 1, x)`, `(g⁻¹, g, x)` and `(g, g⁻¹, g x)` from the action product to the triple
product, with their faces. -/
theorem exists_degeneracies (N : ActionNerveFaces γ β g p a b q m mul)
    (one : S ⟶ Γ) (one_base : one ≫ γ = 𝟙 S) (inv : Γ ⟶ Γ) (inv_base : inv ≫ γ = γ)
    (mul_one : ∀ {W : C} (A : W ⟶ Γ) (t : W ⟶ S) (h : A ≫ γ = (t ≫ one) ≫ γ),
      mul A (t ≫ one) h = A)
    (inv_mul : ∀ {W : C} (A : W ⟶ Γ) (h : (A ≫ inv) ≫ γ = A ≫ γ),
      mul (A ≫ inv) A h = (A ≫ γ) ≫ one)
    (mul_inv : ∀ {W : C} (A : W ⟶ Γ) (h : A ≫ γ = (A ≫ inv) ≫ γ),
      mul A (A ≫ inv) h = (A ≫ γ) ≫ one)
    (e : X ⟶ U) (e_g : e ≫ g = β ≫ one) (e_p : e ≫ p = 𝟙 X) (e_a : e ≫ a = 𝟙 X) :
    ∃ (s₀ s₁ s₂ : U ⟶ T) (i : U ⟶ U),
      (s₀ ≫ q = p ≫ e ∧ s₀ ≫ b = 𝟙 U ∧ s₀ ≫ m = 𝟙 U) ∧
      (s₁ ≫ q = 𝟙 U ∧ s₁ ≫ b = i ∧ s₁ ≫ m = p ≫ e) ∧
      (s₂ ≫ q = i ∧ s₂ ≫ b = 𝟙 U ∧ s₂ ≫ m = a ≫ e) ∧ i ≫ p = a ∧ i ≫ a = p := by
  obtain ⟨s₀, x₁, x₂, x₃⟩ := N.triple g ((p ≫ β) ≫ one) p N.g_base
    (by simp only [Category.assoc, one_base, Category.comp_id])
  obtain ⟨s₁, y₁, y₂, y₃⟩ := N.triple (g ≫ inv) g p
    (by rw [Category.assoc, inv_base, N.g_base]) N.g_base
  obtain ⟨s₂, z₁, z₂, z₃⟩ := N.triple g (g ≫ inv) a (N.g_base.trans N.a_base.symm)
    (by rw [Category.assoc, inv_base, N.g_base, N.a_base])
  have q₀ : s₀ ≫ q = p ≫ e := N.ext _ _
    (by simp only [Category.assoc, x₂, e_g])
    (by simp only [Category.assoc, x₃, e_p, Category.comp_id])
  have q₁ : s₁ ≫ q = 𝟙 U := N.ext _ _
    (by simp only [Category.assoc, y₂, Category.id_comp])
    (by simp only [Category.assoc, y₃, Category.id_comp])
  have m₁ : s₁ ≫ m = p ≫ e := N.ext _ _
    (by
      rw [Category.assoc, N.m_g_of_eq s₁ y₁ y₂ (by rw [Category.assoc, inv_base]), inv_mul,
        N.g_base, Category.assoc, Category.assoc, e_g])
    (by simp only [Category.assoc, N.m_p, y₃, e_p, Category.comp_id])
  have ip : (s₁ ≫ b) ≫ p = a := by
    rw [Category.assoc, N.b_p, reassoc_of% q₁]
  have ia : (s₁ ≫ b) ≫ a = p := by
    rw [Category.assoc, ← N.m_a, reassoc_of% m₁, e_a, Category.comp_id]
  have q₂ : s₂ ≫ q = s₁ ≫ b := N.ext _ _
    (by simp only [Category.assoc, z₂, y₁]) (by rw [ip, Category.assoc, z₃])
  refine ⟨s₀, s₁, s₂, s₁ ≫ b, ⟨q₀, N.ext _ _ ?_ ?_, N.ext _ _ ?_ ?_⟩, ⟨q₁, rfl, m₁⟩,
    ⟨q₂, N.ext _ _ ?_ ?_, N.ext _ _ ?_ ?_⟩, ip, ia⟩
  · simp only [Category.assoc, x₁, Category.id_comp]
  · rw [Category.assoc, N.b_p, reassoc_of% q₀, e_a, Category.comp_id, Category.id_comp]
  · rw [Category.assoc, N.m_g_of_eq s₀ x₁ x₂ (by
      simp only [Category.assoc, one_base, Category.comp_id, N.g_base]), mul_one, Category.id_comp]
  · simp only [Category.assoc, N.m_p, x₃, Category.id_comp]
  · simp only [Category.assoc, z₁, Category.id_comp]
  · rw [Category.assoc, N.b_p, reassoc_of% q₂, ← Category.assoc, ia, Category.id_comp]
  · rw [Category.assoc, N.m_g_of_eq s₂ z₁ z₂ (by rw [Category.assoc, inv_base]), mul_inv,
      N.g_base, Category.assoc, Category.assoc, e_g, ← Category.assoc, ← Category.assoc, N.a_base]
  · simp only [Category.assoc, N.m_p, z₃, e_p, Category.comp_id]

end ActionNerveFaces

end HodgeAtoms
