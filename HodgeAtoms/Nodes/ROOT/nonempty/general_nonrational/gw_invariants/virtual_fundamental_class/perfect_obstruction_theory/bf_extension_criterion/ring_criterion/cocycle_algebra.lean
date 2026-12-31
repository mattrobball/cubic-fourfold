module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Module.Basic
public import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.LinearCombination

/-!
# Lifting sections along a square-zero surjection by a cocycle

The degree one part of the standard polynomial resolution of a surjection `A' → R` carries a
function `G` with values in an `R`-module, additive and satisfying the Leibniz rule, that vanishes
on the boundaries of degree two generators. If its pullback along a square to `A → B` is the
boundary of a function `h` in degree zero, then the equation `G [a] + h [b] = 0` on pairs with
`φ' a = β b` is stable under sums and products and holds for the images of elements of `A`.
-/

public section

namespace HodgeAtoms.Stack.CocycleAlgebra

variable {A B A' R P₀ P₀' P₁' E : Type*} [CommRing A] [CommRing B] [CommRing A'] [CommRing R]
  [CommRing P₀] [CommRing P₀'] [CommRing P₁'] [AddCommGroup E] [Module R E]
  {φ : A →+* B} {φ' : A' →+* R} {α : A →+* A'} {β : B →+* R}
  {c : A → P₀} {x : B → P₀} {ε : P₀ →+* B}
  {c' : A' →+* P₀'} {x' : R → P₀'} {ε' : P₀' →+* R}
  {μ : P₀ →+* P₀'} {X' : P₀' → P₁'} {d₀ d₁ : P₁' →+* P₀'} {ε₁ : P₁' →+* R}
  {G : P₁' → E} {h : P₀ → E}

/-- The defect of additivity of `G` on degree zero sections. -/
theorem cocycle_add (hεc' : ∀ a, ε' (c' a) = φ' a)
    (hd₀ : ∀ y, d₀ (X' y) = y) (hd₁ : ∀ y, d₁ (X' y) = x' (ε' y))
    (hGadd : ∀ u v, G (u + v) = G u + G v)
    (hG : ∀ u, G u = G (X' (d₀ u)) - G (X' (d₁ u))) (a₁ a₂ : A') :
    G (X' (c' (a₁ + a₂))) =
      G (X' (c' a₁)) + G (X' (c' a₂)) + G (X' (x' (φ' a₁) + x' (φ' a₂))) := by
  have e := hG (X' (c' a₁) + X' (c' a₂))
  rw [hGadd, map_add, map_add, hd₀, hd₀, hd₁, hd₁, hεc', hεc', ← map_add c'] at e
  exact (sub_eq_iff_eq_add.mp e.symm)

/-- The defect of the Leibniz rule of `G` on degree zero sections. -/
theorem cocycle_mul (hεc' : ∀ a, ε' (c' a) = φ' a)
    (hd₀ : ∀ y, d₀ (X' y) = y) (hd₁ : ∀ y, d₁ (X' y) = x' (ε' y))
    (hε₁ : ∀ y, ε₁ (X' y) = ε' y)
    (hGmul : ∀ u v, G (u * v) = ε₁ u • G v + ε₁ v • G u)
    (hG : ∀ u, G u = G (X' (d₀ u)) - G (X' (d₁ u))) (a₁ a₂ : A') :
    G (X' (c' (a₁ * a₂))) =
      φ' a₁ • G (X' (c' a₂)) + φ' a₂ • G (X' (c' a₁)) +
        G (X' (x' (φ' a₁) * x' (φ' a₂))) := by
  have e := hG (X' (c' a₁) * X' (c' a₂))
  rw [hGmul, map_mul, map_mul, hd₀, hd₀, hd₁, hd₁, hε₁, hε₁, hεc', hεc', ← map_mul c'] at e
  exact (sub_eq_iff_eq_add.mp e.symm)

/-- Adding an element of the kernel changes the value of `G` by a translate of its value. -/
theorem cocycle_add_ker (hεc' : ∀ a, ε' (c' a) = φ' a)
    (hd₀ : ∀ y, d₀ (X' y) = y) (hd₁ : ∀ y, d₁ (X' y) = x' (ε' y))
    (hGadd : ∀ u v, G (u + v) = G u + G v)
    (hG : ∀ u, G u = G (X' (d₀ u)) - G (X' (d₁ u))) (a j : A') (hj : φ' j = 0) :
    G (X' (c' (a + j))) = G (X' (c' a)) + (G (X' (c' j)) - G (X' (c' 0))) := by
  have e₁ := cocycle_add hεc' hd₀ hd₁ hGadd hG a j
  have e₂ := cocycle_add hεc' hd₀ hd₁ hGadd hG a 0
  rw [hj] at e₁
  rw [add_zero, map_zero φ'] at e₂
  have e₃ : G (X' (x' (φ' a) + x' 0)) = - G (X' (c' 0)) := by
    have := congrArg (fun t => t - G (X' (c' a)) - G (X' (c' 0))) e₂
    simp only [sub_self, zero_sub] at this
    rw [this]
    abel
  rw [e₁, e₃]
  abel

/-- The equation `G [a] + h [b] = 0` is stable under sums. -/
theorem lift_add (hεc' : ∀ a, ε' (c' a) = φ' a) (hεx : ∀ b, ε (x b) = b)
    (hμx : ∀ b, μ (x b) = x' (β b))
    (hd₀ : ∀ y, d₀ (X' y) = y) (hd₁ : ∀ y, d₁ (X' y) = x' (ε' y))
    (hGadd : ∀ u v, G (u + v) = G u + G v)
    (hG : ∀ u, G u = G (X' (d₀ u)) - G (X' (d₁ u)))
    (hadd : ∀ u v, h (u + v) = h u + h v)
    (hGh : ∀ y, G (X' (μ y)) = h y - h (x (ε y)))
    {a₁ a₂ : A'} {b₁ b₂ : B} (e₁ : φ' a₁ = β b₁) (e₂ : φ' a₂ = β b₂)
    (h₁ : G (X' (c' a₁)) + h (x b₁) = 0) (h₂ : G (X' (c' a₂)) + h (x b₂) = 0) :
    G (X' (c' (a₁ + a₂))) + h (x (b₁ + b₂)) = 0 := by
  have e := hGh (x b₁ + x b₂)
  rw [map_add, map_add, hμx, hμx, hεx, hεx, hadd] at e
  rw [cocycle_add hεc' hd₀ hd₁ hGadd hG, e₁, e₂, e]
  calc _ = (G (X' (c' a₁)) + h (x b₁)) + (G (X' (c' a₂)) + h (x b₂)) := by abel
    _ = 0 := by rw [h₁, h₂, add_zero]

/-- The equation `G [a] + h [b] = 0` is stable under products. -/
theorem lift_mul (hεc' : ∀ a, ε' (c' a) = φ' a) (hεx : ∀ b, ε (x b) = b)
    (hμx : ∀ b, μ (x b) = x' (β b))
    (hd₀ : ∀ y, d₀ (X' y) = y) (hd₁ : ∀ y, d₁ (X' y) = x' (ε' y))
    (hε₁ : ∀ y, ε₁ (X' y) = ε' y)
    (hGmul : ∀ u v, G (u * v) = ε₁ u • G v + ε₁ v • G u)
    (hG : ∀ u, G u = G (X' (d₀ u)) - G (X' (d₁ u)))
    (hmul : ∀ u v, h (u * v) = β (ε u) • h v + β (ε v) • h u)
    (hGh : ∀ y, G (X' (μ y)) = h y - h (x (ε y)))
    {a₁ a₂ : A'} {b₁ b₂ : B} (e₁ : φ' a₁ = β b₁) (e₂ : φ' a₂ = β b₂)
    (h₁ : G (X' (c' a₁)) + h (x b₁) = 0) (h₂ : G (X' (c' a₂)) + h (x b₂) = 0) :
    G (X' (c' (a₁ * a₂))) + h (x (b₁ * b₂)) = 0 := by
  have e := hGh (x b₁ * x b₂)
  rw [map_mul, map_mul, hμx, hμx, hεx, hεx, hmul, hεx, hεx] at e
  rw [cocycle_mul hεc' hd₀ hd₁ hε₁ hGmul hG, e₁, e₂, e]
  calc _ = β b₁ • (G (X' (c' a₂)) + h (x b₂)) + β b₂ • (G (X' (c' a₁)) + h (x b₁)) := by
        rw [smul_add, smul_add]; abel
    _ = 0 := by rw [h₁, h₂, smul_zero, smul_zero, add_zero]

/-- The equation `G [a] + h [b] = 0` holds for the images of an element of the base ring. -/
theorem lift_const (hεc : ∀ t, ε (c t) = φ t) (hμc : ∀ t, μ (c t) = c' (α t))
    (hc : ∀ t, h (c t) = 0) (hGh : ∀ y, G (X' (μ y)) = h y - h (x (ε y))) (t : A) :
    G (X' (c' (α t))) + h (x (φ t)) = 0 := by
  have e := hGh (c t)
  rw [hμc, hc, hεc, zero_sub] at e
  rw [e, neg_add_cancel]

/-- A lift of `β b` along `φ'` can be corrected by an element of the kernel so that it satisfies
the equation `G [a] + h [b] = 0`. -/
theorem exists_lift {J N : Type*} [AddCommGroup J] [AddCommGroup N] {ι : J →+ E} {d : E →+ N}
    {m : J → A'} (hεc' : ∀ a, ε' (c' a) = φ' a)
    (hd₀ : ∀ y, d₀ (X' y) = y) (hd₁ : ∀ y, d₁ (X' y) = x' (ε' y))
    (hGadd : ∀ u v, G (u + v) = G u + G v)
    (hG : ∀ u, G u = G (X' (d₀ u)) - G (X' (d₁ u)))
    (hker : ∀ e, d e = 0 → ∃ t, ι t = e) (hm : ∀ t, φ' (m t) = 0)
    (hι : ∀ t, ι t = G (X' (c' (m t))) - G (X' (c' 0)))
    {a : A'} {b : B} (e : φ' a = β b) (hd : d (G (X' (c' a)) + h (x b)) = 0) :
    ∃ a' : A', φ' a' = β b ∧ G (X' (c' a')) + h (x b) = 0 := by
  obtain ⟨t, ht⟩ := hker _ hd
  refine ⟨a + m (-t), by rw [map_add, hm, add_zero, e], ?_⟩
  rw [cocycle_add_ker hεc' hd₀ hd₁ hGadd hG a _ (hm _), ← hι, map_neg, ht]
  abel

/-- The solution of the equation `G [a] + h [b] = 0` among the lifts of `β b` is unique. -/
theorem lift_unique {J : Type*} [AddCommGroup J] {ι : J →+ E} {m : J → A'}
    (hεc' : ∀ a, ε' (c' a) = φ' a)
    (hd₀ : ∀ y, d₀ (X' y) = y) (hd₁ : ∀ y, d₁ (X' y) = x' (ε' y))
    (hGadd : ∀ u v, G (u + v) = G u + G v)
    (hG : ∀ u, G u = G (X' (d₀ u)) - G (X' (d₁ u)))
    (hιinj : Function.Injective ι) (hm₀ : m 0 = 0) (hker : ∀ j, φ' j = 0 → ∃ t, m t = j)
    (hι : ∀ t, ι t = G (X' (c' (m t))) - G (X' (c' 0)))
    {a₁ a₂ : A'} {b : B} (e₁ : φ' a₁ = β b) (e₂ : φ' a₂ = β b)
    (h₁ : G (X' (c' a₁)) + h (x b) = 0) (h₂ : G (X' (c' a₂)) + h (x b) = 0) : a₁ = a₂ := by
  obtain ⟨t, ht⟩ := hker (a₁ - a₂) (by rw [map_sub, e₁, e₂, sub_self])
  have e := cocycle_add_ker hεc' hd₀ hd₁ hGadd hG a₂ (a₁ - a₂) (by rw [map_sub, e₁, e₂, sub_self])
  rw [add_sub_cancel, ← ht, ← hι, add_right_cancel (h₁.trans h₂.symm)] at e
  have h₀ : ι t = ι 0 := by
    rw [map_zero]
    exact left_eq_add.mp e
  have h₃ : a₁ - a₂ = 0 := by rw [← ht, hιinj h₀, hm₀]
  exact sub_eq_zero.mp h₃

end HodgeAtoms.Stack.CocycleAlgebra
