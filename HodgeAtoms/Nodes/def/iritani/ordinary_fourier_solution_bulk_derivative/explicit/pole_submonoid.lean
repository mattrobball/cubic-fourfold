module

public import Mathlib.Algebra.Group.Submonoid.Operations
public import Mathlib.Algebra.Order.Monoid.Prod
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Prod.Lex
public import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.lex_min
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.explicit.cone_order
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.values.finite_cone

public section

open scoped Classical

namespace HodgeAtoms

variable {Λ J : Type} [AddCommGroup Λ] [LinearOrder J] (cone : AddSubmonoid Λ)
  (ρ : Λ × (J →₀ ℕ) →+ ℝ)
  (hρpos : ∀ l m, l ∈ cone → (l ≠ 0 ∨ m ≠ 0) → 0 < ρ (l, m))
  (hρfin : ∀ B : ℝ, {p : Λ × (J →₀ ℕ) | p.1 ∈ cone ∧ ρ p ≤ B}.Finite)

include hρpos hρfin in
/-- A submonoid of the exponents with a Laurent variable, with finitely many decompositions into
nonzero elements, which contains every exponent over the cone above a given pole bound `bound` and,
after a translation in the Laurent variable, every exponent over the cone above a second bound
`low`. -/
theorem exists_poleConeSubmonoid (bound : Λ → (J →₀ ℕ) → ℕ) (hbound0 : bound 0 0 = 0)
    (low : Λ → (J →₀ ℕ) → ℤ) :
    ∃ (A : AddSubmonoid ((Λ × ℤ) × (J →₀ ℕ))) (c₀ : ℕ),
      (∀ x ∈ A, {fs : List ((Λ × ℤ) × (J →₀ ℕ)) |
        (∀ y ∈ fs, y ∈ A ∧ y ≠ 0) ∧ fs.sum = x}.Finite) ∧
      (∀ l k m, ((l, k), m) ∈ A → l ∈ cone) ∧
      (∀ l m, ∃ lo : ℤ, ∀ k < lo, ((l, k), m) ∉ A) ∧
      (∀ l ∈ cone, ∀ (k : ℤ) m, -(bound l m : ℤ) ≤ k → ((l, k), m) ∈ A) ∧
      ∀ l ∈ cone, ∀ (k : ℤ) m, low l m ≤ k - c₀ → ((l, k), m) ∈ A := by
  let φ : Λ →+ ℝ := ρ.comp (AddMonoidHom.inl Λ (J →₀ ℕ))
  have hφpos : ∀ l ∈ cone, l ≠ 0 → 0 < φ l := fun l hl h => hρpos l 0 hl (Or.inl h)
  have hφfin : ∀ C : ℝ, {l | l ∈ cone ∧ φ l ≤ C}.Finite := fun C =>
    ((hρfin C).image Prod.fst).subset fun l hl => ⟨(l, 0), hl, rfl⟩
  obtain ⟨g, hg0, hgle, hgadd⟩ := exists_superadditive_majorant (cone.prod (⊤ : AddSubmonoid (J →₀ ℕ)))
    ρ (fun x hx h => hρpos x.1 x.2 (AddSubmonoid.mem_prod.mp hx).1
      (not_and_or.mp fun h' => h (Prod.ext h'.1 h'.2)))
    (fun x hx => finite_lists_prod_cone cone φ hφpos hφfin x hx)
    fun p => max (bound p.1 p.2) (-(low p.1 p.2)).toNat
  have hmem : ∀ l ∈ cone, ∀ m : J →₀ ℕ, (l, m) ∈ cone.prod (⊤ : AddSubmonoid (J →₀ ℕ)) :=
    fun l hl m => AddSubmonoid.mem_prod.mpr ⟨hl, trivial⟩
  let bd : Λ → (J →₀ ℕ) → ℕ := fun l m => g (l, m)
  let A : AddSubmonoid ((Λ × ℤ) × (J →₀ ℕ)) := poleConeSubmonoid cone bd
    (fun l hl l' hl' m m' => hgadd _ (hmem l hl m) _ (hmem l' hl' m')) hg0
  have hA : ∀ y, y ∈ A ↔ y.1.1 ∈ cone ∧ -(bd y.1.1 y.2 : ℤ) ≤ y.1.2 := fun y =>
    poleConeSubmonoid_mem cone bd _ hg0 y
  refine ⟨A, (-(low 0 0)).toNat, fun x hx => finite_lists_pole_cone cone bd _ hg0 φ hφpos hφfin x hx,
    fun l k m h => ((hA _).mp h).1, fun l m => ⟨-(bd l m : ℤ), fun k hk h =>
      absurd hk (not_lt.mpr ((hA _).mp h).2)⟩, fun l hl k m hk => (hA _).mpr ⟨hl, ?_⟩,
    fun l hl k m hk => (hA _).mpr ⟨hl, ?_⟩⟩
  · show -(bd l m : ℤ) ≤ k
    by_cases h : (l, m) = 0
    · have h1 : bound l m = 0 := by
        rw [show l = 0 from congrArg Prod.fst h, show m = 0 from congrArg Prod.snd h, hbound0]
      rw [h1] at hk
      omega
    · have h1 : bound l m ≤ bd l m := (le_max_left _ _).trans (hgle _ (hmem l hl m) h)
      omega
  · show -(bd l m : ℤ) ≤ k
    by_cases h : (l, m) = 0
    · have h2 : low l m = low 0 0 := by
        rw [show l = 0 from congrArg Prod.fst h, show m = 0 from congrArg Prod.snd h]
      rw [h2] at hk
      omega
    · have h1 : (-(low l m)).toNat ≤ bd l m := (le_max_right _ _).trans (hgle _ (hmem l hl m) h)
      omega

include hρpos hρfin in
/-- The exponents over a cone, ordered by the energy first and then by the Laurent exponent: the order
is positive on the nonzero exponents of nonnegative energy type, and every nonempty set over the cone
with bounded poles has a least element. -/
theorem exists_poleConeOrder :
    ∃ ρ' : (Λ × ℤ) × (J →₀ ℕ) →+ (ℝ ×ₗ ℤ),
      (∀ l (k : ℤ) m, l ∈ cone → ((l ≠ 0 ∨ m ≠ 0) ∨ 0 < k) → 0 < ρ' ((l, k), m)) ∧
      ∀ U : Set ((Λ × ℤ) × (J →₀ ℕ)), U.Nonempty → (∀ s ∈ U, s.1.1 ∈ cone) →
        (∀ l m, ∃ lo : ℤ, ∀ k < lo, ((l, k), m) ∉ U) → ∃ s₀ ∈ U, ∀ s ∈ U, ρ' s₀ ≤ ρ' s := by
  let ρ' : (Λ × ℤ) × (J →₀ ℕ) →+ (ℝ ×ₗ ℤ) :=
    { toFun := fun p => toLex (ρ (p.1.1, p.2), p.1.2)
      map_zero' := by
        change toLex (ρ 0, (0 : ℤ)) = 0
        rw [map_zero]
        rfl
      map_add' := fun p q => by
        change toLex (ρ ((p.1.1, p.2) + (q.1.1, q.2)), p.1.2 + q.1.2) = _
        rw [map_add]
        rfl }
  have hlt : ∀ (x : ℝ) (k : ℤ), 0 < x ∨ (x = 0 ∧ 0 < k) → (0 : ℝ ×ₗ ℤ) < toLex (x, k) := by
    intro x k hx
    refine Prod.Lex.toLex_lt_toLex.mpr ?_
    rcases hx with hx | ⟨hx, hk⟩
    · exact Or.inl hx
    · exact Or.inr ⟨hx.symm, hk⟩
  refine ⟨ρ', fun l k m hl h => hlt _ _ ?_, fun U hU hUc hUlow => ?_⟩
  · by_cases h0 : l ≠ 0 ∨ m ≠ 0
    · exact Or.inl (hρpos l m hl h0)
    · refine Or.inr ⟨?_, h.resolve_left h0⟩
      rw [not_or, not_not, not_not] at h0
      show ρ (l, m) = 0
      rw [h0.1, h0.2]
      exact map_zero ρ
  · obtain ⟨⟨u₁, u₂⟩, hu⟩ := hU
    let χ : Λ × ℤ → (J →₀ ℕ) → ℕ := fun l m => if (l, m) ∈ U then 1 else 0
    have hχ : ∀ l m, χ l m ≠ 0 ↔ (l, m) ∈ U := fun l m => by
      show (if (l, m) ∈ U then 1 else 0) ≠ 0 ↔ _
      by_cases h : (l, m) ∈ U
      · rw [if_pos h]
        exact ⟨fun _ => h, fun _ => Nat.one_ne_zero⟩
      · rw [if_neg h]
        exact ⟨fun h' => absurd rfl h', fun h' => absurd h' h⟩
    have hs1 : ∀ l m, χ l m ≠ 0 → (l.1, m) ∈ {p : Λ × (J →₀ ℕ) | p.1 ∈ cone} := fun l m h =>
      hUc _ ((hχ l m).mp h)
    have hs2 : ∀ l m, ∃ lo : ℤ, ∀ k < lo, χ (l, k) m = 0 := fun l m => by
      obtain ⟨lo, hlo⟩ := hUlow l m
      exact ⟨lo, fun k hk => not_not.mp fun h => hlo k hk ((hχ (l, k) m).mp h)⟩
    obtain ⟨l₀, m₀, h₀, hmin⟩ := exists_lexMin_supportIndex (fun p => ρ p) _ hρfin χ hs1 hs2 u₁ u₂
      ((hχ _ _).mpr hu)
    exact ⟨(l₀, m₀), (hχ _ _).mp h₀, fun t ht => hmin t.1 t.2 ((hχ _ _).mpr ht)⟩

end HodgeAtoms
