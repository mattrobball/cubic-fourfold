module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Topology.Constructions
public import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic.Linarith

public section

namespace HodgeAtoms

/-- Points of a space `P` carry sets `occ x` of integer weights, each weight occurring on an open
set. Suppose the least weight of a nonfixed point is the rank of the component of its limit, and is
a lower bound for all ranks if the point has no limit; and suppose the points without a limit form
an open set. Then the points with a limit in a component of rank above `r` form a closed set. -/
@[blueprint "strata_closed_of_weights"]
theorem isClosed_strata_of_weights {P Zt Comp : Type*} [TopologicalSpace P] (Fixed : Set P)
    (mk : Fixed → Comp) (χ : Comp → ℤ) (e : Zt → Comp) (w : Zt → ℤ) (occ : P → Set ℤ)
    (Lim : P → P → Prop) (hχ : ∀ z, χ (e z) = w z)
    (hocc : ∀ b, IsOpen {x | b ∈ occ x})
    (hno : IsOpen {x | ¬∃ y, Lim x y})
    (hfixedWt : ∀ y (hy : y ∈ Fixed), ∃ z, e z = mk ⟨y, hy⟩ ∧ occ y = {w z})
    (hleast : ∀ x, x ∉ Fixed → ∃ b₀ : ℤ, IsLeast (occ x) b₀ ∧
      (∀ y, Lim x y → ∃ hy : y ∈ Fixed, ∃ z, e z = mk ⟨y, hy⟩ ∧ w z = b₀) ∧
      ∀ z, (¬∃ y, Lim x y) → b₀ ≤ w z)
    (hself : ∀ y, y ∈ Fixed → Lim y y)
    (huniq : ∀ x y z, Lim x y → Lim x z → y = z) (r : ℤ) :
    IsClosed (⋃ F, ⋃ (_ : r < χ F), {x | ∃ y : Fixed, mk y = F ∧ Lim x y.val}) := by
  have hmem : ∀ x, (x ∈ ⋃ F, ⋃ (_ : r < χ F), {x | ∃ y : Fixed, mk y = F ∧ Lim x y.val}) ↔
      ∃ y : Fixed, r < χ (mk y) ∧ Lim x y.val := by
    intro x
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨F, hF, y, rfl, hy⟩
      exact ⟨y, hF, hy⟩
    · rintro ⟨y, hF, hy⟩
      exact ⟨mk y, hF, y, rfl, hy⟩
  have hrank : ∀ (y : P) (hy : y ∈ Fixed) (z : Zt), e z = mk ⟨y, hy⟩ →
      χ (mk ⟨y, hy⟩) = w z := fun y hy z hz => by rw [← hz]; exact hχ z
  -- the weight of the limit is the least weight
  have hlim : ∀ x y, Lim x y → ∃ hy : y ∈ Fixed, IsLeast (occ x) (χ (mk ⟨y, hy⟩)) := by
    intro x y hxy
    by_cases hx : x ∈ Fixed
    · obtain rfl : x = y := huniq x x y (hself x hx) hxy
      obtain ⟨z, hz, ho⟩ := hfixedWt x hx
      refine ⟨hx, ?_⟩
      rw [hrank x hx z hz, ho]
      exact isLeast_singleton
    · obtain ⟨b₀, hb, h1, -⟩ := hleast x hx
      obtain ⟨hy, z, hz, hw⟩ := h1 y hxy
      refine ⟨hy, ?_⟩
      rw [hrank y hy z hz, hw]
      exact hb
  by_cases hall : ∀ z, r < w z
  · have h1 : (⋃ F, ⋃ (_ : r < χ F), {x | ∃ y : Fixed, mk y = F ∧ Lim x y.val}) =
        {x | ¬∃ y, Lim x y}ᶜ := by
      ext x
      rw [hmem, Set.mem_compl_iff, Set.mem_ofPred_eq, not_not]
      constructor
      · rintro ⟨y, -, hy⟩
        exact ⟨y.val, hy⟩
      · rintro ⟨y, hxy⟩
        obtain ⟨hy, -⟩ := hlim x y hxy
        obtain ⟨z, hz, -⟩ := hfixedWt y hy
        exact ⟨⟨y, hy⟩, by rw [hrank y hy z hz]; exact hall z, hxy⟩
    rw [h1]
    exact hno.isClosed_compl
  · push Not at hall
    obtain ⟨z₀, hz₀⟩ := hall
    have h1 : (⋃ F, ⋃ (_ : r < χ F), {x | ∃ y : Fixed, mk y = F ∧ Lim x y.val}) =
        (⋃ b, ⋃ (_ : b ≤ r), {x | b ∈ occ x})ᶜ := by
      ext x
      rw [hmem, Set.mem_compl_iff]
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists]
      constructor
      · rintro ⟨y, hr, hxy⟩ b hb hbx
        obtain ⟨hy, hl⟩ := hlim x y.val hxy
        have h2 : χ (mk y) ≤ b := hl.2 hbx
        omega
      · intro h
        by_cases hxl : ∃ y, Lim x y
        · obtain ⟨y, hxy⟩ := hxl
          obtain ⟨hy, hl⟩ := hlim x y hxy
          exact ⟨⟨y, hy⟩, not_le.mp fun hle => h _ hle hl.1, hxy⟩
        · have hx : x ∉ Fixed := fun hx => hxl ⟨x, hself x hx⟩
          obtain ⟨b₀, hb, -, h2⟩ := hleast x hx
          exact absurd hb.1 (h b₀ ((h2 z₀ hxl).trans hz₀))
    rw [h1]
    exact (isOpen_iUnion fun b => isOpen_iUnion fun _ => hocc b).isClosed_compl

end HodgeAtoms
