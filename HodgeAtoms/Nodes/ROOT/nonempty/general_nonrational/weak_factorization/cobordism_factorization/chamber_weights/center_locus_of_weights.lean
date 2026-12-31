module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace HodgeAtoms

/-- The order argument for the center (even) twist. Suppose a point is semistable exactly when
the even number `A` lies between twice two of its occurring weights, a fixed point has the single
weight of its component, a nonfixed point has limits of its least and greatest weights, a missing
limit obeys the boundary bound, and `InU` is the rank cut at the even rank `A`. Then the
semistable points are exactly the points of the cut: no extra limit condition is needed, because
a fixed component of weight `A/2` (witnessed by `z₀`) supplies both absent-limit bounds. -/
@[blueprint "center_locus_of_weights"]
theorem centerLocus_iff_of_weights {P Zt Comp : Type*} (Fixed : Set P) (mk : Fixed → Comp)
    (χ : Comp → ℤ) (e : Zt → Comp) (w : Zt → ℤ) (occ : P → Set ℤ) (Lim : Bool → P → P → Prop)
    (InU SS : P → Prop) (A k : ℤ) (hk : A = 2 * k)
    (crit : ∀ x, SS x ↔ ∃ b ∈ occ x, ∃ b' ∈ occ x, 2 * b ≤ A ∧ A ≤ 2 * b')
    (hχ : ∀ z, χ (e z) = 2 * w z)
    (hfixedWt : ∀ y (hy : y ∈ Fixed), ∃ z, e z = mk ⟨y, hy⟩ ∧ occ y = {w z})
    (horbit : ∀ x, x ∉ Fixed → ∃ b₀ bInf : ℤ, IsLeast (occ x) b₀ ∧ IsGreatest (occ x) bInf ∧
      b₀ < bInf ∧
      (∀ y, Lim false x y → ∃ hy : y ∈ Fixed, ∃ z, e z = mk ⟨y, hy⟩ ∧ w z = b₀) ∧
      (∀ y, Lim true x y → ∃ hy : y ∈ Fixed, ∃ z, e z = mk ⟨y, hy⟩ ∧ w z = bInf))
    (hbound : ∀ x, x ∉ Fixed → ∀ b₀ bInf : ℤ, IsLeast (occ x) b₀ → IsGreatest (occ x) bInf →
      ∀ z, ((¬∃ y, Lim false x y) → b₀ ≤ w z) ∧ ((¬∃ y, Lim true x y) → w z ≤ bInf))
    (hself : ∀ b y, y ∈ Fixed → Lim b y y)
    (huniq : ∀ b x y z, Lim b x y → Lim b x z → y = z)
    (memU : ∀ x, InU x ↔
      (∀ F, χ F < A → ¬∃ y : Fixed, mk y = F ∧ Lim true x y.val) ∧
      (∀ F, A < χ F → ¬∃ y : Fixed, mk y = F ∧ Lim false x y.val))
    (z₀ : Zt) (hz₀ : 2 * w z₀ = A) :
    ∀ x, SS x ↔ InU x := by
  have hrank : ∀ (y : P) (hy : y ∈ Fixed) (z : Zt), e z = mk ⟨y, hy⟩ →
      χ (mk ⟨y, hy⟩) = 2 * w z := by
    intro y hy z hz
    rw [← hz]
    exact hχ z
  intro x
  constructor
  · intro hss
    obtain ⟨b, hb, b', hb', h2, h3⟩ := (crit _).1 hss
    by_cases hx : x ∈ Fixed
    · obtain ⟨z, hz, hocc⟩ := hfixedWt x hx
      rw [hocc] at hb hb'
      have e1 : b = w z := hb
      have e2 : b' = w z := hb'
      have hχz : χ (mk ⟨x, hx⟩) = A := by
        have h6 := hrank x hx z hz
        omega
      refine (memU x).2 ⟨?_, ?_⟩
      · rintro F hF ⟨y, rfl, hy⟩
        have hyx : y = ⟨x, hx⟩ :=
          Subtype.ext (huniq true x x y.val (hself true x hx) hy).symm
        rw [hyx] at hF
        omega
      · rintro F hF ⟨y, rfl, hy⟩
        have hyx : y = ⟨x, hx⟩ :=
          Subtype.ext (huniq false x x y.val (hself false x hx) hy).symm
        rw [hyx] at hF
        omega
    · obtain ⟨b₀, bInf, hl, hg, -, hlim0, hliminf⟩ := horbit x hx
      have h4 : b₀ ≤ b := hl.2 hb
      have h5 : b' ≤ bInf := hg.2 hb'
      refine (memU x).2 ⟨?_, ?_⟩
      · rintro F hF ⟨y, rfl, hy⟩
        obtain ⟨hy', z, hz, hw⟩ := hliminf y.val hy
        have h6 : χ (mk y) = 2 * bInf := by
          rw [← hw]
          exact hrank y.val hy' z hz
        omega
      · rintro F hF ⟨y, rfl, hy⟩
        obtain ⟨hy', z, hz, hw⟩ := hlim0 y.val hy
        have h6 : χ (mk y) = 2 * b₀ := by
          rw [← hw]
          exact hrank y.val hy' z hz
        omega
  · intro hxU
    have hU := (memU x).1 hxU
    by_cases hx : x ∈ Fixed
    · obtain ⟨z, hz, hocc⟩ := hfixedWt x hx
      have h6 := hrank x hx z hz
      have hnotlt : ¬χ (mk ⟨x, hx⟩) < A :=
        fun hlt => hU.1 _ hlt ⟨⟨x, hx⟩, rfl, hself true x hx⟩
      have hnotgt : ¬A < χ (mk ⟨x, hx⟩) :=
        fun hgt => hU.2 _ hgt ⟨⟨x, hx⟩, rfl, hself false x hx⟩
      have hmem : w z ∈ occ x := by
        rw [hocc]
        exact Set.mem_singleton (w z)
      exact (crit _).2 ⟨w z, hmem, w z, hmem, by omega, by omega⟩
    · obtain ⟨b₀, bInf, hl, hg, -, hlim0, hliminf⟩ := horbit x hx
      have h0' : 2 * b₀ ≤ A := by
        by_cases hy : ∃ y, Lim false x y
        · obtain ⟨y, hy⟩ := hy
          obtain ⟨hy', z, hz, hw⟩ := hlim0 y hy
          have h6 : χ (mk ⟨y, hy'⟩) = 2 * b₀ := by
            rw [← hw]
            exact hrank y hy' z hz
          by_contra hcon
          exact hU.2 _ (by omega) ⟨⟨y, hy'⟩, rfl, hy⟩
        · have hle := (hbound x hx b₀ bInf hl hg z₀).1 hy
          omega
      have hinf' : A ≤ 2 * bInf := by
        by_cases hy : ∃ y, Lim true x y
        · obtain ⟨y, hy⟩ := hy
          obtain ⟨hy', z, hz, hw⟩ := hliminf y hy
          have h6 : χ (mk ⟨y, hy'⟩) = 2 * bInf := by
            rw [← hw]
            exact hrank y hy' z hz
          by_contra hcon
          exact hU.1 _ (by omega) ⟨⟨y, hy'⟩, rfl, hy⟩
        · have hle := (hbound x hx b₀ bInf hl hg z₀).2 hy
          omega
      exact (crit _).2 ⟨b₀, hl.1, bInf, hg.1, h0', hinf'⟩

end HodgeAtoms
