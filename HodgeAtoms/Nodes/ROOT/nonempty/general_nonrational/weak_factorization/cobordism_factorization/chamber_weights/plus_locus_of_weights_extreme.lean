module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Tactic.Linarith

public section

namespace HodgeAtoms

/-- Variant of `plusLocus_iff_of_weights` with the witness `z₁` of a weight strictly above `A`
replaced by: a missing infinity-limit forces the greatest occurring weight above `A/2`.
Used for the outer plus twist `A + 1` when no ranking weight above `A` is available. -/
@[blueprint "plus_locus_of_weights_extreme"]
theorem plusLocus_iff_of_weights_extreme {P Zt Comp : Type*} (Fixed : Set P) (mk : Fixed → Comp)
    (χ : Comp → ℤ) (e : Zt → Comp) (w : Zt → ℤ) (occ : P → Set ℤ) (Lim : Bool → P → P → Prop)
    (InU SS : P → Prop) (A k : ℤ) (hk : A = 2 * k)
    (crit : ∀ x, SS x ↔ ∃ b ∈ occ x, ∃ b' ∈ occ x, 2 * b ≤ A + 1 ∧ A + 1 ≤ 2 * b')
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
    (z₀ : Zt) (hz₀ : 2 * w z₀ = A)
    (hstrictInf : ∀ x, x ∉ Fixed → (¬∃ y, Lim true x y) →
      ∀ b₀ bInf : ℤ, IsLeast (occ x) b₀ → IsGreatest (occ x) bInf → A < 2 * bInf) :
    ∀ x, SS x ↔ InU x ∧ ¬∃ y, InU y ∧ Lim true x y := by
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
    · exfalso
      obtain ⟨z, -, hz⟩ := hfixedWt x hx
      rw [hz] at hb hb'
      have e1 : b = w z := hb
      have e2 : b' = w z := hb'
      omega
    · obtain ⟨b₀, bInf, hl, hg, -, hlim0, hliminf⟩ := horbit x hx
      have h4 : b₀ ≤ b := hl.2 hb
      have h5 : b' ≤ bInf := hg.2 hb'
      refine ⟨(memU x).2 ⟨?_, ?_⟩, ?_⟩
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
      · rintro ⟨y, hyU, hy⟩
        obtain ⟨hy', z, hz, hw⟩ := hliminf y hy
        have h6 : χ (mk ⟨y, hy'⟩) = 2 * bInf := by
          rw [← hw]
          exact hrank y hy' z hz
        exact ((memU y).1 hyU).2 _ (by omega) ⟨⟨y, hy'⟩, rfl, hself false y hy'⟩
  · rintro ⟨hxU, hnot⟩
    have hx : x ∉ Fixed := fun hx => hnot ⟨x, hxU, hself true x hx⟩
    obtain ⟨b₀, bInf, hl, hg, -, hlim0, hliminf⟩ := horbit x hx
    have hU := (memU x).1 hxU
    have h0' : 2 * b₀ ≤ A := by
      by_cases hy : ∃ y, Lim false x y
      · obtain ⟨y, hy⟩ := hy
        obtain ⟨hy', z, hz, hw⟩ := hlim0 y hy
        have h6 : χ (mk ⟨y, hy'⟩) = 2 * b₀ := by
          rw [← hw]
          exact hrank y hy' z hz
        by_contra hcon
        exact hU.2 _ (by omega) ⟨⟨y, hy'⟩, rfl, hy⟩
      · have := (hbound x hx b₀ bInf hl hg z₀).1 hy
        omega
    have hinf' : A < 2 * bInf := by
      by_cases hy : ∃ y, Lim true x y
      · obtain ⟨y, hy⟩ := hy
        obtain ⟨hy', z, hz, hw⟩ := hliminf y hy
        have h6 : χ (mk ⟨y, hy'⟩) = 2 * bInf := by
          rw [← hw]
          exact hrank y hy' z hz
        by_contra hcon
        have hle : 2 * bInf ≤ A := by omega
        rcases lt_or_eq_of_le hle with hlt' | heq
        · exact hU.1 _ (by omega) ⟨⟨y, hy'⟩, rfl, hy⟩
        · apply hnot
          refine ⟨y, (memU y).2 ⟨?_, ?_⟩, hy⟩
          · rintro F hF ⟨y₂, rfl, hy₂⟩
            have h7 : y₂ = ⟨y, hy'⟩ :=
              Subtype.ext (huniq true y y y₂.val (hself true y hy') hy₂).symm
            rw [h7] at hF
            omega
          · rintro F hF ⟨y₂, rfl, hy₂⟩
            have h7 : y₂ = ⟨y, hy'⟩ :=
              Subtype.ext (huniq false y y y₂.val (hself false y hy') hy₂).symm
            rw [h7] at hF
            omega
      · exact hstrictInf x hx hy b₀ bInf hl hg
    exact (crit _).2 ⟨b₀, hl.1, bInf, hg.1, by omega, by omega⟩

end HodgeAtoms
