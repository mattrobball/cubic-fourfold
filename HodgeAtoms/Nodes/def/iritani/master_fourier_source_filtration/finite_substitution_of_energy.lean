module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Group.Submonoid.Basic
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.Archimedean.Real.Basic

public section

namespace HodgeAtoms

/-- Finiteness after a cone substitution, given a positive energy with finite sublevel
sets on the fixed monoid. In an additive commutative group `A` with submonoids `Q ⊆ C`,
a substitution `φ` fixing `Q` pointwise, sending `s` to `y` and `t` to `0`, an energy
`E : A →+ ℝ` nonnegative on `Q` with finite sublevel sets and `E y > 0`, and a weight
`w : A →+ ℤ` with `w s = 2` and `w t = c > 0`: for every `l` and `B`, only finitely many
`d ∈ C` of weight at most `B` satisfy `l - φ d ∈ Q`. The energy bounds the `Q`-part and
the `s`-exponent; the weight then bounds the `t`-exponent. -/
theorem finite_substitution_of_energy {A : Type*} [AddCommGroup A]
    (Q C : AddSubmonoid A) (E : A →+ ℝ) (w : A →+ ℤ) (y s t : A) (φ : A →+ A) (c : ℤ)
    (hdecomp : ∀ d ∈ C, ∃ d0 ∈ Q, ∃ i j : ℕ, d = d0 + i • s + j • t)
    (hφQ : ∀ q ∈ Q, φ q = q) (hφs : φ s = y) (hφt : φ t = 0)
    (hE_nonneg : ∀ q ∈ Q, 0 ≤ E q) (hEy : 0 < E y)
    (hE_fin : ∀ B : ℝ, {q : A | q ∈ Q ∧ E q < B}.Finite)
    (hws : w s = 2) (hwt : w t = c) (hc : 0 < c) :
    ∀ (l : A) (B : ℤ), {d : A | d ∈ C ∧ w d ≤ B ∧ l - φ d ∈ Q}.Finite := by
  classical
  intro l B
  have hF := hE_fin (E l + 1)
  obtain ⟨C0, hC0⟩ : ∃ C0 : ℤ, ∀ q ∈ hF.toFinset, C0 ≤ w q := by
    rcases hF.toFinset.eq_empty_or_nonempty with h | h
    · exact ⟨0, by simp [h]⟩
    · obtain ⟨a, ha, hmin⟩ := Finset.exists_min_image hF.toFinset w h
      exact ⟨w a, fun q hq => hmin q hq⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (E l / E y)
  obtain ⟨M, hM⟩ := exists_nat_gt (((B - C0 : ℤ) : ℝ) / (c : ℝ))
  refine Set.Finite.subset (Finset.finite_toSet
    ((hF.toFinset ×ˢ (Finset.range N ×ˢ Finset.range M)).image
      fun p : A × ℕ × ℕ => p.1 + p.2.1 • s + p.2.2 • t)) ?_
  intro d hd
  obtain ⟨hdC, hdB, hda⟩ := hd
  obtain ⟨d0, hd0Q, i, j, hd_eq⟩ := hdecomp d hdC
  have hφd : φ d = d0 + i • y := by
    rw [hd_eq, map_add, map_add, map_nsmul, map_nsmul, hφQ d0 hd0Q, hφs, hφt,
      nsmul_zero, add_zero]
  have hl : l = (d0 + i • y) + (l - φ d) := by
    rw [hφd]
    abel
  have hEeq : E l = E d0 + (i : ℝ) * E y + E (l - φ d) := by
    conv_lhs => rw [hl]
    rw [map_add, map_add, map_nsmul, nsmul_eq_mul]
  have hEd0nn : 0 ≤ E d0 := hE_nonneg d0 hd0Q
  have hEann : 0 ≤ E (l - φ d) := hE_nonneg _ hda
  have hEd0_le : E d0 ≤ E l := by
    have h1 : (0 : ℝ) ≤ (i : ℝ) * E y := mul_nonneg (Nat.cast_nonneg i) hEy.le
    linarith
  have hiN : i < N := by
    have hi_le : (i : ℝ) * E y ≤ E l := by linarith
    have hdiv : (i : ℝ) ≤ E l / E y := (le_div_iff₀ hEy).mpr hi_le
    have hlt : (i : ℝ) < N := lt_of_le_of_lt hdiv hN
    exact_mod_cast hlt
  have hd0F : d0 ∈ hF.toFinset :=
    hF.mem_toFinset.mpr ⟨hd0Q, lt_of_le_of_lt hEd0_le (lt_add_one _)⟩
  have hC0d0 := hC0 d0 hd0F
  have hw_eq : w d = w d0 + 2 * (i : ℤ) + c * (j : ℤ) := by
    rw [hd_eq, map_add, map_add, map_nsmul, map_nsmul, hws, hwt, nsmul_eq_mul,
      nsmul_eq_mul]
    ring
  have hj_le_int : c * (j : ℤ) ≤ B - C0 := by
    rw [hw_eq] at hdB
    have hi0 : (0 : ℤ) ≤ (i : ℤ) := by omega
    omega
  have hjM : j < M := by
    have hcj : (c : ℝ) * (j : ℝ) ≤ ((B - C0 : ℤ) : ℝ) := by exact_mod_cast hj_le_int
    rw [mul_comm] at hcj
    have hdiv : (j : ℝ) ≤ ((B - C0 : ℤ) : ℝ) / (c : ℝ) :=
      (le_div_iff₀ (by exact_mod_cast hc)).mpr hcj
    have hlt : (j : ℝ) < M := lt_of_le_of_lt hdiv hM
    exact_mod_cast hlt
  rw [Finset.mem_coe]
  refine Finset.mem_image.mpr ⟨(d0, i, j), ?_, ?_⟩
  · exact Finset.mem_product.mpr ⟨hd0F,
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr hiN, Finset.mem_range.mpr hjM⟩⟩
  · exact hd_eq.symm

end HodgeAtoms
