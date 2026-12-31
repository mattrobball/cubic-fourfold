module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.BilinearForm.Properties

@[expose] public section

namespace HodgeAtoms

open DirectSum in
/-- Dual bases of a graded-symmetric nondegenerate form of even top degree. -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.graded_dual_basis"]
theorem graded_dual_basis {K : Type*} [Field K] (H : ℕ → Type*) [∀ k, AddCommGroup (H k)]
    [∀ k, Module K (H k)] (N : ℕ) (B : LinearMap.BilinForm K (DirectSum ℕ H))
    (hdeg : ∀ (p q : ℕ) (x : H p) (y : H q), p + q ≠ 2 * N →
      B (DirectSum.of H p x) (DirectSum.of H q y) = 0)
    (hsymm : ∀ (p q : ℕ) (x : H p) (y : H q),
      B (DirectSum.of H p x) (DirectSum.of H q y) =
        (-1 : K) ^ (p * q) * B (DirectSum.of H q y) (DirectSum.of H p x))
    (hleft : ∀ x, (∀ y, B x y = 0) → x = 0) (hright : ∀ y, (∀ x, B x y = 0) → y = 0)
    (hvan : ∀ k, 2 * N < k → Subsingleton (H k))
    {ι : Type} [DecidableEq ι] [Finite ι] (b : Module.Basis ι K (DirectSum ℕ H))
    (degree : ι → ℕ) (hb : ∀ i, ∃ x : H (degree i), b i = DirectSum.of H (degree i) x) :
    ∃! bdual : Module.Basis ι K (DirectSum ℕ H),
      (∀ i j, B (bdual i) (b j) = if j = i then (1 : K) else 0) ∧
      (∀ i, ∃ x : H (2 * N - degree i), bdual i = DirectSum.of H (2 * N - degree i) x) ∧
      (∀ i j, B (b j) (bdual i) = (-1 : K) ^ degree i * (if j = i then (1 : K) else 0)) := by
  classical
  have := Fintype.ofFinite ι
  have : FiniteDimensional K (DirectSum ℕ H) := Module.Finite.of_basis b
  have hsep : ∀ x, (∀ j, B x (b j) = 0) → x = 0 := fun x hx =>
    hleft x fun y => by
      have : B x = 0 := b.ext (by simpa using hx)
      simp [this]
  have hdi : ∀ i, degree i ≤ 2 * N := by
    intro i
    by_contra hlt
    obtain ⟨x, hx⟩ := hb i
    have := hvan (degree i) (by omega)
    exact b.ne_zero i (by rw [hx, Subsingleton.elim x 0, map_zero])
  have hcomp : ∀ (q : ℕ), q ≤ 2 * N → ∀ (z : H q) (x : DirectSum ℕ H),
      B x (DirectSum.of H q z) =
        B (DirectSum.of H (2 * N - q) (x (2 * N - q))) (DirectSum.of H q z) := by
    intro q hq z x
    induction x using DirectSum.induction_on with
    | zero => simp
    | of p a =>
      by_cases hp : p = 2 * N - q
      · subst hp; simp
      · rw [hdeg p q a z (by omega), DirectSum.of_eq_of_ne _ _ _ (Ne.symm hp)]
        simp
    | add x y hx hy =>
      simp only [map_add, LinearMap.add_apply, DirectSum.add_apply, hx, hy]
  have hBnd : B.Nondegenerate := ⟨hleft, hright⟩
  let bd := B.dualBasis hBnd b
  have hl : ∀ i j, B (bd i) (b j) = if j = i then (1 : K) else 0 := by
    intro i j
    exact LinearMap.BilinForm.apply_dualBasis_left hBnd b i j
  have hhom : ∀ i, bd i = DirectSum.of H (2 * N - degree i) (bd i (2 * N - degree i)) := by
    intro i
    refine sub_eq_zero.mp (hsep _ fun j => ?_)
    obtain ⟨z, hz⟩ := hb j
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
    by_cases hij : degree j = degree i
    · have key : ∀ (q : ℕ) (z : H q), q = degree i →
          B (bd i) (DirectSum.of H q z) =
            B (DirectSum.of H (2 * N - degree i) (bd i (2 * N - degree i)))
              (DirectSum.of H q z) := by
        rintro q z rfl
        exact hcomp _ (hdi i) z _
      rw [hz]
      exact key _ z hij
    · have hne : j ≠ i := fun h => hij (by rw [h])
      rw [hl, hz, hdeg _ _ _ _ (by have := hdi i; omega)]
      simp [hne]
  refine ⟨bd, ⟨hl, fun i => ⟨_, hhom i⟩, ?_⟩, ?_⟩
  · intro i j
    obtain ⟨z, hz⟩ := hb j
    have hsw : B (b j) (bd i) =
        (-1 : K) ^ (degree j * (2 * N - degree i)) * B (bd i) (b j) := by
      rw [hhom i, hz]
      simpa using hsymm (degree j) (2 * N - degree i) z (bd i (2 * N - degree i))
    rw [hsw, hl]
    by_cases hji : j = i
    · subst hji
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (hdi j)
      have hsub : 2 * N - degree j = m := by omega
      have hpar : (degree j * m) % 2 = degree j % 2 := by
        have hmm : m % 2 = degree j % 2 := by omega
        rcases Nat.mod_two_eq_zero_or_one (degree j) with h | h <;>
          simp [Nat.mul_mod, h, hmm]
      simp only [↓reduceIte, mul_one, hsub]
      rw [neg_one_pow_eq_pow_mod_two, hpar, ← neg_one_pow_eq_pow_mod_two]
    · simp [hji]
  · rintro b' ⟨hb', -, -⟩
    refine DFunLike.ext _ _ fun i => sub_eq_zero.mp (hsep _ fun j => ?_)
    rw [map_sub, LinearMap.sub_apply, hb', hl, sub_self]

end HodgeAtoms
