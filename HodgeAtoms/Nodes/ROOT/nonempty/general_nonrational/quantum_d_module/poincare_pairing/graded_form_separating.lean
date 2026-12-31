module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.BilinearForm.Properties

@[expose] public section

namespace HodgeAtoms

/-- A bilinear form on `⊕ H_k` concentrated in total degree `n` is nondegenerate on both sides
if each pairing `H_p × H_q → K` with `p + q = n` has no kernel on either side. -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.graded_form_separating"]
theorem graded_form_separating {K : Type*} [Field K] (H : ℕ → Type*) [∀ k, AddCommGroup (H k)]
    [∀ k, Module K (H k)] (n : ℕ) (B : LinearMap.BilinForm K (DirectSum ℕ H))
    (hdeg : ∀ (p q : ℕ) (x : H p) (y : H q), p + q ≠ n →
      B (DirectSum.of H p x) (DirectSum.of H q y) = 0)
    (hvan : ∀ k, n < k → Subsingleton (H k))
    (hL : ∀ p q : ℕ, p + q = n → ∀ a : H p, a ≠ 0 →
      ∃ b : H q, B (DirectSum.of H p a) (DirectSum.of H q b) ≠ 0)
    (hR : ∀ p q : ℕ, p + q = n → ∀ b : H q, b ≠ 0 →
      ∃ a : H p, B (DirectSum.of H p a) (DirectSum.of H q b) ≠ 0) :
    (∀ x, (∀ y, B x y = 0) → x = 0) ∧ (∀ y, (∀ x, B x y = 0) → y = 0) := by
  classical
  have hcompL : ∀ (p q : ℕ), p + q = n → ∀ (z : H q) (x : DirectSum ℕ H),
      B x (DirectSum.of H q z) = B (DirectSum.of H p (x p)) (DirectSum.of H q z) := by
    intro p q hpq z x
    induction x using DirectSum.induction_on with
    | zero => simp
    | of r a =>
      by_cases hr : r = p
      · subst hr; simp
      · rw [hdeg r q a z (by omega), DirectSum.of_eq_of_ne _ _ _ (Ne.symm hr)]
        simp
    | add x y hx hy =>
      simp only [map_add, LinearMap.add_apply, DirectSum.add_apply, hx, hy]
  have hcompR : ∀ (p q : ℕ), p + q = n → ∀ (z : H p) (y : DirectSum ℕ H),
      B (DirectSum.of H p z) y = B (DirectSum.of H p z) (DirectSum.of H q (y q)) := by
    intro p q hpq z y
    induction y using DirectSum.induction_on with
    | zero => simp
    | of r a =>
      by_cases hr : r = q
      · subst hr; simp
      · rw [hdeg p r z a (by omega), DirectSum.of_eq_of_ne _ _ _ (Ne.symm hr)]
        simp
    | add x y hx hy =>
      simp only [map_add, DirectSum.add_apply, hx, hy]
  have hle : ∀ (k : ℕ) (a : H k), a ≠ 0 → k ≤ n := by
    intro k a ha
    by_contra hlt
    have := hvan k (by omega)
    exact ha (Subsingleton.elim a 0)
  constructor
  · intro x hx
    refine DFinsupp.ext fun p => ?_
    by_contra hp
    have hple := hle p (x p) hp
    obtain ⟨b, hb⟩ := hL p (n - p) (by omega) (x p) hp
    exact hb ((hcompL p (n - p) (by omega) b x).symm.trans (hx _))
  · intro y hy
    refine DFinsupp.ext fun q => ?_
    by_contra hq
    have hqle := hle q (y q) hq
    obtain ⟨a, ha⟩ := hR (n - q) q (by omega) (y q) hq
    exact ha ((hcompR (n - q) q (by omega) a y).symm.trans (hy _))

end HodgeAtoms
