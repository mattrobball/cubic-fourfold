module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient_public.coneBulkCoefficient
import HodgeAtoms.Nodes.«def».qrr_admissible_completion.degreewise_level_alg_hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.degreewise_bulk_coordinate_completion.degreewise_inverse_limits

public section

open scoped TensorProduct

namespace HodgeAtoms.BlowupCoefficientRings

private theorem degreewiseCompletion_support_finite
    {R : Type} [CommRing R] {S : Type} [CommRing S] [Algebra R S]
    {P' : Type} [Ring P'] [Algebra R P']
    {G : ℤ → Submodule R P'} {K : ∀ w : ℤ, ℕ → Submodule R (G w)} {J : ℕ → Ideal P'}
    {alg_mem : ∀ a : R, algebraMap R P' a ∈ G 0}
    {hmul : ∀ a b (u : G a) (v : G b), (u : P') * (v : P') ∈ G (a + b)}
    (q : QuotientComponentProductData G K J alg_mem hmul)
    {M : Type} (N₀ : ℕ) (x : degreewiseBulkCoordinateCompletion q)
    (Pset : M → Prop)
    (lev : M → ℕ) (hlev : ∀ c, Pset c → lev c ≤ N₀)
    (f : M → P' →ₗ[R] S) (hf : ∀ c, ∀ z ∈ J (lev c), f c z = 0)
    (L : M → degreewiseBulkCoordinateCompletion q →ₗ[R] S)
    (hL : ∀ c, L c = degreewiseCompletionLevelLift q (lev c) (f c) (hf c))
    (hfin : ∀ p : P', {c : M | f c p ≠ 0}.Finite) :
    {c : M | L c x ≠ 0 ∧ Pset c}.Finite := by
  have hrep : ∃ p : P', ∀ (n : ℕ), n ≤ N₀ → ∀ (g : P' →ₗ[R] S) (hg : ∀ z ∈ J n, g z = 0)
      (Kmap : degreewiseBulkCoordinateCompletion q →ₗ[R] S),
      Kmap = degreewiseCompletionLevelLift q n g hg → Kmap x = g p := by
    induction x using degreewiseCompletion_induction with
    | h0 =>
      exact ⟨0, fun _ _ g _ Kmap hK => by subst hK; rw [map_zero, map_zero]⟩
    | hof w u =>
      obtain ⟨g₀, hg₀⟩ := degreewiseCompletion_exists_rep q N₀ w u
      have hstep : ∀ n : ℕ, n ≤ N₀ →
          TauCeti.ModuleTower.quotientsObjEquiv (K w) (q.kernel_antitone w) n (u.val n) =
            Submodule.Quotient.mk g₀ := by
        intro n hn
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hn
        induction k generalizing n with
        | zero =>
          subst hk
          simpa using hg₀
        | succ k ih =>
          have hprev := ih (n + 1) (by omega) (by omega)
          rw [← q.degreewise_inverse_limits.1 w u n, hprev, q.transition_mk]
      exact ⟨(g₀ : P'), fun n hn g hg Kmap hK => by
        subst hK
        exact degreewiseCompletionLevelLift_of q n g hg w u g₀ (hstep n hn)⟩
    | hadd y₁ y₂ h₁ h₂ =>
      rcases h₁ with ⟨p₁, hp₁⟩
      rcases h₂ with ⟨p₂, hp₂⟩
      exact ⟨p₁ + p₂, fun n hn g hg Kmap hK => by
        rw [map_add, map_add, hp₁ n hn g hg Kmap hK, hp₂ n hn g hg Kmap hK]⟩
  obtain ⟨p, hp⟩ := hrep
  refine (hfin p).subset ?_
  intro c ⟨hcx, hPc⟩
  have heq : L c x = f c p := hp (lev c) (hlev c hPc) (f c) (hf c) (L c) (hL c)
  exact fun hc => hcx (heq.trans hc)

private theorem coneTensorCoefficient_support_finite
    {R : Type} [CommRing R] {S : Type} [AddCommGroup S] [Module R S]
    {M : Type} [AddCommMonoid M] (d : {a : ℕ // 0 < a} → ℕ)
    (mb : ({a : {n : ℕ // 0 < n} // Even (d a)} →₀ ℕ) ×
      Finset {a : {n : ℕ // 0 < n} // Odd (d a)})
    (p : (S ⊗[R] AddMonoidAlgebra R M) ⊗[R]
      (MvPolynomial {a : {n : ℕ // 0 < n} // Even (d a)} R ⊗[R]
        ExteriorAlgebra R ({a : {n : ℕ // 0 < n} // Odd (d a)} →₀ R))) :
    {c : M | coneTensorCoefficient (R := R) (S := S) (M := M) d c mb p ≠ 0}.Finite := by
  classical
  induction p using TensorProduct.inductionOn with
  | tmul sm b =>
    induction sm using TensorProduct.inductionOn with
    | tmul s m =>
      refine m.coeff.support.finite_toSet.subset ?_
      intro c hc
      simp only [Set.mem_ofPred_eq] at hc
      simp only [Finset.mem_coe, Finsupp.mem_support_iff]
      intro hmc
      apply hc
      change (TensorProduct.rid R S) ((TensorProduct.rid R (S ⊗[R] R))
        ((s ⊗ₜ[R] m.coeff c) ⊗ₜ[R] _)) = 0
      rw [hmc, TensorProduct.tmul_zero, TensorProduct.zero_tmul, map_zero, map_zero]
    | add sm₁ sm₂ h₁ h₂ =>
      refine (h₁.union h₂).subset ?_
      intro c hc
      simp only [Set.mem_ofPred_eq, TensorProduct.add_tmul, map_add] at hc
      simp only [Set.mem_union, Set.mem_ofPred_eq]
      by_contra h
      push Not at h
      exact hc (by rw [h.1, h.2, add_zero])
  | add p₁ p₂ h₁ h₂ =>
    refine (h₁.union h₂).subset ?_
    intro c hc
    simp only [Set.mem_ofPred_eq, map_add] at hc
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    by_contra h
    push Not at h
    exact hc (by rw [h.1, h.2, add_zero])

/-- For any element `x` of a cone-bulk completion `S[[M, b]]`, any bulk monomial `mb`, and any real
weight bound `C`, only finitely many curve classes `c ∈ M` of weight `wt c ≤ C` have a nonzero
coefficient `coneBulkCoefficient data c mb x`. -/
@[blueprint "cone_bulk_finite_support"]
theorem coneBulkCoefficient_support_le_weight_finite
    {R : Type} [CommRing R] {S : Type} [CommRing S] [Algebra R S] {GS : ℤ → Submodule R S}
    {M : Type} [AddCommMonoid M] {degM : M →+ ℤ} {wt : M →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ}
    (data : ConeBulkCompletionData R S GS M degM wt d)
    (mb : ({a : {n : ℕ // 0 < n} // Even (d a)} →₀ ℕ) ×
      Finset {a : {n : ℕ // 0 < n} // Odd (d a)})
    (x : degreewiseBulkCoordinateCompletion data.quotData)
    (C : ℝ) :
    {c : M | coneBulkCoefficient data c mb x ≠ 0 ∧ wt c ≤ C}.Finite :=
  degreewiseCompletion_support_finite data.quotData
    (max (Nat.floor (max 0 C))
      (max (mb.1.support.sup fun a => max a.1.1 (mb.1 a))
        (mb.2.sup fun a => a.1.1) + 1))
    x (fun c => wt c ≤ C)
    (fun c => coneBulkCoefficientLevel wt c mb)
    (fun _ hwt => max_le_max (Nat.floor_mono (max_le_max le_rfl hwt)) le_rfl)
    (fun c => coneTensorCoefficient (R := R) (S := S) (M := M) d c mb)
    (fun c => coneTensorCoefficient_eq_zero_of_mem data c mb)
    (fun c => coneBulkCoefficient data c mb)
    (fun _ => rfl)
    (coneTensorCoefficient_support_finite d mb)

/-- The base coefficient grading `GS` in `ConeBulkCompletionData` is internal. -/
theorem coneBulkCompletionData_isInternal
    {R : Type} [CommRing R] {S : Type} [CommRing S] [Algebra R S] {GS : ℤ → Submodule R S}
    {M : Type} [AddCommMonoid M] {degM : M →+ ℤ} {wt : M →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ}
    (data : ConeBulkCompletionData R S GS M degM wt d) :
    DirectSum.IsInternal GS := by
  obtain ⟨h, -⟩ := data.grading_eq
  exact h

end HodgeAtoms.BlowupCoefficientRings
