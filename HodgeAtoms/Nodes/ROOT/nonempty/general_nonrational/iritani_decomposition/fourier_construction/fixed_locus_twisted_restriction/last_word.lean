module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stage_output
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.moment_span
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.novikov_completion.api

public noncomputable section
open scoped TensorProduct BigOperators
namespace HodgeAtoms
open QRR

/-- Expand a general ambient stage input with the last mark specified. The
snoc argument follows word_term, here for the free module and a Laurent table. -/
theorem bigJFixed_last_word
    {Γ Γ' J I : Type} [AddCommMonoid Γ'] [LinearOrder J] 
    [Fintype I]
    (ω : Γ' → ℝ) (degx : J → ℤ) (pos : J → ℕ) (degΓ : Γ' →+ ℤ)
    (C : ∀ m : ℕ, Γ → (Fin m → I) → (Fin m → ℕ) → LaurentPolynomial ℂ)
    (deg : I → ℕ) (n : ℕ)
    (d : Γ) (q : ℕ) (k : Fin q → ℕ) (i : I) (k₀ : ℕ)
    (t : EulerLoopStage ω degx pos (I →₀ ℂ) n) :
    let H := I →₀ ℂ
    let φ : Module.Basis I ℂ H := Finsupp.basisSingleOne
    let corr := fun (m : ℕ) (e : Γ) (a : Fin m → H) (l : Fin m → ℕ) =>
      ∑ x : Fin m → I, (∏ j, a j (x j)) • C m e x l
    eulerStageCorrelator ω degx pos degΓ corr φ deg n d
      (Fin.snoc (fun j : Fin q => eulerLoopCoeff ω degx pos H n (k j : ℤ) t)
        ((1 : EulerStage ω degx pos n) ⊗ₜ[ℂ] φ i))
      (Fin.snoc (α := fun _ => ℕ) k k₀)
    = ∑ w : Fin q → I,
        (List.ofFn fun j : Fin q =>
          eulerStageTwist ω degx pos degΓ
            (∑ l : Fin q, if l < j then (deg (w l) : ℤ) else 0) n
            ((φ.baseChange (EulerStage ω degx pos n)).repr
              (eulerLoopCoeff ω degx pos H n (k j : ℤ) t) (w j))).prod *
        laurentToEulerStage ω degx pos n
          (C (q+1) d (Fin.snoc (α := fun _ => I) w i)
            (Fin.snoc (α := fun _ => ℕ) k k₀)) := by
  classical
  intro H φ corr
  have hb (x : Fin (q+1) → I) (l : Fin (q+1) → ℕ) :
      corr (q+1) d (fun j => φ (x j)) l = C (q+1) d x l := by
    unfold corr
    rw [Finset.sum_eq_single x]
    · have h (j : Fin (q+1)) : φ (x j) (x j) = 1 := Finsupp.single_eq_same
      simp only [h, Finset.prod_const_one, one_smul]
    · intro y _ hy
      obtain ⟨j,hj⟩ := Function.ne_iff.mp hy
      have h : φ (x j) (y j) = 0 := Finsupp.single_eq_of_ne hj
      rw [Finset.prod_eq_zero (Finset.mem_univ j) h, zero_smul]
    · simp
  let S := EulerStage ω degx pos n
  let term : (Fin (q+1) → I) → S := fun x =>
    (List.ofFn fun j : Fin (q+1) =>
      eulerStageTwist ω degx pos degΓ
        (∑ l : Fin (q+1), if l < j then (deg (x l) : ℤ) else 0) n
        ((φ.baseChange S).repr
          ((Fin.snoc (α := fun _ : Fin (q+1) => S ⊗[ℂ] H)
            (fun j : Fin q => eulerLoopCoeff ω degx pos H n (k j : ℤ) t)
            ((1 : S) ⊗ₜ[ℂ] φ i)) j) (x j))).prod *
      laurentToEulerStage ω degx pos n
        (corr (q+1) d (fun j => φ (x j)) (Fin.snoc (α := fun _ => ℕ) k k₀))
  have hdef : eulerStageCorrelator ω degx pos degΓ corr φ deg n d
      (Fin.snoc (fun j : Fin q => eulerLoopCoeff ω degx pos H n (k j : ℤ) t)
        ((1 : S) ⊗ₜ[ℂ] φ i))
      (Fin.snoc (α := fun _ => ℕ) k k₀) = ∑ x : Fin (q+1) → I, term x := by
    rw [eulerStageCorrelator_def]
  rw [hdef]
  have hsum1 : (∑ x : Fin (q+1) → I, term x) =
      ∑ a : I, ∑ w : Fin q → I, term (Fin.snoc w a) := by
    calc (∑ x : Fin (q+1) → I, term x)
        = ∑ p : I × (Fin q → I), term (Fin.snoc p.2 p.1) := by
          refine Fintype.sum_equiv (Fin.snocEquiv (fun _ : Fin (q+1) => I)).symm
            (fun x => term x) (fun p : I × (Fin q → I) => term (Fin.snoc p.2 p.1)) ?_
          intro x
          simp only [Fin.snocEquiv_symm_apply]
          rw [show Fin.snoc (Fin.init x) (x (Fin.last q)) = x from Fin.snoc_init_self x]
      _ = ∑ a : I, ∑ w : Fin q → I, term (Fin.snoc w a) := by
          rw [Fintype.sum_prod_type]
  rw [hsum1, Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun w hw => ?_
    simp only [term]
    have hlast : (φ.baseChange S).repr
        ((1 : S) ⊗ₜ[ℂ] φ i) i = (1 : S) := by
      rw [Module.Basis.baseChange_repr_tmul, Module.Basis.repr_self]
      simp [Algebra.smul_def]
    rw [List.ofFn_succ_last, List.prod_append, List.prod_singleton]
    simp only [Fin.snoc_last]
    have hlasttw : eulerStageTwist ω degx pos degΓ
        (∑ l : Fin (q+1),
          if l < Fin.last q then
            (deg ((Fin.snoc (α := fun _ : Fin (q+1) => I) w i) l) : ℤ) else 0) n
        ((φ.baseChange S).repr ((1 : S) ⊗ₜ[ℂ] φ i) i) = 1 := by
      rw [hlast]
      simp
    rw [hlasttw, mul_one]
    congr 1
    · apply congrArg List.prod
      apply List.ofFn_inj.mpr
      funext j
      have hexp : (∑ l : Fin (q+1),
            if l < j.castSucc then
              (deg ((Fin.snoc (α := fun _ : Fin (q+1) => I) w i) l) : ℤ) else 0) =
          ∑ l : Fin q, if l < j then (deg (w l) : ℤ) else 0 := by
        rw [Fin.sum_univ_castSucc]
        have h0 : ¬ (Fin.last q < j.castSucc) := by
          exact not_lt.mpr (le_of_lt (Fin.castSucc_lt_last j))
        simp [h0]
      simp only [Fin.snoc_castSucc]
      rw [hexp]
    · rw [hb]
  · intro a ha hne
    refine Finset.sum_eq_zero fun w hw => ?_
    simp only [term]
    have hlast0 : (φ.baseChange S).repr
        ((1 : S) ⊗ₜ[ℂ] φ i) a = 0 := by
      rw [Module.Basis.baseChange_repr_tmul, Module.Basis.repr_self_apply]
      simp [Ne.symm hne]
    rw [List.ofFn_succ_last, List.prod_append, List.prod_singleton]
    simp only [Fin.snoc_last]
    have hlasttw : eulerStageTwist ω degx pos degΓ
        (∑ l : Fin (q+1),
          if l < Fin.last q then
            (deg ((Fin.snoc (α := fun _ : Fin (q+1) => I) w a) l) : ℤ) else 0) n
        ((φ.baseChange S).repr ((1 : S) ⊗ₜ[ℂ] φ i) a) = 0 := by
      rw [hlast0]
      simp
    rw [hlasttw, mul_zero, zero_mul]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

end HodgeAtoms
