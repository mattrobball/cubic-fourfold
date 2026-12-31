module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.j_function
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.loop_module_public.loopTransition
import HodgeAtoms.Nodes.«def».qrr_normalized_twist.j_function.api
import HodgeAtoms.Nodes.«def».qrr_normalized_twist.j_function.transition.api
import HodgeAtoms.Nodes.«def».qrr_normalized_twist.j_function.vanishing.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.stage_small

public noncomputable section

open scoped TensorProduct DirectSum

namespace HodgeAtoms.QRR

variable {Γ J : Type} [AddCommMonoid Γ] [LinearOrder J] (degΓ : Γ →+ ℤ)
  (ω : Γ → ℝ) (degx : J → ℤ) (pos : J → ℕ) {H : Type} [Ring H] [Algebra ℂ H]
  {I : Type} [Fintype I]

/-- The coordinates of the coefficients of a compatible family that is zero in the first stage are
small, also after a sign operator. -/
theorem stageTwist_repr_loopCoeff_mem_stageSmall (φ : Module.Basis I ℂ H)
    (t : ∀ n, LoopStage ω degx pos H n)
    (ht : ∀ n, loopTransition ω degx pos H n (t (n + 1)) = t n) (h0 : t 0 = 0)
    (q k : ℤ) (i : I) (n : ℕ) :
    stageTwist degΓ ω degx pos q n
      ((φ.baseChange (Stage ω degx pos n)).repr (loopCoeff ω degx pos n k (t n)) i) ∈
        stageSmall ω degx pos n := by
  refine stageSmall_of_transition ω degx pos (fun n => stageTwist degΓ ω degx pos q n
    ((φ.baseChange (Stage ω degx pos n)).repr (loopCoeff ω degx pos n k (t n)) i))
    (fun m => ?_) ?_ n
  · refine (stageTransition_stageTwist degΓ ω degx pos q m _).trans (congrArg _ ?_)
    refine (stageTransition_baseChange_repr ω degx pos φ m _ i).trans ?_
    rw [loopCoeff_loopTransition, ht m]
  · show stageTwist degΓ ω degx pos q 0
      ((φ.baseChange (Stage ω degx pos 0)).repr (loopCoeff ω degx pos 0 k (t 0)) i) = 0
    rw [h0, map_zero, map_zero, Finsupp.zero_apply, map_zero]

variable {ω} in
/-- A term of the J-function with many insertions of a compatible family that is zero in the first
stage is zero. -/
theorem jTerm_eq_zero_of_arity (hω : ∀ d e, ω (d + e) = ω d + ω e) (hω0 : ∀ d, 0 ≤ ω d)
    (corr : ∀ m : ℕ, Γ → (Fin m → H) → (Fin m → ℕ) → Polynomial ℂ)
    (φ : Module.Basis I ℂ H) (deg : I → ℕ) (φdual : I → H) (N : ℕ) (c : ℕ → H)
    (t : ∀ n, LoopStage ω degx pos H n)
    (ht : ∀ n, loopTransition ω degx pos H n (t (n + 1)) = t n) (h0 : t 0 = 0)
    (n m : ℕ) (hm : 3 * (n + 1) ≤ m) (d : Γ) (k : Fin m → ℕ) (i : I) (k₀ : ℕ) :
    jTerm degΓ ω degx pos corr φ deg φdual N c n (t n) ⟨m, d, k, i, k₀⟩ = 0 := by
  refine jTerm_eq_zero degΓ ω degx pos corr φ deg φdual N c n (t n) m d k i k₀ (Or.inr ?_)
  refine stageCorrelator_eq_zero degΓ ω degx pos corr φ deg n d _ _ fun w => Or.inl ?_
  rw [List.ofFn_succ', List.concat_eq_append, List.prod_append]
  refine mul_eq_zero_of_left (stageSmall_prod degx pos hω hω0 n _ ?_ fun x hx => ?_) _
  · rw [List.length_ofFn]
    exact hm
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
    rw [Fin.snoc_castSucc]
    exact stageTwist_repr_loopCoeff_mem_stageSmall degΓ ω degx pos φ t ht h0 _ _ _ n

variable {ω} in
/-- At a compatible family of inputs that is zero in the first stage, only finitely many terms of the
J-function are nonzero in a stage, if there are finitely many classes of bounded energy and the
correlators vanish for large total `ψ`-power. -/
theorem jTerm_finite_support (hω : ∀ d e, ω (d + e) = ω d + ω e) (hω0 : ∀ d, 0 ≤ ω d)
    (corr : ∀ m : ℕ, Γ → (Fin m → H) → (Fin m → ℕ) → Polynomial ℂ)
    (φ : Module.Basis I ℂ H) (deg : I → ℕ) (φdual : I → H) (N : ℕ) (c : ℕ → H)
    (t : ∀ n, LoopStage ω degx pos H n)
    (ht : ∀ n, loopTransition ω degx pos H n (t (n + 1)) = t n) (h0 : t 0 = 0) (n : ℕ)
    (hD : {d : Γ | ω d < (n : ℝ) + 1}.Finite)
    (B : ℕ → Γ → ℕ) (hB : ∀ m d a k, B m d < ∑ j, k j → corr m d a k = 0) :
    (Function.support fun a => jTerm degΓ ω degx pos corr φ deg φdual N c n (t n) a).Finite := by
  classical
  let b : ℕ := ∑ m ∈ Finset.range (3 * (n + 1)), ∑ d ∈ hD.toFinset, B (m + 1) d
  refine Set.Finite.subset (s := ⋃ m ∈ (Finset.range (3 * (n + 1)) : Set ℕ),
    ⋃ d ∈ {d : Γ | ω d < (n : ℝ) + 1}, Set.range
      (fun p : (Fin m → Fin (b + 1)) × I × Fin (b + 1) =>
        (⟨m, d, fun j => (p.1 j).val, p.2.1, p.2.2.val⟩ : Σ m : ℕ, Γ × (Fin m → ℕ) × I × ℕ))) ?_ ?_
  · exact (Finset.finite_toSet _).biUnion fun m _ => hD.biUnion fun d _ => Set.finite_range _
  rintro ⟨m, d, k, i, k₀⟩ hne
  have hm : m < 3 * (n + 1) := by
    by_contra h
    exact hne (jTerm_eq_zero_of_arity degΓ degx pos hω hω0 corr φ deg φdual N c t ht h0 n m
      (not_lt.mp h) d k i k₀)
  have hd : ω d < (n : ℝ) + 1 := by
    by_contra h
    refine hne (jTerm_eq_zero degΓ ω degx pos corr φ deg φdual N c n (t n) m d k i k₀ (Or.inl ?_))
    refine Ideal.Quotient.eq_zero_iff_mem.mpr ?_
    exact TwoSidedIdeal.subset_span (Or.inr (Or.inl ⟨d, by push_cast; exact not_lt.mp h, rfl⟩))
  have hk : ∑ j, (Fin.snoc (α := fun _ => ℕ) k k₀ : Fin (m + 1) → ℕ) j ≤ b := by
    by_contra h
    refine hne (jTerm_eq_zero degΓ ω degx pos corr φ deg φdual N c n (t n) m d k i k₀ (Or.inr ?_))
    refine stageCorrelator_eq_zero degΓ ω degx pos corr φ deg n d _ _ fun w => Or.inr ?_
    refine hB _ _ _ _ (lt_of_le_of_lt ?_ (not_le.mp h))
    exact (Finset.single_le_sum (f := B (m + 1)) (fun _ _ => Nat.zero_le _)
      (hD.mem_toFinset.mpr hd)).trans (Finset.single_le_sum
        (f := fun m => ∑ d ∈ hD.toFinset, B (m + 1) d) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.mpr hm))
  rw [Fin.sum_univ_castSucc, Fin.snoc_last] at hk
  have hk1 : ∀ j, k j ≤ b := fun j => by
    have h1 := Finset.single_le_sum (f := fun j : Fin m =>
      (Fin.snoc (α := fun _ => ℕ) k k₀ : Fin (m + 1) → ℕ) j.castSucc)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    simp only [Fin.snoc_castSucc] at h1 hk
    omega
  refine Set.mem_biUnion (Finset.mem_coe.mpr (Finset.mem_range.mpr hm)) (Set.mem_biUnion hd ?_)
  exact ⟨⟨fun j => ⟨k j, Nat.lt_succ_of_le (hk1 j)⟩, i, ⟨k₀, Nat.lt_succ_of_le (by omega)⟩⟩, rfl⟩

end HodgeAtoms.QRR
