module

public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.j_function_public.jStage
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.stage_correlator
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.j_term_coordinates
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.masterCenterGaussian_finite.basis
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.definitions.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.koszul_word
import TauCeti.RingTheory.HahnSeries.Addition
import Mathlib.Tactic

public noncomputable section

open scoped TensorProduct Classical

namespace HodgeAtoms.QRR

variable {D B J H : Type} [AddCommMonoid D] [LinearOrder B] [Ring H] [Algebra ℂ H]
    [Fintype J] [DecidableEq J] {M : ℕ}
    (degD : D →+ ℤ) (ω : D → ℝ) (wt : B → ℤ) (pos : B → ℕ)
    (ψ : Module.Basis J ℂ H) (degree : J → ℕ) (w : J → ℂˣ) (e : J ≃ Fin M)
    (corr : ∀ m : ℕ, D → (Fin m → H) → (Fin m → ℕ) → Polynomial ℂ)
    (hcorr : ∀ (m : ℕ) (d : D) (k : Fin (m+1) → ℕ) (u : Fin m → J) (i : J),
      corr (m+1) d (fun j => ((ψ.unitsSMul w).reindex e)
        ((Fin.snoc (α := fun _ => Fin M) (e ∘ u) (e i)) j)) k =
        ((∏ j, (w (u j) : ℂ)) * (w i : ℂ)) •
          corr (m+1) d (fun j => ψ ((Fin.snoc (α := fun _ => J) u i) j)) k)
    (n : ℕ) (t : LoopStage ω wt pos H n)
    (hx : ∀ k a, loopCoord ω wt pos ψ n k a t ∈ stageParity degD ω wt pos n ((degree a : ℤ) : ZMod 2))
    (hx' : ∀ k a, loopCoord ω wt pos ((ψ.unitsSMul w).reindex e) n k a t ∈
      stageParity degD ω wt pos n ((degree (e.symm a) : ℤ) : ZMod 2))

include hcorr hx hx' in
/-- Reindexing the input words cancels the rescaling at all input slots.
Only the final basis insertion supplies a scalar. -/
theorem stageCorrelator_snoc_rescale (m : ℕ) (d : D) (k : Fin m → ℕ) (i : J) (q : ℕ) :
    stageCorrelator degD ω wt pos corr ((ψ.unitsSMul w).reindex e) (degree ∘ e.symm) n d
      (Fin.snoc (α := fun _ => Stage ω wt pos n ⊗[ℂ] H)
        (fun j => loopCoeff ω wt pos n (k j : ℤ) t) (1 ⊗ₜ[ℂ] ((ψ.unitsSMul w).reindex e) (e i)))
      (Fin.snoc (α := fun _ => ℕ) k q) =
    (w i : ℂ) • stageCorrelator degD ω wt pos corr ψ degree n d
      (Fin.snoc (α := fun _ => Stage ω wt pos n ⊗[ℂ] H)
        (fun j => loopCoeff ω wt pos n (k j : ℤ) t) (1 ⊗ₜ[ℂ] ψ i))
      (Fin.snoc (α := fun _ => ℕ) k q) := by
  have hprod {A : Type} [Ring A] [Algebra ℂ A] {m : ℕ} (u : Fin m → ℂ) (x : Fin m → A) :
      (List.ofFn fun j => u j • x j).prod = (∏ j, u j) • (List.ofFn x).prod := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons,
        ih (fun j => u j.succ) (fun j => x j.succ), smul_mul_smul_comm, Fin.prod_univ_succ]
  have hword {A : Type} [Ring A] [Algebra ℂ A] {m : ℕ} (u : Fin m → ℂ)
      (x : Fin m → A) (a : Fin m → ℤ) :
      wordProd a (fun j => u j • x j) = (∏ j, u j) • wordProd a x := by
    rw [wordProd_def, wordProd_def, hprod, smul_comm]
  rw [stageCorrelator_snoc _ _ _ _ ((ψ.unitsSMul w).reindex e) (degree ∘ e.symm) corr n t hx' m d k (e i) q,
    stageCorrelator_snoc _ _ _ _ ψ degree corr n t hx m d k i q, Finset.smul_sum,
    ← (Equiv.arrowCongr (Equiv.refl (Fin m)) e).sum_comp]
  refine Finset.sum_congr rfl fun u _ => ?_
  have hloop (j : Fin m) : loopCoord ω wt pos ((ψ.unitsSMul w).reindex e) n (k j) (e (u j)) t =
      (↑((w (u j))⁻¹) : ℂ) • loopCoord ω wt pos ψ n (k j) (u j) t := by
    rw [loopCoord_rescale, e.symm_apply_apply]
  have heu : (Equiv.arrowCongr (Equiv.refl (Fin m)) e) u = e ∘ u := rfl
  rw [heu, hcorr]
  simp only [Function.comp_apply, e.symm_apply_apply, hloop]
  rw [hword, map_smul, smul_mul_smul_comm, ← mul_assoc, ← Finset.prod_mul_distrib]
  have hcancel (a : ℂˣ) : (↑(a⁻¹) : ℂ) * (a : ℂ) = 1 := by simp
  simp only [hcancel, Finset.prod_const_one, one_mul]

include hcorr hx hx' in
/-- Cancellation with the contragredient dual at the output of the J stage. -/
theorem jStage_rescale (v : J → H) (v' : Fin M → H) (hd : ∀ i, (w i : ℂ) • v' (e i) = v i)
    (N : ℕ) (c : ℕ → H) :
    jStage degD ω wt pos corr ((ψ.unitsSMul w).reindex e) (degree ∘ e.symm) v' N c n t =
    jStage degD ω wt pos corr ψ degree v N c n t := by
  rw [jStage_def, jStage_def]
  congr 1
  symm
  let E : (Σ m : ℕ, D × (Fin m → ℕ) × J × ℕ) → (Σ m : ℕ, D × (Fin m → ℕ) × Fin M × ℕ) :=
    fun ⟨m,d,k,i,q⟩ => ⟨m,d,k,e i,q⟩
  refine finsum_mem_eq_of_bijOn E ⟨?_,?_,?_⟩ ?_
  · rintro ⟨m,d,k,i,q⟩ h
    exact (mem_JIndex_iff ..).mpr ((mem_JIndex_iff ..).mp h)
  · let E' : (Σ m : ℕ, D × (Fin m → ℕ) × Fin M × ℕ) → (Σ m : ℕ, D × (Fin m → ℕ) × J × ℕ) :=
      fun ⟨m,d,k,i,q⟩ => ⟨m,d,k,e.symm i,q⟩
    have he : Function.LeftInverse E' E := by
      rintro ⟨m,d,k,i,q⟩
      simp [E,E']
    exact he.injective.injOn
  · rintro ⟨m,d,k,i,q⟩ h
    refine ⟨⟨m,d,k,e.symm i,q⟩, (mem_JIndex_iff ..).mpr ((mem_JIndex_iff ..).mp h), ?_⟩
    simp [E]
  · rintro ⟨m,d,k,i,q⟩ _
    dsimp only [E]
    rw [jTerm_def, jTerm_def]
    have hs := stageCorrelator_snoc_rescale degD ω wt pos ψ degree w e corr hcorr n t hx hx' m d k i q
    refine Finset.sum_congr rfl fun j _ => ?_
    have hδ : (degree ∘ e.symm) (e i) = degree i := by simp
    rw [hs, hδ, mul_smul_comm, map_smul, mul_smul_comm, TauCeti.hahnSeries_single_smul,
      TensorProduct.smul_tmul, ← mul_smul_comm, hd]

end HodgeAtoms.QRR
