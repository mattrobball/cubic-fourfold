module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stage_output
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.moment_word
import TauCeti.Algebra.BigOperators.Finprod
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stage_support
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.masterJ_isBigJPoint.stage_api.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.novikov_completion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.last_word
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.jump_sum
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.jump_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.branch_value.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stage_output.branch_unfold.api

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.branch_value
public noncomputable section
open scoped TensorProduct BigOperators
namespace HodgeAtoms
open QRR

/-- A shifted recurrence determines the moving output as the finite sum of the restricted integer power values divided by mark factorials. -/
theorem bigJFixed_branch_table {Γ J ν M H : Type} [AddCommMonoid Γ] [LinearOrder J] [Fintype ν]
    [AddCommGroup M] [Module (Polynomial ℂ) M] [AddCommGroup H] [Module ℂ H]
    (degΓ : Γ →+ ℤ) (ω : Γ → ℝ) (degx : J → ℤ) (pos : J → ℕ)
    (b : Module.Basis ν (Polynomial ℂ) M) (deg : ν → ℕ) (bd : ν → M)
    (hadd : ∀ d e, ω (d + e) = ω d + ω e)
    (t : ∀ n, EulerLoopStage ω degx pos (ν →₀ ℂ) n)
    (ht : ∀ n, eulerLoopTransition ω degx pos (ν →₀ ℂ) n (t (n + 1)) = t n)
    (h0 : t 0 = 0) (n : ℕ) (hfin : {d | ω d < ((n + 1 : ℕ) : ℝ)}.Finite)
    (hp : t n ∈ Submodule.span ℂ
      {u | ∃ (k : ℕ) (s : EulerStage ω degx pos n) (v : ν →₀ ℂ),
        u = (HahnSeries.single (k : ℤ) s : LaurentSeries (EulerStage ω degx pos n)) ⊗ₜ[ℂ] v})
    (restrict : EulerStage ω degx pos n ⊗[ℂ] (ν →₀ ℂ) →ₗ[ℂ] EulerStage ω degx pos n ⊗[ℂ] H)
    (hr : ∀ s x k, (LinearMap.mulRight ℂ (laurentToEulerStage ω degx pos n
        (LaurentPolynomial.T k))).rTensor H (restrict (stageBasisCoordinates ω degx pos b n s x)) =
        restrict (stageBasisCoordinates ω degx pos b n
          (s * laurentToEulerStage ω degx pos n (LaurentPolynomial.T k)) x))
    (C : ∀ m : ℕ, Γ → (Fin m → ν) → (Fin m → ℕ) → LaurentPolynomial ℂ)
    (D : ∀ m : ℕ, Γ → (Fin (m+1) → ν) → (Fin m → ℕ) → ℤ → LaurentPolynomial ℂ)
    (hc : ∀ (m : ℕ) d, (d ≠ 0 ∨ 3 ≤ m+1) → ∀ idx k,
      (∀ l : ℤ, l < 0 → D m d idx k l =
        C (m+1) d idx (Fin.snoc (α := fun _ => ℕ) k (-l-1).toNat)) ∧
      ∃ (s : Finset ℕ) (c : ℕ → ℂ), ∀ l : ℤ,
        D m d idx k l * LaurentPolynomial.T l =
          ∑ j ∈ s, c j • (D m d idx k (l - ((j : ℤ)+1)) *
            LaurentPolynomial.T (l - ((j : ℤ)+1)))) :
    let B := EulerStage ω degx pos n ⊗[ℂ] H
    let shift (k : ℤ) := (LinearMap.mulRight ℂ
      (laurentToEulerStage ω degx pos n (LaurentPolynomial.T k))).rTensor H
    ∀ U : ℤ → B,
    (∃ (s : Finset ℕ) (c : ℕ → ℂ), ∀ k : ℤ, shift k (U k) =
      ∑ j ∈ s, c j • shift (k - ((j : ℤ) + 1)) (U (k - ((j : ℤ) + 1)))) →
    (∀ k : ℤ, k < 0 → bigJFixed_stageOutput degΓ ω degx pos b deg bd n (t n) restrict C (-k-1).toNat = U k) →
    let stableY := {a : Σ m : ℕ, Γ × (Fin m → ℕ) |
      ¬ (a.1 = 0 ∧ a.2.1 = 0) ∧ ¬ (a.1 = 1 ∧ a.2.1 = 0)}
    let raw := bigJFixed_branchValue degΓ ω degx pos b deg bd n (t n) restrict D
    ∃ (r : ℕ) (ix : Fin r → Σ m : ℕ, Γ × (Fin m → ℕ)), Function.Injective ix ∧
      (∀ i, ix i ∈ stableY) ∧ (∀ x ∈ stableY, x ∉ Set.range ix → ∀ l, raw x l = 0) ∧
      ∀ l : ℤ, U l = ∑ i, algebraMap ℚ ℂ (1 / ((ix i).1.factorial : ℚ)) • raw (ix i) l := by
  classical
  intro B shift U hrec hneg stableY raw
  obtain ⟨S, hS, hzero⟩ := bigJFixed_stage_support degΓ ω degx pos deg hadd t ht h0 n hfin hp
  let extC := fun (m : ℕ) (d : Γ) (u : Fin m → ν →₀ ℂ) (k : Fin m → ℕ) =>
    ∑ j : Fin m → ν, (∏ l, u l (j l)) • C m d j k
  let term := fun (i : ν) (k₀ : ℕ)
      (a : Σ m : ℕ, Γ × (Fin m → ℕ)) =>
    (((a.1.factorial : ℂ)⁻¹ * (-1) ^ (∑ j, a.2.2 j)) •
      Ideal.Quotient.mk (novikovFiltration ω degx pos n) (eulerPolyMonomial Γ degx 0 a.2.1)) *
      eulerStageCorrelator ω degx pos degΓ extC Finsupp.basisSingleOne deg n a.2.1
        (Fin.snoc (α := fun _ => EulerStage ω degx pos n ⊗[ℂ] (ν →₀ ℂ))
          (fun j => eulerLoopCoeff ω degx pos (ν →₀ ℂ) n (a.2.2 j : ℤ) (t n))
          (1 ⊗ₜ[ℂ] Finsupp.single i 1))
        (Fin.snoc (α := fun _ => ℕ) a.2.2 k₀)
  let W : Finset (Σ m : ℕ, Γ × (Fin m → ℕ)) := hS.toFinset.filter (fun x => x ∈ stableY)
  have he (i : ν) (k : ℕ) : (∑ᶠ x ∈ stableY, term i k x) = ∑ x ∈ W, term i k x := by
    refine TauCeti.finsum_mem_eq_sum_filter_of_support_subset _ _ ?_
    intro x hx
    exact Finset.mem_coe.mpr (hS.mem_toFinset.mpr (Classical.byContradiction fun hn =>
      hx (hzero x hn extC i k)))
  let L (i : ν) : EulerStage ω degx pos n →ₗ[ℂ] (EulerStage ω degx pos n ⊗[ℂ] H) :=
    { toFun := fun s => restrict (stageBasisCoordinates ω degx pos b n
        (eulerStageTwist ω degx pos degΓ (deg i) n s) (bd i))
      map_add' := by
        intros
        simp only [map_add, stageBasisCoordinates_def, add_mul, TensorProduct.add_tmul,
          Finset.sum_add_distrib]
      map_smul' := by
        intros
        simp only [map_smul, stageBasisCoordinates_def, smul_mul_assoc, ← TensorProduct.smul_tmul',
          ← Finset.smul_sum, RingHom.id_apply] }
  have hs (k : ℤ) (x : EulerStage ω degx pos n ⊗[ℂ] H) : shift k (shift (-k) x) = x := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul s v =>
      simp only [shift, LinearMap.rTensor_tmul, LinearMap.mulRight_apply, mul_assoc,
        ← map_mul, ← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero,
        map_one, mul_one]
  have hshiftL (i : ν) (s : EulerStage ω degx pos n) (l : ℤ) :
      shift l (L i s) = L i (s * laurentToEulerStage ω degx pos n (LaurentPolynomial.T l)) := by
    have htw : eulerStageTwist ω degx pos degΓ (deg i) n
        (s * laurentToEulerStage ω degx pos n (LaurentPolynomial.T l)) =
        eulerStageTwist ω degx pos degΓ (deg i) n s *
          laurentToEulerStage ω degx pos n (LaurentPolynomial.T l) := by
      rw [map_mul, eulerStageTwist_laurentToEulerStage]
    show (LinearMap.mulRight ℂ (laurentToEulerStage ω degx pos n
        (LaurentPolynomial.T l))).rTensor H
        (restrict (stageBasisCoordinates ω degx pos b n
          (eulerStageTwist ω degx pos degΓ (deg i) n s) (bd i))) =
      restrict (stageBasisCoordinates ω degx pos b n
        (eulerStageTwist ω degx pos degΓ (deg i) n
          (s * laurentToEulerStage ω degx pos n (LaurentPolynomial.T l))) (bd i))
    rw [hr, htw]
  have hscale (m : ℕ) (d : Γ) (k : Fin m → ℕ) :
      (((-1 : ℂ) ^ (∑ j, k j)) •
        Ideal.Quotient.mk (novikovFiltration ω degx pos n) (eulerPolyMonomial Γ degx 0 d)) =
      ((m.factorial : ℂ)) • ((((m.factorial : ℂ))⁻¹ * (-1 : ℂ) ^ (∑ j, k j)) •
        Ideal.Quotient.mk (novikovFiltration ω degx pos n) (eulerPolyMonomial Γ degx 0 d)) := by
    have hne : ((m.factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    rw [smul_smul, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
  have hscalar : ∀ m : ℕ, algebraMap ℚ ℂ (1 / ((m.factorial : ℚ))) =
      ((m.factorial : ℂ))⁻¹ := by
    intro m
    simp [one_div]
  have hraw0 : ∀ (x : Σ m : ℕ, Γ × (Fin m → ℕ)), x ∈ stableY → x ∉ S →
      ∀ l : ℤ, raw x l = 0 := by
    intro x hxstab hxS l
    obtain ⟨m, d, k⟩ := x
    let C' : ∀ m : ℕ, Γ → (Fin m → ν) → (Fin m → ℕ) → LaurentPolynomial ℂ :=
      fun m d idx kk => match m, idx, kk with
        | 0, _, _ => 0
        | m + 1, idx, kk => D m d idx (Fin.init kk) l
    have hC' : ∀ (mm : ℕ) (dd : Γ) (idx : Fin (mm + 1) → ν) (kk : Fin (mm + 1) → ℕ),
        C' (mm + 1) dd idx kk = D mm dd idx (Fin.init kk) l := fun mm dd idx kk => rfl
    let extC' := fun (r : ℕ) (e : Γ) (u : Fin r → ν →₀ ℂ) (kk : Fin r → ℕ) =>
      ∑ j : Fin r → ν, (∏ t, u t (j t)) • C' r e j kk
    have hcorr : ∀ (i : ν) (k₀ : ℕ),
        eulerStageCorrelator ω degx pos degΓ extC' Finsupp.basisSingleOne deg n d
          (Fin.snoc (α := fun _ => EulerStage ω degx pos n ⊗[ℂ] (ν →₀ ℂ))
            (fun j => eulerLoopCoeff ω degx pos (ν →₀ ℂ) n (k j : ℤ) (t n))
            (1 ⊗ₜ[ℂ] Finsupp.single i 1))
          (Fin.snoc (α := fun _ => ℕ) k k₀) =
        ∑ w : Fin m → ν,
          (List.ofFn fun j : Fin m =>
            eulerStageTwist ω degx pos degΓ
              (∑ r : Fin m, if r < j then (deg (w r) : ℤ) else 0) n
              (((Finsupp.basisSingleOne).baseChange (EulerStage ω degx pos n)).repr
                (eulerLoopCoeff ω degx pos (ν →₀ ℂ) n (k j : ℤ) (t n)) (w j))).prod *
          laurentToEulerStage ω degx pos n
            (D m d (Fin.snoc (α := fun _ => ν) w i) k l) := by
      intro i k₀
      have hbasis : ((Finsupp.basisSingleOne : Module.Basis ν ℂ (ν →₀ ℂ)) i) =
          Finsupp.single i 1 := rfl
      rw [← hbasis]
      have h := bigJFixed_last_word ω degx pos degΓ C' deg n d m k i k₀ (t n)
      dsimp only at h
      simp only [extC']
      rw [h]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [hC', Fin.init_snoc]
    have hterm : ∀ i : ν,
        ((((m.factorial : ℂ))⁻¹ * (-1 : ℂ) ^ (∑ j, k j)) •
          Ideal.Quotient.mk (novikovFiltration ω degx pos n)
            (eulerPolyMonomial Γ degx 0 d)) *
          eulerStageCorrelator ω degx pos degΓ extC' Finsupp.basisSingleOne deg n d
            (Fin.snoc (α := fun _ => EulerStage ω degx pos n ⊗[ℂ] (ν →₀ ℂ))
              (fun j => eulerLoopCoeff ω degx pos (ν →₀ ℂ) n (k j : ℤ) (t n))
              (1 ⊗ₜ[ℂ] Finsupp.single i 1))
            (Fin.snoc (α := fun _ => ℕ) k 0) = 0 := by
      intro i
      have h := hzero ⟨m, d, k⟩ hxS extC' i 0
      dsimp only at h
      exact h
    have hzero_i : ∀ i : ν, L i ((((-1 : ℂ) ^ (∑ j, k j)) •
        Ideal.Quotient.mk (novikovFiltration ω degx pos n)
          (eulerPolyMonomial Γ degx 0 d)) *
        (∑ w : Fin m → ν,
          (List.ofFn fun j : Fin m =>
            eulerStageTwist ω degx pos degΓ
              (∑ r : Fin m, if r < j then (deg (w r) : ℤ) else 0) n
              (((Finsupp.basisSingleOne).baseChange (EulerStage ω degx pos n)).repr
                (eulerLoopCoeff ω degx pos (ν →₀ ℂ) n (k j : ℤ) (t n)) (w j))).prod *
          laurentToEulerStage ω degx pos n
            (D m d (Fin.snoc (α := fun _ => ν) w i) k l))) = 0 := by
      intro i
      rw [hscale m d k, smul_mul_assoc, map_smul, ← hcorr i 0, hterm i, map_zero, smul_zero]
    show bigJFixed_branchValue degΓ ω degx pos b deg bd n (t n) restrict D ⟨m, d, k⟩ l = 0
    rw [bigJFixed_branchValue_def]
    refine Finset.sum_eq_zero fun i _ => ?_
    show L i ((((-1 : ℂ) ^ (∑ j, k j)) •
        Ideal.Quotient.mk (novikovFiltration ω degx pos n)
          (eulerPolyMonomial Γ degx 0 d)) *
        (∑ w : Fin m → ν,
          (List.ofFn fun j : Fin m =>
            eulerStageTwist ω degx pos degΓ
              (∑ r : Fin m, if r < j then (deg (w r) : ℤ) else 0) n
              (((Finsupp.basisSingleOne).baseChange (EulerStage ω degx pos n)).repr
                (eulerLoopCoeff ω degx pos (ν →₀ ℂ) n (k j : ℤ) (t n)) (w j))).prod *
          laurentToEulerStage ω degx pos n
            (D m d (Fin.snoc (α := fun _ => ν) w i) k l))) = 0
    exact hzero_i i
  have hneg_eq : ∀ l : ℤ, l < 0 →
      U l = ∑ x ∈ W, (((x.1.factorial : ℂ))⁻¹) • raw x l := by
    intro l hl
    rw [← hneg l hl, bigJFixed_stageOutput_def]
    refine Eq.trans (b := ∑ x ∈ W, ∑ i, L i (term i (-l-1).toNat x)) ?_ ?_
    · calc (∑ i, restrict (stageBasisCoordinates ω degx pos b n
            (eulerStageTwist ω degx pos degΓ (deg i) n
              (∑ᶠ a ∈ stableY, term i (-l-1).toNat a)) (bd i)))
          = ∑ i, L i (∑ᶠ a ∈ stableY, term i (-l-1).toNat a) := rfl
        _ = ∑ i, L i (∑ x ∈ W, term i (-l-1).toNat x) :=
            Finset.sum_congr rfl fun i _ => by rw [he i]
        _ = ∑ i, ∑ x ∈ W, L i (term i (-l-1).toNat x) :=
            Finset.sum_congr rfl fun i _ => map_sum (L i) _ _
        _ = ∑ x ∈ W, ∑ i, L i (term i (-l-1).toNat x) := Finset.sum_comm
    · refine Finset.sum_congr rfl fun x hxW => ?_
      obtain ⟨m, d, k⟩ := x
      obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hxW).2
      have hs : d ≠ 0 ∨ 3 ≤ m + 1 := by
        by_cases hd : d = 0
        · right
          have hm : m ≠ 0 := fun h => h1 ⟨h, hd⟩
          have hn : m ≠ 1 := fun h => h2 ⟨h, hd⟩
          omega
        exact Or.inl hd
      let F : (Fin m → ν) → EulerStage ω degx pos n := fun w =>
        (List.ofFn fun j : Fin m =>
          eulerStageTwist ω degx pos degΓ
            (∑ r : Fin m, if r < j then (deg (w r) : ℤ) else 0) n
            (((Finsupp.basisSingleOne).baseChange (EulerStage ω degx pos n)).repr
              (eulerLoopCoeff ω degx pos (ν →₀ ℂ) n (k j : ℤ) (t n)) (w j))).prod
      let a : LaurentPolynomial ℂ →ₐ[ℂ] EulerStage ω degx pos n :=
        laurentToEulerStage ω degx pos n
      have hcorrC : ∀ i : ν,
          eulerStageCorrelator ω degx pos degΓ extC Finsupp.basisSingleOne deg n d
            (Fin.snoc (α := fun _ => EulerStage ω degx pos n ⊗[ℂ] (ν →₀ ℂ))
              (fun j => eulerLoopCoeff ω degx pos (ν →₀ ℂ) n (k j : ℤ) (t n))
              (1 ⊗ₜ[ℂ] Finsupp.single i 1))
            (Fin.snoc (α := fun _ => ℕ) k (-l-1).toNat) =
          ∑ w : Fin m → ν, F w *
            a (C (m + 1) d (Fin.snoc (α := fun _ => ν) w i)
              (Fin.snoc (α := fun _ => ℕ) k (-l-1).toNat)) := by
        intro i
        have h := bigJFixed_last_word ω degx pos degΓ C deg n d m k i (-l-1).toNat (t n)
        dsimp only at h
        simp only [extC]
        exact h.trans (Finset.sum_congr rfl fun w _ => rfl)
      have hrawfact : raw ⟨m, d, k⟩ l =
          ((m.factorial : ℂ)) • ∑ i, L i (term i (-l-1).toNat ⟨m, d, k⟩) := by
        show bigJFixed_branchValue degΓ ω degx pos b deg bd n (t n) restrict D ⟨m, d, k⟩ l = _
        rw [bigJFixed_branchValue_def, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hinner : (∑ w : Fin m → ν, F w *
              a (D m d (Fin.snoc (α := fun _ => ν) w i) k l)) =
            ∑ w : Fin m → ν, F w *
              a (C (m + 1) d (Fin.snoc (α := fun _ => ν) w i)
                (Fin.snoc (α := fun _ => ℕ) k (-l-1).toNat)) := by
          refine Finset.sum_congr rfl fun w _ => ?_
          congr 1
          exact congrArg _ ((hc m d hs (Fin.snoc (α := fun _ => ν) w i) k).1 l hl)
        calc restrict (stageBasisCoordinates ω degx pos b n
              (eulerStageTwist ω degx pos degΓ (deg i) n
                ((((-1 : ℂ) ^ (∑ j, k j)) •
                    Ideal.Quotient.mk (novikovFiltration ω degx pos n)
                      (eulerPolyMonomial Γ degx 0 d)) *
                  ∑ w : Fin m → ν, F w *
                    a (D m d (Fin.snoc (α := fun _ => ν) w i) k l))) (bd i))
            = L i ((((-1 : ℂ) ^ (∑ j, k j)) •
                Ideal.Quotient.mk (novikovFiltration ω degx pos n)
                  (eulerPolyMonomial Γ degx 0 d)) *
                ∑ w : Fin m → ν, F w *
                  a (D m d (Fin.snoc (α := fun _ => ν) w i) k l)) := rfl
          _ = L i ((((-1 : ℂ) ^ (∑ j, k j)) •
                Ideal.Quotient.mk (novikovFiltration ω degx pos n)
                  (eulerPolyMonomial Γ degx 0 d)) *
                ∑ w : Fin m → ν, F w *
                  a (C (m + 1) d (Fin.snoc (α := fun _ => ν) w i)
                    (Fin.snoc (α := fun _ => ℕ) k (-l-1).toNat))) := by
              rw [hinner]
          _ = ((m.factorial : ℂ)) • L i (((((m.factorial : ℂ))⁻¹ *
                  (-1 : ℂ) ^ (∑ j, k j)) •
                Ideal.Quotient.mk (novikovFiltration ω degx pos n)
                  (eulerPolyMonomial Γ degx 0 d)) *
                ∑ w : Fin m → ν, F w *
                  a (C (m + 1) d (Fin.snoc (α := fun _ => ν) w i)
                    (Fin.snoc (α := fun _ => ℕ) k (-l-1).toNat))) := by
              rw [hscale m d k, smul_mul_assoc, map_smul]
          _ = ((m.factorial : ℂ)) • L i (((((m.factorial : ℂ))⁻¹ *
                  (-1 : ℂ) ^ (∑ j, k j)) •
                Ideal.Quotient.mk (novikovFiltration ω degx pos n)
                  (eulerPolyMonomial Γ degx 0 d)) *
                eulerStageCorrelator ω degx pos degΓ extC Finsupp.basisSingleOne deg n d
                  (Fin.snoc (α := fun _ => EulerStage ω degx pos n ⊗[ℂ] (ν →₀ ℂ))
                    (fun j => eulerLoopCoeff ω degx pos (ν →₀ ℂ) n (k j : ℤ) (t n))
                    (1 ⊗ₜ[ℂ] Finsupp.single i 1))
                  (Fin.snoc (α := fun _ => ℕ) k (-l-1).toNat)) := by
              rw [← hcorrC i]
          _ = ((m.factorial : ℂ)) • L i (term i (-l-1).toNat ⟨m, d, k⟩) := rfl
      rw [hrawfact, smul_smul,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), one_smul]
  have hraw_rec : ∀ (x : Σ m : ℕ, Γ × (Fin m → ℕ)), x ∈ W →
      ∃ (s : Finset ℕ) (c : ℕ → ℂ), ∀ l : ℤ, shift l (raw x l) =
        ∑ j ∈ s, c j • shift (l - ((j : ℤ) + 1)) (raw x (l - ((j : ℤ) + 1))) := by
    intro x hxW
    obtain ⟨m, d, k⟩ := x
    obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hxW).2
    have hs : d ≠ 0 ∨ 3 ≤ m + 1 := by
      by_cases hd : d = 0
      · right
        have hm : m ≠ 0 := fun h => h1 ⟨h, hd⟩
        have hn : m ≠ 1 := fun h => h2 ⟨h, hd⟩
        omega
      exact Or.inl hd
    let scaleNF : EulerStage ω degx pos n := (((-1 : ℂ) ^ (∑ j, k j)) •
      Ideal.Quotient.mk (novikovFiltration ω degx pos n) (eulerPolyMonomial Γ degx 0 d))
    let F : (Fin m → ν) → EulerStage ω degx pos n := fun w =>
      (List.ofFn fun j : Fin m =>
        eulerStageTwist ω degx pos degΓ
          (∑ r : Fin m, if r < j then (deg (w r) : ℤ) else 0) n
          (((Finsupp.basisSingleOne).baseChange (EulerStage ω degx pos n)).repr
            (eulerLoopCoeff ω degx pos (ν →₀ ℂ) n (k j : ℤ) (t n)) (w j))).prod
    let a : LaurentPolynomial ℂ →ₐ[ℂ] EulerStage ω degx pos n :=
      laurentToEulerStage ω degx pos n
    let u : ν → (Fin m → ν) → ℤ → (EulerStage ω degx pos n ⊗[ℂ] H) :=
      fun i w l => L i (scaleNF * (F w *
        a (D m d (Fin.snoc (α := fun _ => ν) w i) k l)))
    let v : ν → (Fin m → ν) → ℤ → (EulerStage ω degx pos n ⊗[ℂ] H) :=
      fun i w l => L i ((scaleNF * F w) *
        a (D m d (Fin.snoc (α := fun _ => ν) w i) k l * LaurentPolynomial.T l))
    have hvu : ∀ (i : ν) (w : Fin m → ν) (l : ℤ), shift l (u i w l) = v i w l := by
      intro i w l
      show shift l (L i (scaleNF * (F w *
          a (D m d (Fin.snoc (α := fun _ => ν) w i) k l)))) =
        L i ((scaleNF * F w) *
          a (D m d (Fin.snoc (α := fun _ => ν) w i) k l * LaurentPolynomial.T l))
      rw [hshiftL]
      have hm := (map_mul a (D m d (Fin.snoc (α := fun _ => ν) w i) k l)
        (LaurentPolynomial.T l)).symm
      have harg : (scaleNF * (F w *
            a (D m d (Fin.snoc (α := fun _ => ν) w i) k l))) *
          a (LaurentPolynomial.T l) =
          (scaleNF * F w) *
            a (D m d (Fin.snoc (α := fun _ => ν) w i) k l *
              LaurentPolynomial.T l) := by
        rw [← hm]
        simp only [mul_assoc]
      rw [harg]
    have hvrec : ∀ (i : ν) (w : Fin m → ν), ∃ (s : Finset ℕ) (c : ℕ → ℂ), ∀ l : ℤ,
        v i w l = ∑ j ∈ s, c j • v i w (l - ((j : ℤ) + 1)) := by
      intro i w
      obtain ⟨s, c, hc2⟩ := (hc m d hs (Fin.snoc (α := fun _ => ν) w i) k).2
      refine ⟨s, c, fun l => ?_⟩
      show L i ((scaleNF * F w) *
          a (D m d (Fin.snoc (α := fun _ => ν) w i) k l * LaurentPolynomial.T l)) =
        ∑ j ∈ s, c j • L i ((scaleNF * F w) *
          a (D m d (Fin.snoc (α := fun _ => ν) w i) k (l - ((j : ℤ) + 1)) *
            LaurentPolynomial.T (l - ((j : ℤ) + 1))))
      rw [hc2 l]
      simp only [map_sum, map_smul, Finset.mul_sum, mul_smul_comm]
    have hv_i : ∀ i : ν, ∃ (s : Finset ℕ) (c : ℕ → ℂ), ∀ l : ℤ,
        shift l (∑ w, u i w l) =
          ∑ j ∈ s, c j • shift (l - ((j : ℤ) + 1)) (∑ w, u i w (l - ((j : ℤ) + 1))) := by
      intro i
      obtain ⟨s, c, hc⟩ := bigJFixed_jump_sum Finset.univ (fun w l => v i w l)
        (fun w _ => hvrec i w)
      refine ⟨s, c, fun l => ?_⟩
      have hcl := hc l
      dsimp only at hcl
      have hsumv : ∀ l : ℤ, (∑ w, v i w l) = shift l (∑ w, u i w l) := by
        intro l
        rw [map_sum]
        exact Finset.sum_congr rfl fun w _ => (hvu i w l).symm
      rw [← hsumv l, hcl]
      exact Finset.sum_congr rfl fun j _ => by rw [← hsumv (l - ((j : ℤ) + 1))]
    obtain ⟨s, c, hc⟩ := bigJFixed_jump_sum Finset.univ
      (fun i l => shift l (∑ w, u i w l)) (fun i _ => hv_i i)
    refine ⟨s, c, fun l => ?_⟩
    have hcl := hc l
    dsimp only at hcl
    have hraw_eq : ∀ l : ℤ, raw ⟨m, d, k⟩ l = ∑ i, ∑ w, u i w l := by
      intro l
      show bigJFixed_branchValue degΓ ω degx pos b deg bd n (t n) restrict D ⟨m, d, k⟩ l =
        ∑ i, ∑ w, u i w l
      rw [bigJFixed_branchValue_def]
      refine Finset.sum_congr rfl fun i _ => ?_
      calc restrict (stageBasisCoordinates ω degx pos b n
            (eulerStageTwist ω degx pos degΓ (deg i) n
              (scaleNF * ∑ w, F w *
                a (D m d (Fin.snoc (α := fun _ => ν) w i) k l))) (bd i))
          = L i (scaleNF * ∑ w, F w *
              a (D m d (Fin.snoc (α := fun _ => ν) w i) k l)) := rfl
        _ = L i (∑ w, scaleNF * (F w *
              a (D m d (Fin.snoc (α := fun _ => ν) w i) k l))) := by
            rw [Finset.mul_sum]
        _ = ∑ w, L i (scaleNF * (F w *
              a (D m d (Fin.snoc (α := fun _ => ν) w i) k l))) :=
            map_sum (L i) _ _
        _ = ∑ w, u i w l := rfl
    have hsumshift : ∀ l : ℤ, (∑ i, shift l (∑ w, u i w l)) =
        shift l (raw ⟨m, d, k⟩ l) := by
      intro l
      rw [hraw_eq l, map_sum]
    rw [← hsumshift l, hcl]
    exact Finset.sum_congr rfl fun j _ => by rw [← hsumshift (l - ((j : ℤ) + 1))]
  have hU'_rec : ∃ (s : Finset ℕ) (c : ℕ → ℂ), ∀ l : ℤ,
      shift l (∑ x ∈ W, (((x.1.factorial : ℂ))⁻¹) • raw x l) =
        ∑ j ∈ s, c j • shift (l - ((j : ℤ) + 1))
          (∑ x ∈ W, (((x.1.factorial : ℂ))⁻¹) • raw x (l - ((j : ℤ) + 1))) := by
    have hper : ∀ x ∈ W, ∃ (s : Finset ℕ) (c : ℕ → ℂ), ∀ l : ℤ,
        (((x.1.factorial : ℂ))⁻¹) • shift l (raw x l) =
          ∑ j ∈ s, c j • ((((x.1.factorial : ℂ))⁻¹) •
            shift (l - ((j : ℤ) + 1)) (raw x (l - ((j : ℤ) + 1)))) := by
      intro x hx
      obtain ⟨s, c, hc⟩ := hraw_rec x hx
      refine ⟨s, c, fun l => ?_⟩
      rw [hc l, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      exact smul_comm _ _ _
    obtain ⟨s, c, hc⟩ := bigJFixed_jump_sum W
      (fun x l => (((x.1.factorial : ℂ))⁻¹) • shift l (raw x l)) hper
    refine ⟨s, c, fun l => ?_⟩
    have hcl := hc l
    dsimp only at hcl
    have hsum (l : ℤ) : shift l (∑ x ∈ W, (((x.1.factorial : ℂ))⁻¹) • raw x l) =
        ∑ x ∈ W, (((x.1.factorial : ℂ))⁻¹) • shift l (raw x l) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [map_smul]
    rw [hsum l, hcl]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hsum (l - ((j : ℤ) + 1))]
  obtain ⟨uS, uC, huC⟩ := hrec
  obtain ⟨vS, vC, hvC⟩ := hU'_rec
  have heq_shift : ∀ l : ℤ, shift l (U l) =
      shift l (∑ x ∈ W, (((x.1.factorial : ℂ))⁻¹) • raw x l) := by
    have huniq := bigJFixed_jump_unique (fun l => shift l (U l))
      (fun l => shift l (∑ x ∈ W, (((x.1.factorial : ℂ))⁻¹) • raw x l))
      ⟨uS, uC, huC⟩ ⟨vS, vC, hvC⟩
      ⟨0, fun k hk => by rw [hneg_eq k hk]⟩
    intro l
    exact congrFun huniq l
  have hU (l : ℤ) : U l = ∑ x ∈ W, (((x.1.factorial : ℂ))⁻¹) • raw x l := by
    have h1 := hs (-l) (U l)
    have h2 := hs (-l) (∑ x ∈ W, (((x.1.factorial : ℂ))⁻¹) • raw x l)
    simp only [neg_neg] at h1 h2
    rw [heq_shift l] at h1
    rw [← h1, h2]
  refine ⟨Fintype.card ↥W, fun i => ((Fintype.equivFin ↥W).symm i).val, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    exact (Fintype.equivFin ↥W).symm.injective (Subtype.ext hab)
  · intro i
    exact (Finset.mem_filter.mp ((Fintype.equivFin ↥W).symm i).property).2
  · intro x hxstab hxrange l
    refine hraw0 x hxstab ?_ l
    intro hxS
    refine hxrange ⟨(Fintype.equivFin ↥W) ⟨x, Finset.mem_filter.mpr
      ⟨hS.mem_toFinset.mpr hxS, hxstab⟩⟩, ?_⟩
    simp
  · intro l
    rw [hU l]
    calc (∑ x ∈ W, (((x.1.factorial : ℂ))⁻¹) • raw x l)
        = ∑ y : ↥W, (((y.val.1.factorial : ℂ))⁻¹) • raw y.val l :=
          (Finset.sum_coe_sort W _).symm
      _ = ∑ i, (((((Fintype.equivFin ↥W).symm i).val.1.factorial : ℂ))⁻¹) •
            raw ((Fintype.equivFin ↥W).symm i).val l :=
          (Equiv.sum_comp (Fintype.equivFin ↥W).symm _).symm
      _ = ∑ i, algebraMap ℚ ℂ
            (1 / ((((Fintype.equivFin ↥W).symm i).val.1.factorial : ℚ))) •
            raw ((Fintype.equivFin ↥W).symm i).val l := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hscalar]

end HodgeAtoms
