module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.euler_twist
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.euler_twist.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.novikov_completion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.filtration_power
import Mathlib.Algebra.BigOperators.Fin
import TauCeti.LinearAlgebra.TensorProduct.Basis

public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicTopology TauCeti.AlgebraicGeometry
open scoped TensorProduct BigOperators

namespace HodgeAtoms.QRR

/-- The ordered stage correlator vanishes before inserting the dual class or
Novikov weight, even for Laurent-valued correlators on a vector space. -/
theorem eulerStageCorrelator_eq_zero_of_arity_ge {Γ Γ' J : Type} [AddCommMonoid Γ] [AddCommMonoid Γ']
    [LinearOrder J] (degΓ' : Γ' →+ ℤ) (ω' : Γ' → ℝ) (degx : J → ℤ) (pos : J → ℕ)
    {H : Type} [AddCommGroup H] [Module ℂ H] {I : Type} [Fintype I]
    (corr : ∀ m : ℕ, Γ → (Fin m → H) → (Fin m → ℕ) → LaurentPolynomial ℂ)
    (φ : Module.Basis I ℂ H) (deg : I → ℕ)
    (t : ∀ n, EulerLoopStage ω' degx pos H n)
    (ht_compat : ∀ n, eulerLoopTransition ω' degx pos H n (t (n + 1)) = t n)
    (ht_zero : t 0 = 0)
    (hωadd : ∀ d e : Γ', ω' (d + e) = ω' d + ω' e)
    (n m : ℕ) (d : Γ) (k : Fin m → ℕ) (i : I) (k₀ : ℕ) (hm : 2 * n + 1 ≤ m) :
    eulerStageCorrelator ω' degx pos degΓ' corr φ deg n d
      (Fin.snoc (α := fun _ => EulerStage ω' degx pos n ⊗[ℂ] H)
        (fun j => eulerLoopCoeff ω' degx pos H n ((k j : ℤ)) (t n)) (1 ⊗ₜ[ℂ] φ i))
      (Fin.snoc k k₀) = 0 := by
  have hcoeff_trans_gen : ∀ (j : ℕ) (c : ℤ) (x : EulerLoopStage ω' degx pos H (j + 1)),
      eulerLoopCoeff ω' degx pos H j c (eulerLoopTransition ω' degx pos H j x) =
        TensorProduct.map (eulerStageTransition ω' degx pos j).toLinearMap LinearMap.id
          (eulerLoopCoeff ω' degx pos H (j + 1) c x) := by
    intro j c x
    induction x using TensorProduct.inductionOn with
    | tmul f h =>
        simp only [eulerLoopCoeff_def, eulerLoopTransition_def, eulerLaurentTransition_apply,
          TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.rTensor_tmul,
          HahnSeries.coeff.linearMap_apply, AlgHom.toLinearMap_apply]
        congr 1
    | add x y hx hy => simp only [map_add, hx, hy]
  have hrepr_map : ∀ (j : ℕ) (c : ℤ) (idx : I),
      (eulerStageTransition ω' degx pos j).toLinearMap
          ((φ.baseChange (EulerStage ω' degx pos (j + 1))).repr
            (eulerLoopCoeff ω' degx pos H (j + 1) c (t (j + 1))) idx) =
        (φ.baseChange (EulerStage ω' degx pos j)).repr
          (eulerLoopCoeff ω' degx pos H j c (t j)) idx := by
    intro j c idx
    rw [← ht_compat j, hcoeff_trans_gen j c (t (j + 1))]
    exact Module.Basis.map_baseChange_repr φ _ _ _
  have hfact : ∀ (j : ℕ) (x : EulerPoly Γ' degx),
      eulerStageTransition ω' degx pos j
          (Ideal.Quotient.mk (novikovFiltration ω' degx pos (j + 1)) x) =
        Ideal.Quotient.mk (novikovFiltration ω' degx pos j) x := by
    intro j x
    rw [eulerStageTransition_def]
    exact Ideal.Quotient.factor_mk (novikovFiltration_descending ω' degx pos j) x
  have hcoeff_mem : ∀ (j : ℕ) (c : ℤ) (idx : I), ∃ x : EulerPoly Γ' degx,
      x ∈ novikovFiltration ω' degx pos 0 ∧
      Ideal.Quotient.mk (novikovFiltration ω' degx pos j) x =
        (φ.baseChange (EulerStage ω' degx pos j)).repr
          (eulerLoopCoeff ω' degx pos H j c (t j)) idx := by
    intro j
    induction j with
    | zero =>
        intro c idx
        exact ⟨0, Submodule.zero_mem _, by simp [ht_zero]⟩
    | succ j ih =>
        intro c idx
        obtain ⟨x0, hx0F, hx0⟩ := ih c idx
        obtain ⟨x1, hx1⟩ : ∃ x : EulerPoly Γ' degx,
            Ideal.Quotient.mk (novikovFiltration ω' degx pos (j + 1)) x =
              (φ.baseChange (EulerStage ω' degx pos (j + 1))).repr
                (eulerLoopCoeff ω' degx pos H (j + 1) c (t (j + 1))) idx :=
          Ideal.Quotient.mk_surjective _
        have h1 : Ideal.Quotient.mk (novikovFiltration ω' degx pos j) x1 =
            (φ.baseChange (EulerStage ω' degx pos j)).repr
              (eulerLoopCoeff ω' degx pos H j c (t j)) idx := by
          rw [← hfact j x1, hx1]
          exact hrepr_map j c idx
        have hdiff : x1 - x0 ∈ novikovFiltration ω' degx pos j := by
          rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hx0, h1, sub_self]
        have hmem0 : x1 - x0 ∈ novikovFiltration ω' degx pos 0 :=
          novikovFiltration_le_stageZero ω' degx pos j hdiff
        have hx1F : x1 ∈ novikovFiltration ω' degx pos 0 := by
          have heq : x1 = (x1 - x0) + x0 := (sub_add_cancel x1 x0).symm
          rw [heq]
          exact add_mem hmem0 hx0F
        exact ⟨x1, hx1F, hx1⟩
  rw [eulerStageCorrelator_def]
  refine Finset.sum_eq_zero fun idx _ => ?_
  have hfac : ∀ j : Fin m, ∃ x : EulerPoly Γ' degx,
      x ∈ novikovFiltration ω' degx pos 0 ∧
      eulerStageTwist ω' degx pos degΓ'
          (∑ l : Fin (m + 1), if l < Fin.castSucc j then (deg (idx l) : ℤ) else 0) n
          ((φ.baseChange (EulerStage ω' degx pos n)).repr
            ((Fin.snoc (α := fun _ => EulerStage ω' degx pos n ⊗[ℂ] H)
              (fun jj => eulerLoopCoeff ω' degx pos H n ((k jj : ℤ)) (t n))
              (1 ⊗ₜ[ℂ] φ i)) (Fin.castSucc j)) (idx (Fin.castSucc j))) =
        Ideal.Quotient.mk (novikovFiltration ω' degx pos n) x := by
    intro j
    obtain ⟨x, hxF, hx⟩ := hcoeff_mem n ((k j : ℤ)) (idx (Fin.castSucc j))
    refine ⟨eulerKoszulTwist degx degΓ'
        (∑ l : Fin (m + 1), if l < Fin.castSucc j then (deg (idx l) : ℤ) else 0) x,
      eulerKoszulTwist_mem_novikovFiltration ω' degx pos degΓ'
        (∑ l : Fin (m + 1), if l < Fin.castSucc j then (deg (idx l) : ℤ) else 0) 0 x hxF, ?_⟩
    rw [Fin.snoc_castSucc, ← hx, eulerStageTwist_mk]
  choose x hxF hxfac using hfac
  have hmem : (List.ofFn x).prod ∈ novikovFiltration ω' degx pos n := by
    refine prod_mem_novikovFiltration_of_length_ge ω' degx pos hωadd n _ (fun y hy => ?_)
      (by rw [List.length_ofFn]; exact hm)
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hy
    exact hxF j
  have hfirst0 : (List.ofFn (fun j : Fin m => eulerStageTwist ω' degx pos degΓ'
        (∑ l : Fin (m + 1), if l < Fin.castSucc j then (deg (idx l) : ℤ) else 0) n
        ((φ.baseChange (EulerStage ω' degx pos n)).repr
          ((Fin.snoc (α := fun _ => EulerStage ω' degx pos n ⊗[ℂ] H)
            (fun jj => eulerLoopCoeff ω' degx pos H n ((k jj : ℤ)) (t n))
            (1 ⊗ₜ[ℂ] φ i)) (Fin.castSucc j)) (idx (Fin.castSucc j))))).prod = 0 := by
    have hfirst : (List.ofFn (fun j : Fin m => eulerStageTwist ω' degx pos degΓ'
          (∑ l : Fin (m + 1), if l < Fin.castSucc j then (deg (idx l) : ℤ) else 0) n
          ((φ.baseChange (EulerStage ω' degx pos n)).repr
            ((Fin.snoc (α := fun _ => EulerStage ω' degx pos n ⊗[ℂ] H)
              (fun jj => eulerLoopCoeff ω' degx pos H n ((k jj : ℤ)) (t n))
              (1 ⊗ₜ[ℂ] φ i)) (Fin.castSucc j)) (idx (Fin.castSucc j))))).prod =
        Ideal.Quotient.mk (novikovFiltration ω' degx pos n)
          ((List.ofFn x).prod) := by
      rw [map_list_prod, List.map_ofFn]
      congr 2
      funext j
      exact hxfac j
    rw [hfirst, Ideal.Quotient.eq_zero_iff_mem.mpr hmem]
  rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, hfirst0]
  simp

/-- Arity cutoff for an `eulerJTerm`: for a compatible family of inputs `t` with `t 0 = 0`, every
coefficient of `t` at stage `n` lies in the image of the stage-zero filtration ideal (its
transition to stage `0` is the coefficient of `t 0 = 0`), Koszul twists preserve that ideal, and
a product of at least `2n + 1` such factors lies in the stage-`n` filtration ideal. Hence the
term vanishes already at `m ≥ 2n + 1` insertions (the final insertion is arbitrary). -/
theorem eulerJTerm_eq_zero_of_arity_ge {Γ Γ' J : Type} [AddCommMonoid Γ] [AddCommMonoid Γ']
    [LinearOrder J] (degΓ' : Γ' →+ ℤ) (ω' : Γ' → ℝ) (degx : J → ℤ) (pos : J → ℕ)
    (emb : Γ →+ Γ') {H : Type} [Ring H] [Algebra ℂ H] {I : Type} [Fintype I]
    (corr : ∀ m : ℕ, Γ → (Fin m → H) → (Fin m → ℕ) → LaurentPolynomial ℂ)
    (φ : Module.Basis I ℂ H) (deg : I → ℕ) (dualClass : I → LaurentPolynomial ℂ ⊗[ℂ] H)
    (novikovWeight : Γ → LaurentPolynomial ℂ)
    (t : ∀ n, EulerLoopStage ω' degx pos H n)
    (ht_compat : ∀ n, eulerLoopTransition ω' degx pos H n (t (n + 1)) = t n)
    (ht_zero : t 0 = 0)
    (hωadd : ∀ d e : Γ', ω' (d + e) = ω' d + ω' e)
    (n : ℕ) (a : Σ m : ℕ, Γ × (Fin m → ℕ) × I × ℕ) (hm : 2 * n + 1 ≤ a.1) :
    eulerJTerm degΓ' ω' degx pos emb corr φ deg dualClass novikovWeight n (t n) a = 0 := by
  obtain ⟨m, d, k, i, k₀⟩ := a
  have hCorr := eulerStageCorrelator_eq_zero_of_arity_ge degΓ' ω' degx pos corr φ deg
    t ht_compat ht_zero hωadd n m d k i k₀ hm
  have hins : ∀ D : LaurentPolynomial ℂ ⊗[ℂ] H,
      insertLaurentClass ω' degx pos n k₀ 0 D = 0 := by
    intro D
    induction D using TensorProduct.inductionOn with
    | tmul u h =>
        rw [insertLaurentClass_tmul]
        simp
    | add x y hx hy => rw [map_add, hx, hy, add_zero]
  simp only [eulerJTerm_def]
  rw [hCorr]
  simp only [mul_zero, map_zero]
  exact hins _

end HodgeAtoms.QRR
