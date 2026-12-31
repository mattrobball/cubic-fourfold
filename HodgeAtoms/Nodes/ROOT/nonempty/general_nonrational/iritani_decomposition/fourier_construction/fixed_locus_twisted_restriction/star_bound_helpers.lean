module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.euler_twist
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.euler_twist.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.novikov_completion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.filtration_power
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.big_j_stage_family
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.branch_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.branch_value.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.bigJFixedExpansionStages.stage_zero_api.api
import Mathlib.Algebra.BigOperators.Fin
import TauCeti.LinearAlgebra.TensorProduct.Basis

public noncomputable section

open scoped TensorProduct BigOperators

namespace HodgeAtoms
open QRR

/-- Arity cutoff for the ordered stage correlator with arbitrary slots: if every
slot coordinate has a lift in the stage-zero filtration ideal and there are at
least `2n + 1` slots, the correlator vanishes at stage `n`. The final slot is
arbitrary. -/
theorem starBound_arity_eq_zero {Γ Γ' J : Type} [AddCommMonoid Γ] [AddCommMonoid Γ']
    [LinearOrder J] (degΓ' : Γ' →+ ℤ) (ω' : Γ' → ℝ) (degx : J → ℤ) (pos : J → ℕ)
    {H : Type} [AddCommGroup H] [Module ℂ H] {I : Type} [Fintype I]
    (corr : ∀ m : ℕ, Γ → (Fin m → H) → (Fin m → ℕ) → LaurentPolynomial ℂ)
    (φ : Module.Basis I ℂ H) (deg : I → ℕ)
    (hωadd : ∀ d e : Γ', ω' (d + e) = ω' d + ω' e)
    (n m : ℕ) (d : Γ) (slots : Fin m → EulerStage ω' degx pos n ⊗[ℂ] H)
    (last : EulerStage ω' degx pos n ⊗[ℂ] H) (k : Fin m → ℕ) (k₀ : ℕ)
    (hslots : ∀ (j : Fin m) (idx : I), ∃ x : EulerPoly Γ' degx,
      x ∈ novikovFiltration ω' degx pos 0 ∧
      Ideal.Quotient.mk (novikovFiltration ω' degx pos n) x =
        (φ.baseChange (EulerStage ω' degx pos n)).repr (slots j) idx)
    (hm : 2 * n + 1 ≤ m) :
    eulerStageCorrelator ω' degx pos degΓ' corr φ deg n d
      (Fin.snoc (α := fun _ => EulerStage ω' degx pos n ⊗[ℂ] H) slots last) (Fin.snoc k k₀) = 0 := by
  rw [eulerStageCorrelator_def]
  refine Finset.sum_eq_zero fun idx _ => ?_
  have hfac : ∀ j : Fin m, ∃ x : EulerPoly Γ' degx,
      x ∈ novikovFiltration ω' degx pos 0 ∧
      eulerStageTwist ω' degx pos degΓ'
          (∑ l : Fin (m + 1), if l < Fin.castSucc j then (deg (idx l) : ℤ) else 0) n
          ((φ.baseChange (EulerStage ω' degx pos n)).repr
            ((Fin.snoc (α := fun _ => EulerStage ω' degx pos n ⊗[ℂ] H) slots last) (Fin.castSucc j)) (idx (Fin.castSucc j))) =
        Ideal.Quotient.mk (novikovFiltration ω' degx pos n) x := by
    intro j
    obtain ⟨x, hxF, hx⟩ := hslots j (idx (Fin.castSucc j))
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
          ((Fin.snoc (α := fun _ => EulerStage ω' degx pos n ⊗[ℂ] H) slots last) (Fin.castSucc j)) (idx (Fin.castSucc j))))).prod = 0 := by
    have hfirst : (List.ofFn (fun j : Fin m => eulerStageTwist ω' degx pos degΓ'
          (∑ l : Fin (m + 1), if l < Fin.castSucc j then (deg (idx l) : ℤ) else 0) n
          ((φ.baseChange (EulerStage ω' degx pos n)).repr
            ((Fin.snoc (α := fun _ => EulerStage ω' degx pos n ⊗[ℂ] H) slots last) (Fin.castSucc j)) (idx (Fin.castSucc j))))).prod =
        Ideal.Quotient.mk (novikovFiltration ω' degx pos n)
          ((List.ofFn x).prod) := by
      rw [map_list_prod, List.map_ofFn]
      congr 2
      funext j
      exact hxfac j
    rw [hfirst, Ideal.Quotient.eq_zero_iff_mem.mpr hmem]
  rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, hfirst0]
  simp

/-- Every coefficient of a compatible family of loop inputs vanishing at stage
zero has a lift in the stage-zero filtration ideal, at every stage. -/
theorem starBound_loopCoeff_F0 {Γ J H : Type} [AddCommMonoid Γ] [LinearOrder J]
    [AddCommGroup H] [Module ℂ H] {I : Type} [Fintype I]
    (ω : Γ → ℝ) (degx : J → ℤ) (pos : J → ℕ) (φ : Module.Basis I ℂ H)
    (t : ∀ n, EulerLoopStage ω degx pos H n)
    (ht_compat : ∀ n, eulerLoopTransition ω degx pos H n (t (n + 1)) = t n)
    (ht_zero : t 0 = 0) :
    ∀ (j : ℕ) (c : ℤ) (idx : I), ∃ x : EulerPoly Γ degx,
      x ∈ novikovFiltration ω degx pos 0 ∧
      Ideal.Quotient.mk (novikovFiltration ω degx pos j) x =
        (φ.baseChange (EulerStage ω degx pos j)).repr
          (eulerLoopCoeff ω degx pos H j c (t j)) idx := by
  have hcoeff_trans_gen : ∀ (j : ℕ) (c : ℤ) (x : EulerLoopStage ω degx pos H (j + 1)),
      eulerLoopCoeff ω degx pos H j c (eulerLoopTransition ω degx pos H j x) =
        TensorProduct.map (eulerStageTransition ω degx pos j).toLinearMap LinearMap.id
          (eulerLoopCoeff ω degx pos H (j + 1) c x) := by
    intro j c x
    induction x using TensorProduct.inductionOn with
    | tmul f h =>
        simp only [eulerLoopCoeff_def, eulerLoopTransition_def, eulerLaurentTransition_apply,
          TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.rTensor_tmul,
          HahnSeries.coeff.linearMap_apply, AlgHom.toLinearMap_apply]
        congr 1
    | add x y hx hy => simp only [map_add, hx, hy]
  have hrepr_map : ∀ (j : ℕ) (c : ℤ) (idx : I),
      (eulerStageTransition ω degx pos j).toLinearMap
          ((φ.baseChange (EulerStage ω degx pos (j + 1))).repr
            (eulerLoopCoeff ω degx pos H (j + 1) c (t (j + 1))) idx) =
        (φ.baseChange (EulerStage ω degx pos j)).repr
          (eulerLoopCoeff ω degx pos H j c (t j)) idx := by
    intro j c idx
    rw [← ht_compat j, hcoeff_trans_gen j c (t (j + 1))]
    exact Module.Basis.map_baseChange_repr φ _ _ _
  have hfact : ∀ (j : ℕ) (x : EulerPoly Γ degx),
      eulerStageTransition ω degx pos j
          (Ideal.Quotient.mk (novikovFiltration ω degx pos (j + 1)) x) =
        Ideal.Quotient.mk (novikovFiltration ω degx pos j) x := by
    intro j x
    rw [eulerStageTransition_def]
    exact Ideal.Quotient.factor_mk (novikovFiltration_descending ω degx pos j) x
  intro j
  induction j with
  | zero =>
      intro c idx
      refine ⟨0, Submodule.zero_mem _, ?_⟩
      rw [ht_zero, map_zero (eulerLoopCoeff ω degx pos H 0 c),
        LinearEquiv.map_zero, Finsupp.zero_apply, map_zero]
  | succ j ih =>
      intro c idx
      obtain ⟨x0, hx0F, hx0⟩ := ih c idx
      obtain ⟨x1, hx1⟩ : ∃ x : EulerPoly Γ degx,
          Ideal.Quotient.mk (novikovFiltration ω degx pos (j + 1)) x =
            (φ.baseChange (EulerStage ω degx pos (j + 1))).repr
              (eulerLoopCoeff ω degx pos H (j + 1) c (t (j + 1))) idx :=
        Ideal.Quotient.mk_surjective _
      have h1 : Ideal.Quotient.mk (novikovFiltration ω degx pos j) x1 =
          (φ.baseChange (EulerStage ω degx pos j)).repr
            (eulerLoopCoeff ω degx pos H j c (t j)) idx := by
        rw [← hfact j x1, hx1]
        exact hrepr_map j c idx
      have hdiff : x1 - x0 ∈ novikovFiltration ω degx pos j := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hx0, h1, sub_self]
      have hmem0 : x1 - x0 ∈ novikovFiltration ω degx pos 0 :=
        novikovFiltration_le_stageZero ω degx pos j hdiff
      have hx1F : x1 ∈ novikovFiltration ω degx pos 0 := by
        have heq : x1 = (x1 - x0) + x0 := (sub_add_cancel x1 x0).symm
        rw [heq]
        exact add_mem hmem0 hx0F
      exact ⟨x1, hx1F, hx1⟩

/-- If a stage scalar `s` has a lift in the stage-zero filtration ideal, then
every coordinate of the restriction of its stage basis coordinates does too,
by the given restriction formula. -/
theorem starBound_restrict_SBC_F0 {Γ J ν M H : Type} [AddCommMonoid Γ] [LinearOrder J]
    [Fintype ν] [AddCommGroup M] [Module (Polynomial ℂ) M]
    [Ring H] [Algebra ℂ H] {I : Type} [Fintype I]
    (ω : Γ → ℝ) (degx : J → ℤ) (pos : J → ℕ) (b : Module.Basis ν (Polynomial ℂ) M)
    (n : ℕ) (φ : Module.Basis I ℂ H)
    (restrict : EulerStage ω degx pos n ⊗[ℂ] (ν →₀ ℂ) →ₗ[ℂ] EulerStage ω degx pos n ⊗[ℂ] H)
    (ρ : M → Polynomial H)
    (hr : ∀ s x, restrict (stageBasisCoordinates ω degx pos b n s x) =
      ∑ᶠ l : ℤ, (s * laurentToEulerStage ω degx pos n (LaurentPolynomial.T l)) ⊗ₜ[ℂ]
        (Polynomial.toLaurent (ρ x)).coeff l)
    {s : EulerStage ω degx pos n}
    (hs : ∃ x0 : EulerPoly Γ degx, x0 ∈ novikovFiltration ω degx pos 0 ∧
      Ideal.Quotient.mk (novikovFiltration ω degx pos n) x0 = s) (x : M) :
    ∀ idx, ∃ y : EulerPoly Γ degx, y ∈ novikovFiltration ω degx pos 0 ∧
      Ideal.Quotient.mk (novikovFiltration ω degx pos n) y =
        (φ.baseChange (EulerStage ω degx pos n)).repr
          (restrict (stageBasisCoordinates ω degx pos b n s x)) idx := by
  obtain ⟨x0, hx0F, hx0⟩ := hs
  have hT : ∀ l : ℤ, ∃ y : EulerPoly Γ degx,
      Ideal.Quotient.mk (novikovFiltration ω degx pos n) y =
        laurentToEulerStage ω degx pos n (LaurentPolynomial.T l) := by
    intro l
    refine ⟨laurentToEulerPoly Γ degx (LaurentPolynomial.T l), ?_⟩
    simp [laurentToEulerStage_def]
  intro idx
  have key : ∀ l : ℤ, ∃ y : EulerPoly Γ degx, y ∈ novikovFiltration ω degx pos 0 ∧
      Ideal.Quotient.mk (novikovFiltration ω degx pos n) y =
        (φ.baseChange (EulerStage ω degx pos n)).repr
          ((s * laurentToEulerStage ω degx pos n (LaurentPolynomial.T l)) ⊗ₜ[ℂ]
            (Polynomial.toLaurent (ρ x)).coeff l) idx := by
    intro l
    obtain ⟨yT, hyT⟩ := hT l
    refine ⟨(φ.repr ((Polynomial.toLaurent (ρ x)).coeff l) idx) • (x0 * yT), ?_, ?_⟩
    · rw [Algebra.smul_def]
      exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_right _ _ hx0F)
    · rw [Module.Basis.baseChange_repr_tmul, ← hyT, ← hx0, ← map_mul]
      simp [Algebra.smul_def]
  choose L hLF hL using key
  have hsupp : (Function.support fun l : ℤ =>
      (s * laurentToEulerStage ω degx pos n (LaurentPolynomial.T l)) ⊗ₜ[ℂ]
        (Polynomial.toLaurent (ρ x)).coeff l).Finite := by
    refine (Polynomial.toLaurent (ρ x)).coeff.support.finite_toSet.subset ?_
    intro l hl
    exact Finsupp.mem_support_iff.mpr (fun h => hl (by simp only [h, TensorProduct.tmul_zero]))
  have hsub : Function.support (fun l : ℤ =>
      (s * laurentToEulerStage ω degx pos n (LaurentPolynomial.T l)) ⊗ₜ[ℂ]
        (Polynomial.toLaurent (ρ x)).coeff l) ⊆ ↑hsupp.toFinset := by
    intro l hl
    rw [Set.Finite.coe_toFinset]
    exact hl
  refine ⟨∑ l ∈ hsupp.toFinset, L l, sum_mem fun l _ => hLF l, ?_⟩
  rw [hr s x, finsum_eq_sum_of_support_subset _ hsub]
  simp only [map_sum, Finsupp.finsetSum_apply, hL]

/-- The free input `restrict` of a loop coefficient has stage-zero filtration
lifts in every coordinate: expand the coefficient in stage basis coordinates,
whose scalars have such lifts, and restrict. -/
theorem starBound_free_F0 {Γ J ν M H : Type} [AddCommMonoid Γ] [LinearOrder J]
    [Fintype ν] [AddCommGroup M] [Module (Polynomial ℂ) M]
    [Ring H] [Algebra ℂ H] {I : Type} [Fintype I]
    (ω : Γ → ℝ) (degx : J → ℤ) (pos : J → ℕ) (b : Module.Basis ν (Polynomial ℂ) M)
    (n : ℕ) (φ : Module.Basis I ℂ H)
    (restrict : EulerStage ω degx pos n ⊗[ℂ] (ν →₀ ℂ) →ₗ[ℂ] EulerStage ω degx pos n ⊗[ℂ] H)
    (ρ : M → Polynomial H)
    (hr : ∀ s x, restrict (stageBasisCoordinates ω degx pos b n s x) =
      ∑ᶠ l : ℤ, (s * laurentToEulerStage ω degx pos n (LaurentPolynomial.T l)) ⊗ₜ[ℂ]
        (Polynomial.toLaurent (ρ x)).coeff l)
    (t : ∀ n, EulerLoopStage ω degx pos (ν →₀ ℂ) n)
    (hcoeff : ∀ (c : ℤ) (idx : ν), ∃ x0 : EulerPoly Γ degx,
      x0 ∈ novikovFiltration ω degx pos 0 ∧
      Ideal.Quotient.mk (novikovFiltration ω degx pos n) x0 =
        ((Finsupp.basisSingleOne).baseChange (EulerStage ω degx pos n)).repr
          (eulerLoopCoeff ω degx pos (ν →₀ ℂ) n c (t n)) idx)
    (l : ℤ) :
    ∀ idx, ∃ y : EulerPoly Γ degx, y ∈ novikovFiltration ω degx pos 0 ∧
      Ideal.Quotient.mk (novikovFiltration ω degx pos n) y =
        (φ.baseChange (EulerStage ω degx pos n)).repr
          (restrict (eulerLoopCoeff ω degx pos (ν →₀ ℂ) n l (t n))) idx := by
  have hexp : ∀ i : ν, stageBasisCoordinates ω degx pos b n
        (((Finsupp.basisSingleOne).baseChange (EulerStage ω degx pos n)).repr
          (eulerLoopCoeff ω degx pos (ν →₀ ℂ) n l (t n)) i) (b i) =
      (((Finsupp.basisSingleOne).baseChange (EulerStage ω degx pos n)).repr
          (eulerLoopCoeff ω degx pos (ν →₀ ℂ) n l (t n)) i) ⊗ₜ[ℂ]
        Finsupp.single i 1 := by
    intro i
    rw [bigJFixed_stageBasisCoordinates_eq]
    refine (Finset.sum_eq_single i ?_ ?_).trans ?_
    · intro j _ hji
      have hrepr : b.repr (b i) j = 0 := by
        rw [Module.Basis.repr_self]
        exact Finsupp.single_eq_of_ne hji
      rw [hrepr]
      simp
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
    · have hrepr : b.repr (b i) i = 1 := by simp
      rw [hrepr]
      simp
  have hsum : (∑ i, stageBasisCoordinates ω degx pos b n
        (((Finsupp.basisSingleOne).baseChange (EulerStage ω degx pos n)).repr
          (eulerLoopCoeff ω degx pos (ν →₀ ℂ) n l (t n)) i) (b i)) =
      eulerLoopCoeff ω degx pos (ν →₀ ℂ) n l (t n) := by
    calc (∑ i, stageBasisCoordinates ω degx pos b n
          (((Finsupp.basisSingleOne).baseChange (EulerStage ω degx pos n)).repr
            (eulerLoopCoeff ω degx pos (ν →₀ ℂ) n l (t n)) i) (b i))
        = ∑ i, (((Finsupp.basisSingleOne).baseChange (EulerStage ω degx pos n)).repr
            (eulerLoopCoeff ω degx pos (ν →₀ ℂ) n l (t n)) i) ⊗ₜ[ℂ]
            Finsupp.single i 1 :=
        Finset.sum_congr rfl fun i _ => hexp i
      _ = ∑ i, (((Finsupp.basisSingleOne).baseChange (EulerStage ω degx pos n)).repr
            (eulerLoopCoeff ω degx pos (ν →₀ ℂ) n l (t n)) i) •
            ((Finsupp.basisSingleOne).baseChange (EulerStage ω degx pos n)) i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Module.Basis.baseChange_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one, Finsupp.coe_basisSingleOne]
      _ = eulerLoopCoeff ω degx pos (ν →₀ ℂ) n l (t n) :=
        (Finsupp.basisSingleOne.baseChange (EulerStage ω degx pos n)).sum_repr _
  intro idx
  have key : ∀ i : ν, ∃ y : EulerPoly Γ degx, y ∈ novikovFiltration ω degx pos 0 ∧
      Ideal.Quotient.mk (novikovFiltration ω degx pos n) y =
        (φ.baseChange (EulerStage ω degx pos n)).repr
          (restrict (stageBasisCoordinates ω degx pos b n
            (((Finsupp.basisSingleOne).baseChange (EulerStage ω degx pos n)).repr
              (eulerLoopCoeff ω degx pos (ν →₀ ℂ) n l (t n)) i) (b i))) idx :=
    fun i => starBound_restrict_SBC_F0 ω degx pos b n φ restrict ρ hr (hcoeff l i) (b i) idx
  choose L hLF hL using key
  refine ⟨∑ i, L i, sum_mem fun i _ => hLF i, ?_⟩
  rw [← hsum]
  simp only [map_sum, Finsupp.finsetSum_apply, hL]

/-- A moving branch value has stage-zero filtration lifts in every coordinate:
its stage scalar is a product whose first input coefficient (positive arity)
or whose Novikov monomial (zero arity, nonzero class) lies in the stage-zero
filtration ideal, and the restriction formula preserves this. -/
theorem starBound_branch_F0 {Γ J ν M H : Type} [AddCommMonoid Γ] [LinearOrder J]
    [Fintype ν] [AddCommGroup M] [Module (Polynomial ℂ) M]
    [Ring H] [Algebra ℂ H] {I : Type} [Fintype I]
    (degΓ : Γ →+ ℤ) (ω : Γ → ℝ) (degx : J → ℤ) (pos : J → ℕ)
    (b : Module.Basis ν (Polynomial ℂ) M) (δ : ν → ℕ) (bd : ν → M)
    (n : ℕ) (t : ∀ n, EulerLoopStage ω degx pos (ν →₀ ℂ) n)
    (restrict : EulerStage ω degx pos n ⊗[ℂ] (ν →₀ ℂ) →ₗ[ℂ] EulerStage ω degx pos n ⊗[ℂ] H)
    (D : ∀ m : ℕ, Γ → (Fin (m + 1) → ν) → (Fin m → ℕ) → ℤ → LaurentPolynomial ℂ)
    (ρ : M → Polynomial H)
    (hr : ∀ s x, restrict (stageBasisCoordinates ω degx pos b n s x) =
      ∑ᶠ l : ℤ, (s * laurentToEulerStage ω degx pos n (LaurentPolynomial.T l)) ⊗ₜ[ℂ]
        (Polynomial.toLaurent (ρ x)).coeff l)
    (φ : Module.Basis I ℂ H)
    (hcoeff : ∀ (c : ℤ) (idx : ν), ∃ x0 : EulerPoly Γ degx,
      x0 ∈ novikovFiltration ω degx pos 0 ∧
      Ideal.Quotient.mk (novikovFiltration ω degx pos n) x0 =
        ((Finsupp.basisSingleOne).baseChange (EulerStage ω degx pos n)).repr
          (eulerLoopCoeff ω degx pos (ν →₀ ℂ) n c (t n)) idx)
    (x : Σ m : ℕ, Γ × (Fin m → ℕ))
    (hxmono : x.1 = 0 → eulerPolyMonomial Γ degx 0 x.2.1 ∈
      novikovFiltration ω degx pos 0)
    (l : ℤ) :
    ∀ idx, ∃ y : EulerPoly Γ degx, y ∈ novikovFiltration ω degx pos 0 ∧
      Ideal.Quotient.mk (novikovFiltration ω degx pos n) y =
        (φ.baseChange (EulerStage ω degx pos n)).repr
          (bigJFixed_branchValue degΓ ω degx pos b δ bd n (t n) restrict D x l) idx := by
  rw [bigJFixed_branchValue_def]
  intro idx
  have hS : ∀ i : ν, ∃ X : EulerPoly Γ degx, X ∈ novikovFiltration ω degx pos 0 ∧
      Ideal.Quotient.mk (novikovFiltration ω degx pos n) X =
        eulerStageTwist ω degx pos degΓ (δ i) n
          ((((-1 : ℂ) ^ (∑ j, x.2.2 j)) •
              Ideal.Quotient.mk (novikovFiltration ω degx pos n)
                (eulerPolyMonomial Γ degx 0 x.2.1)) *
            ∑ w : Fin x.1 → ν,
              (List.ofFn fun j : Fin x.1 =>
                eulerStageTwist ω degx pos degΓ
                  (∑ r : Fin x.1, if r < j then (δ (w r) : ℤ) else 0) n
                  (((Finsupp.basisSingleOne).baseChange (EulerStage ω degx pos n)).repr
                    (eulerLoopCoeff ω degx pos (ν →₀ ℂ) n (x.2.2 j : ℤ) (t n)) (w j))).prod *
              laurentToEulerStage ω degx pos n
                (D x.1 x.2.1 (Fin.snoc (α := fun _ => ν) w i) x.2.2 l)) := by
    intro i
    have hinner : ∃ X : EulerPoly Γ degx, X ∈ novikovFiltration ω degx pos 0 ∧
        Ideal.Quotient.mk (novikovFiltration ω degx pos n) X =
          (((-1 : ℂ) ^ (∑ j, x.2.2 j)) •
              Ideal.Quotient.mk (novikovFiltration ω degx pos n)
                (eulerPolyMonomial Γ degx 0 x.2.1)) *
            ∑ w : Fin x.1 → ν,
              (List.ofFn fun j : Fin x.1 =>
                eulerStageTwist ω degx pos degΓ
                  (∑ r : Fin x.1, if r < j then (δ (w r) : ℤ) else 0) n
                  (((Finsupp.basisSingleOne).baseChange (EulerStage ω degx pos n)).repr
                    (eulerLoopCoeff ω degx pos (ν →₀ ℂ) n (x.2.2 j : ℤ) (t n)) (w j))).prod *
              laurentToEulerStage ω degx pos n
                (D x.1 x.2.1 (Fin.snoc (α := fun _ => ν) w i) x.2.2 l) := by
      obtain ⟨mu, du, ku⟩ := x
      cases mu with
      | zero =>
          have hsum1 : (∑ w : Fin 0 → ν,
              (List.ofFn fun j : Fin 0 =>
                eulerStageTwist ω degx pos degΓ
                  (∑ r : Fin 0, if r < j then (δ (w r) : ℤ) else 0) n
                  (((Finsupp.basisSingleOne).baseChange (EulerStage ω degx pos n)).repr
                    (eulerLoopCoeff ω degx pos (ν →₀ ℂ) n (ku j : ℤ) (t n)) (w j))).prod *
              laurentToEulerStage ω degx pos n
                (D 0 du (Fin.snoc (α := fun _ => ν) w i) ku l)) =
              laurentToEulerStage ω degx pos n
                (D 0 du (Fin.snoc (α := fun _ => ν) (default : Fin 0 → ν) i) ku l) := by
            rw [Fintype.sum_unique]
            simp
          obtain ⟨yC, hyC⟩ := Ideal.Quotient.mk_surjective
            (laurentToEulerStage ω degx pos n
              (D 0 du (Fin.snoc (α := fun _ => ν) (default : Fin 0 → ν) i) ku l))
          refine ⟨(((-1 : ℂ) ^ (∑ j, ku j)) • eulerPolyMonomial Γ degx 0 du) * yC, ?_, ?_⟩
          · rw [Algebra.smul_def]
            exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ (hxmono rfl))
          · rw [hsum1, map_mul, hyC]
            simp [Algebra.smul_def]
      | succ m' =>
          have hterm : ∀ w : Fin (m' + 1) → ν, ∃ X : EulerPoly Γ degx,
              X ∈ novikovFiltration ω degx pos 0 ∧
              Ideal.Quotient.mk (novikovFiltration ω degx pos n) X =
                (List.ofFn fun j : Fin (m' + 1) =>
                  eulerStageTwist ω degx pos degΓ
                    (∑ r : Fin (m' + 1), if r < j then (δ (w r) : ℤ) else 0) n
                    (((Finsupp.basisSingleOne).baseChange (EulerStage ω degx pos n)).repr
                      (eulerLoopCoeff ω degx pos (ν →₀ ℂ) n (ku j : ℤ) (t n)) (w j))).prod *
                laurentToEulerStage ω degx pos n
                  (D (m' + 1) du (Fin.snoc (α := fun _ => ν) w i) ku l) := by
            intro w
            obtain ⟨y0, hy0F, hy0⟩ := hcoeff (((ku 0 : ℕ)) : ℤ) (w 0)
            have hfac0 : ∃ X : EulerPoly Γ degx, X ∈ novikovFiltration ω degx pos 0 ∧
                Ideal.Quotient.mk (novikovFiltration ω degx pos n) X =
                  eulerStageTwist ω degx pos degΓ
                    (∑ r : Fin (m' + 1), if r < (0 : Fin (m' + 1)) then (δ (w r) : ℤ) else 0) n
                    (((Finsupp.basisSingleOne).baseChange (EulerStage ω degx pos n)).repr
                      (eulerLoopCoeff ω degx pos (ν →₀ ℂ) n (((ku 0 : ℕ)) : ℤ) (t n)) (w 0)) := by
              refine ⟨eulerKoszulTwist degx degΓ (∑ r : Fin (m' + 1), if r < (0 : Fin (m' + 1)) then (δ (w r) : ℤ) else 0) y0,
                eulerKoszulTwist_mem_novikovFiltration ω degx pos degΓ (∑ r : Fin (m' + 1), if r < (0 : Fin (m' + 1)) then (δ (w r) : ℤ) else 0) 0 y0 hy0F, ?_⟩
              rw [← hy0, eulerStageTwist_mk]
            obtain ⟨X0, hX0F, hX0⟩ := hfac0
            have hrest : ∀ j : Fin m', ∃ y : EulerPoly Γ degx,
                Ideal.Quotient.mk (novikovFiltration ω degx pos n) y =
                  eulerStageTwist ω degx pos degΓ
                    (∑ r : Fin (m' + 1), if r < j.succ then (δ (w r) : ℤ) else 0) n
                    (((Finsupp.basisSingleOne).baseChange (EulerStage ω degx pos n)).repr
                      (eulerLoopCoeff ω degx pos (ν →₀ ℂ) n ((ku j.succ : ℕ) : ℤ) (t n))
                      (w j.succ)) :=
              fun j => Ideal.Quotient.mk_surjective _
            choose Y hY using hrest
            obtain ⟨yC, hyC⟩ := Ideal.Quotient.mk_surjective
              (laurentToEulerStage ω degx pos n
                (D (m' + 1) du (Fin.snoc (α := fun _ => ν) w i) ku l))
            refine ⟨(X0 * (List.ofFn Y).prod) * yC,
              Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ hX0F), ?_⟩
            simp only [map_mul, map_list_prod, List.map_ofFn, Function.comp_def, hX0, hY, hyC,
              List.ofFn_succ, List.prod_cons]
          choose Xw hXwF hXw using hterm
          obtain ⟨yA, hyA⟩ := Ideal.Quotient.mk_surjective
            (((-1 : ℂ) ^ (∑ j, ku j)) •
              Ideal.Quotient.mk (novikovFiltration ω degx pos n)
                (eulerPolyMonomial Γ degx 0 du))
          refine ⟨yA * (∑ w, Xw w), Ideal.mul_mem_left _ _ (sum_mem fun w _ => hXwF w), ?_⟩
          simp only [map_mul, hyA, map_sum, hXw]
    obtain ⟨X, hXF, hX⟩ := hinner
    refine ⟨eulerKoszulTwist degx degΓ (δ i) X,
      eulerKoszulTwist_mem_novikovFiltration ω degx pos degΓ (δ i) 0 X hXF, ?_⟩
    rw [← hX, eulerStageTwist_mk]
  have key : ∀ i : ν, ∃ y : EulerPoly Γ degx, y ∈ novikovFiltration ω degx pos 0 ∧
      Ideal.Quotient.mk (novikovFiltration ω degx pos n) y =
        (φ.baseChange (EulerStage ω degx pos n)).repr
          (restrict (stageBasisCoordinates ω degx pos b n
            (eulerStageTwist ω degx pos degΓ (δ i) n
              ((((-1 : ℂ) ^ (∑ j, x.2.2 j)) •
                  Ideal.Quotient.mk (novikovFiltration ω degx pos n)
                    (eulerPolyMonomial Γ degx 0 x.2.1)) *
                ∑ w : Fin x.1 → ν,
                  (List.ofFn fun j : Fin x.1 =>
                    eulerStageTwist ω degx pos degΓ
                      (∑ r : Fin x.1, if r < j then (δ (w r) : ℤ) else 0) n
                      (((Finsupp.basisSingleOne).baseChange (EulerStage ω degx pos n)).repr
                        (eulerLoopCoeff ω degx pos (ν →₀ ℂ) n (x.2.2 j : ℤ) (t n)) (w j))).prod *
                  laurentToEulerStage ω degx pos n
                    (D x.1 x.2.1 (Fin.snoc (α := fun _ => ν) w i) x.2.2 l))) (bd i))) idx :=
    fun i => starBound_restrict_SBC_F0 ω degx pos b n φ restrict ρ hr (hS i) (bd i) idx
  choose L hLF hL using key
  refine ⟨∑ i, L i, sum_mem fun i _ => hLF i, ?_⟩
  simp only [map_sum, Finsupp.finsetSum_apply, hL]

end HodgeAtoms
