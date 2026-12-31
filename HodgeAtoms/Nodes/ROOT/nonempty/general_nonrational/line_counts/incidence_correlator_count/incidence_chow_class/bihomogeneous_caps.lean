module

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.cubic_pointed_line_binary_restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.sheaf_unit_section_public.unitToMod
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.AffineScheme
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.Algebra.MvPolynomial.Nilpotent
public import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.CategoryTheory.Countable
public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import Mathlib.Order.SuccPred.Fin
public import Mathlib.RingTheory.Coalgebra.Basic
import Mathlib.RingTheory.Coalgebra.Hom
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
public import Mathlib.RingTheory.MvPolynomial
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.RegularLocalRing.Polynomial
public import Mathlib.RingTheory.Smooth.StandardSmooth
import TauCeti.AlgebraicGeometry.Chow.Basic

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace MonoidalCategory Order
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow
open scoped TensorProduct Classical AlgebraicGeometry.Scheme.Modules

namespace HodgeAtoms.IncidenceChowClass

open HodgeAtoms.LineIncidence

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Explicit formulas and bihomogeneity for the 4 binary restriction coefficients of a homogeneous
cubic `F ∈ ℂ[x₀, …, x₅]`. -/
lemma coeff_formulas (F : MvPolynomial (Fin 6) ℂ)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3) :
    let coeff : Fin 4 → MvPolynomial (Fin 6 ⊕ Fin 6) ℂ := fun k =>
      (MvPolynomial.eval₂ (Polynomial.C.comp MvPolynomial.C)
        (fun r => Polynomial.C (MvPolynomial.X (Sum.inl r)) +
          Polynomial.C (MvPolynomial.X (Sum.inr r)) * Polynomial.X)
        F).coeff k
    (∀ (k : Fin 4) (A : Type) [CommRing A] [Algebra ℂ A] (u v : Fin 6 → A) (α β : A),
      MvPolynomial.aeval (Sum.elim (fun i => α * u i) (fun j => β * v j)) (coeff k) =
        α ^ (3 - (k : ℕ)) * β ^ (k : ℕ) * MvPolynomial.aeval (Sum.elim u v) (coeff k)) ∧
    coeff 0 = MvPolynomial.rename Sum.inl F ∧
    coeff 3 = MvPolynomial.rename Sum.inr F ∧
    coeff 2 = ∑ r : Fin 6, MvPolynomial.X (Sum.inl r) *
      MvPolynomial.rename Sum.inr (MvPolynomial.pderiv r F) := by
  intro coeff
  have hhomF : F.IsHomogeneous 3 := (MvPolynomial.mem_homogeneousSubmodule _ _).mp hhom
  -- Part 1: bihomogeneity from `cubicPointedLineBinaryRestriction`.
  have hBihom : ∀ (k : Fin 4) (A : Type) [CommRing A] [Algebra ℂ A] (u v : Fin 6 → A) (α β : A),
      MvPolynomial.aeval (Sum.elim (fun i => α * u i) (fun j => β * v j)) (coeff k) =
        α ^ (3 - (k : ℕ)) * β ^ (k : ℕ) * MvPolynomial.aeval (Sum.elim u v) (coeff k) := by
    intro k A _ _ u v α β
    let F_A : MvPolynomial (Fin 6) A := MvPolynomial.map (algebraMap ℂ A) F
    have hFA_hom : F_A.IsHomogeneous 3 := hhomF.map (algebraMap ℂ A)
    have hEval : ∀ (x y : Fin 6 → A),
        MvPolynomial.aeval (Sum.elim x y) (coeff k) =
          (MvPolynomial.eval₂ Polynomial.C
            (fun i => Polynomial.C (x i) + Polynomial.C (y i) * Polynomial.X) F_A).coeff k := by
      intro x y
      let φ : MvPolynomial (Fin 6 ⊕ Fin 6) ℂ →+* A := (MvPolynomial.aeval (Sum.elim x y)).toRingHom
      have hmap : (Polynomial.map φ
          (MvPolynomial.eval₂ (Polynomial.C.comp MvPolynomial.C)
            (fun r => Polynomial.C (MvPolynomial.X (Sum.inl r)) +
              Polynomial.C (MvPolynomial.X (Sum.inr r)) * Polynomial.X) F)).coeff k =
          φ (coeff k) := by
        rw [Polynomial.coeff_map]
      change φ (coeff k) = _
      rw [← hmap]
      apply congrArg (fun p : Polynomial A => p.coeff k.1)
      rw [← Polynomial.coe_mapRingHom φ, MvPolynomial.hom_eval₂]
      simp only [F_A, MvPolynomial.eval₂_map]
      have hf : (Polynomial.mapRingHom φ).comp (Polynomial.C.comp MvPolynomial.C) =
          Polynomial.C.comp (algebraMap ℂ A) := by ext c; simp [φ]
      have hg : (fun r => (Polynomial.mapRingHom φ)
          (Polynomial.C (MvPolynomial.X (Sum.inl r)) + Polynomial.C (MvPolynomial.X (Sum.inr r)) * Polynomial.X)) =
          (fun r => Polynomial.C (x r) + Polynomial.C (y r) * Polynomial.X) := by
        funext r; simp [φ]
      rw [hf, hg]
    rw [hEval, hEval]
    exact (cubicPointedLineBinaryRestriction F_A hFA_hom).2 u v α β k (Nat.lt_succ_iff.mp k.2)
  -- Helper: expand `eval₂ (C ∘ C) (fun r => C (X (inl r)) + C (X (inr r)) * X)` on a polynomial `p`.
  let E : MvPolynomial (Fin 6) ℂ →+* Polynomial (MvPolynomial (Fin 6 ⊕ Fin 6) ℂ) :=
    MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C)
      (fun r => Polynomial.C (MvPolynomial.X (Sum.inl r)) +
        Polynomial.C (MvPolynomial.X (Sum.inr r)) * Polynomial.X)
  -- Part 2: `coeff 0 = rename inl F` (evaluating `X = 0` in `Polynomial`).
  have h0 : coeff 0 = MvPolynomial.rename Sum.inl F := by
    have hEval0 : Polynomial.eval 0 (E F) = coeff 0 := (Polynomial.coeff_zero_eq_eval_zero (E F)).symm
    rw [← hEval0]
    have hcomp : (Polynomial.evalRingHom (0 : MvPolynomial (Fin 6 ⊕ Fin 6) ℂ)).comp E =
        (MvPolynomial.rename Sum.inl).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro c; simp [E]
      · intro r; simp [E]
    exact RingHom.congr_fun hcomp F
  -- Part 3 & 4: prove for every `d`-homogeneous `p` that `(E p).coeff d = rename inr p` and
  -- `(E p).coeff (d - 1) = ∑ r, X (inl r) * rename inr (pderiv r p)` (when `d ≥ 1`) by induction on `monomial`!
  have hMono : ∀ (m : Fin 6 →₀ ℕ) (c : ℂ),
      let d := m.sum fun _ k => k
      (E (MvPolynomial.monomial m c)).natDegree ≤ d ∧
      (E (MvPolynomial.monomial m c)).coeff d = MvPolynomial.rename Sum.inr (MvPolynomial.monomial m c) ∧
      (1 ≤ d → (E (MvPolynomial.monomial m c)).coeff (d - 1) =
        ∑ r : Fin 6, MvPolynomial.X (Sum.inl r) *
          MvPolynomial.rename Sum.inr (MvPolynomial.pderiv r (MvPolynomial.monomial m c))) := by
    intro m c
    induction m using Finsupp.induction with
    | zero =>
      refine ⟨by simp [E, MvPolynomial.monomial_zero'], ?_, fun h => by simp at h⟩
      simp [E, MvPolynomial.monomial_zero']
    | single_add i k m hi hk ih =>
      -- Factor `monomial (single i k + m) c = monomial m c * X i ^ k` and prove by induction on `k`!
      have hsplit : MvPolynomial.monomial (Finsupp.single i k + m) c =
          MvPolynomial.monomial m c * (MvPolynomial.X i) ^ k := by
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, mul_one, add_comm]
      have hdeg : (Finsupp.single i k + m).sum (fun _ j => j) = k + m.sum (fun _ j => j) := by
        rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
      rw [hsplit, hdeg]
      clear hsplit hdeg hi hk
      induction k with
      | zero => simpa using ih
      | succ k ihk =>
        rcases ihk with ⟨hnat, htop, hsub⟩
        have hstep : MvPolynomial.monomial m c * MvPolynomial.X i ^ (k + 1) =
            (MvPolynomial.monomial m c * MvPolynomial.X i ^ k) * MvPolynomial.X i := by ring
        rw [hstep, map_mul]
        set Q := E (MvPolynomial.monomial m c * MvPolynomial.X i ^ k)
        set d0 := k + m.sum (fun _ j => j)
        have hEXi : E (MvPolynomial.X i) =
            Polynomial.C (MvPolynomial.X (Sum.inl i)) +
              Polynomial.C (MvPolynomial.X (Sum.inr i)) * Polynomial.X := by
          simp [E]
        rw [hEXi]
        have hcoeff_mul : ∀ n : ℕ,
            (Q * (Polynomial.C (MvPolynomial.X (Sum.inl i)) +
              Polynomial.C (MvPolynomial.X (Sum.inr i)) * Polynomial.X)).coeff n =
              Q.coeff n * MvPolynomial.X (Sum.inl i) +
                (if n = 0 then 0 else Q.coeff (n - 1) * MvPolynomial.X (Sum.inr i)) := by
          intro n
          rw [mul_add, Polynomial.coeff_add, Polynomial.coeff_mul_C]
          congr 1
          rw [← mul_assoc]
          cases n with
          | zero => simp [Polynomial.coeff_mul_X_zero]
          | succ n => simp [Polynomial.coeff_mul_X, Polynomial.coeff_mul_C]
        refine ⟨?_, ?_, ?_⟩
        · refine (Polynomial.natDegree_mul_le).trans ?_
          have h1 : (Polynomial.C (MvPolynomial.X (R := ℂ) (Sum.inl i)) +
              Polynomial.C (MvPolynomial.X (R := ℂ) (Sum.inr i)) * Polynomial.X).natDegree ≤ 1 :=
            (Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
              (Polynomial.natDegree_mul_le.trans (by simp [Polynomial.natDegree_X_le])))
          omega
        · rw [show k + 1 + m.sum (fun _ j => j) = d0 + 1 by omega, hcoeff_mul (d0 + 1)]
          have hQ0 : Q.coeff (d0 + 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hQ0, zero_mul, zero_add,
            htop, map_mul, MvPolynomial.rename_X]
        · intro _
          rw [show k + 1 + m.sum (fun _ j => j) - 1 = d0 by omega, hcoeff_mul d0]
          have hPD : ∀ r : Fin 6, MvPolynomial.pderiv r ((MvPolynomial.monomial m c * MvPolynomial.X i ^ k) * MvPolynomial.X i) =
              MvPolynomial.pderiv r (MvPolynomial.monomial m c * MvPolynomial.X i ^ k) * MvPolynomial.X i +
                (MvPolynomial.monomial m c * MvPolynomial.X i ^ k) * MvPolynomial.pderiv r (MvPolynomial.X i) :=
            fun r => MvPolynomial.pderiv_mul
          simp_rw [hPD, MvPolynomial.pderiv_X, Pi.single_apply, map_add, map_mul, mul_add, Finset.sum_add_distrib]
          have hSum1 : (∑ r : Fin 6, MvPolynomial.X (Sum.inl r) *
              (MvPolynomial.rename Sum.inr (MvPolynomial.pderiv r (MvPolynomial.monomial m c * MvPolynomial.X i ^ k)) *
                MvPolynomial.rename Sum.inr (MvPolynomial.X i))) =
              (∑ r : Fin 6, MvPolynomial.X (Sum.inl r) *
                MvPolynomial.rename Sum.inr (MvPolynomial.pderiv r (MvPolynomial.monomial m c * MvPolynomial.X i ^ k))) *
                MvPolynomial.X (Sum.inr i) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun r _ => ?_
            simp [MvPolynomial.rename_X]; ring
          have hSum2 : (∑ r : Fin 6, MvPolynomial.X (Sum.inl r) *
              (MvPolynomial.rename Sum.inr (MvPolynomial.monomial m c) *
                MvPolynomial.rename Sum.inr (MvPolynomial.X i ^ k) *
                MvPolynomial.rename Sum.inr (if i = r then 1 else 0))) =
              MvPolynomial.rename Sum.inr (MvPolynomial.monomial m c * MvPolynomial.X i ^ k) *
                MvPolynomial.X (Sum.inl i) := by
            rw [Finset.sum_eq_single i]
            · simp [map_mul, mul_comm]
            · intro r _ hri; simp [hri.symm]
            · intro hi'; exact absurd (Finset.mem_univ i) hi'
          rw [hSum1, hSum2, add_comm (a := (∑ r : Fin 6, _) * _), htop]
          congr 1
          by_cases hd0 : d0 = 0
          · rw [if_pos hd0]
            have hk0 : k = 0 := by omega
            have hm0 : m = 0 := by
              ext j; by_contra hne
              have : 0 < m.sum (fun _ l => l) :=
                Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨j, Finsupp.mem_support_iff.mpr hne, Nat.pos_of_ne_zero hne⟩
              omega
            subst hk0; subst hm0
            simp [MvPolynomial.monomial_zero', MvPolynomial.pderiv_C]
          · rw [if_neg hd0, hsub (Nat.pos_of_ne_zero hd0)]
  have h3 : coeff 3 = MvPolynomial.rename Sum.inr F := by
    change (Polynomial.lcoeff _ 3) (E F) = _
    conv_lhs => rw [F.as_sum, map_sum, map_sum]
    conv_rhs => rw [F.as_sum, map_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hdeg : m.sum (fun _ k => k) = 3 := (hhomF.degree_eq_sum_deg_support hm).symm
    simpa [hdeg] using (hMono m (F.coeff m)).2.1
  have h2 : coeff 2 = ∑ r : Fin 6, MvPolynomial.X (Sum.inl r) *
      MvPolynomial.rename Sum.inr (MvPolynomial.pderiv r F) := by
    change (Polynomial.lcoeff _ 2) (E F) = _
    conv_lhs => rw [F.as_sum, map_sum, map_sum]
    conv_rhs =>
      rw [F.as_sum]
      simp only [map_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hdeg : m.sum (fun _ k => k) = 3 := (hhomF.degree_eq_sum_deg_support hm).symm
    simpa [hdeg] using (hMono m (F.coeff m)).2.2 (by omega)
  exact ⟨hBihom, h0, h3, h2⟩

end HodgeAtoms.IncidenceChowClass

end
