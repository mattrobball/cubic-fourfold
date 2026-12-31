module

public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_inputs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Algebra.BigOperators.Fin
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.descendant_recurrence

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped BigOperators MonObj

namespace HodgeAtoms

/-- Over an algebraically closed field, any monic-leading homogeneous polynomial of degree `D`
factors into `D` linear factors `Z - w_t * X` in `(K[X])[Z]`. -/
theorem exists_linearFactorProduct_of_homogeneous {K : Type*} [Field K] [IsAlgClosed K]
    (D : ℕ) (c : ℕ → K) (hcD : c D ≠ 0) :
    ∃ w : Fin D → K,
      let P : Polynomial (Polynomial K) :=
        ∏ t : Fin D, (Polynomial.X - Polynomial.C (Polynomial.C (w t) * Polynomial.X))
      ∀ j : ℕ, P.coeff j =
        if j ≤ D then Polynomial.C ((c D)⁻¹ * c j) * Polynomial.X ^ (D - j) else 0 := by
  classical
  let p : Polynomial K :=
    ∑ j ∈ Finset.range (D + 1), Polynomial.monomial j ((c D)⁻¹ * c j)
  have hp_coeff (j : ℕ) : p.coeff j = if j ≤ D then (c D)⁻¹ * c j else 0 := by
    simp only [p, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finsupp.single_apply,
      Finset.sum_ite_eq', Finset.mem_range, Nat.lt_succ_iff]
  have hp_natDegree : p.natDegree = D := by
    apply le_antisymm
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro m hm
      rw [hp_coeff, ite_eq_right (by omega)]
    · apply Polynomial.le_natDegree_of_ne_zero
      rw [hp_coeff, ite_eq_left le_rfl, inv_mul_cancel₀ hcD]
      exact one_ne_zero
  have hp_monic : p.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hp_natDegree, hp_coeff, ite_eq_left le_rfl,
      inv_mul_cancel₀ hcD]
  have hcard : p.roots.card = D :=
    (IsAlgClosed.card_roots_eq_natDegree (p := p)).trans hp_natDegree
  have hsplit : p = (p.roots.map (fun a => Polynomial.X - Polynomial.C a)).prod :=
    (IsAlgClosed.splits p).eq_prod_roots_of_monic hp_monic
  let L : List K := p.roots.toList
  have hL : L.length = D := by
    rw [Multiset.length_toList, hcard]
  let w : Fin D → K := fun t => L.get (Fin.cast hL.symm t)
  have hprod_eq : (∏ t : Fin D, (Polynomial.X - Polynomial.C (w t))) = p := by
    rw [← List.prod_ofFn, hsplit]
    have hcoe : (L : Multiset K) = p.roots := Multiset.coe_toList p.roots
    rw [← hcoe, Multiset.map_coe, Multiset.prod_coe]
    congr 1
    refine List.ext_getElem (by simp [hL]) ?_
    intro i hi1 hi2
    simp [w]
  have hdeg_prod : ∀ (l : ℕ) (u : Fin l → K),
      (∏ t : Fin l, (Polynomial.X - Polynomial.C (u t))).natDegree ≤ l := by
    intro l u
    calc (∏ t : Fin l, (Polynomial.X - Polynomial.C (u t))).natDegree
        ≤ ∑ t : Fin l, (Polynomial.X - Polynomial.C (u t)).natDegree :=
          Polynomial.natDegree_prod_le _ _
      _ = ∑ _t : Fin l, 1 := Finset.sum_congr rfl fun t _ => Polynomial.natDegree_X_sub_C (u t)
      _ = l := by simp
  have hhom : ∀ (l : ℕ) (u : Fin l → K) (j : ℕ),
      (∏ t : Fin l, (Polynomial.X - Polynomial.C (Polynomial.C (u t) * Polynomial.X))).coeff j =
        if j ≤ l then
          Polynomial.C ((∏ t : Fin l, (Polynomial.X - Polynomial.C (u t))).coeff j) *
            Polynomial.X ^ (l - j)
        else 0 := by
    intro l
    induction l with
    | zero =>
      intro u j
      simp only [Finset.univ_eq_empty, Finset.prod_empty, Nat.le_zero, Polynomial.coeff_one]
      split_ifs with hj <;> simp [hj]
    | succ l ih =>
      intro u j
      rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
      set Q : Polynomial (Polynomial K) :=
        ∏ i : Fin l, (Polynomial.X - Polynomial.C (Polynomial.C (u i.castSucc) * Polynomial.X))
      set q : Polynomial K := ∏ i : Fin l, (Polynomial.X - Polynomial.C (u i.castSucc))
      set a : K := u (Fin.last l)
      have hQ : ∀ m, Q.coeff m =
          if m ≤ l then Polynomial.C (q.coeff m) * Polynomial.X ^ (l - m) else 0 :=
        ih (fun i => u i.castSucc)
      cases j with
      | zero =>
        rw [mul_sub, Polynomial.coeff_sub, Polynomial.coeff_mul_X_zero, Polynomial.coeff_mul_C,
          hQ 0, ite_eq_left (Nat.zero_le l), ite_eq_left (Nat.zero_le (l + 1)),
          mul_sub, Polynomial.coeff_sub, Polynomial.coeff_mul_X_zero, Polynomial.coeff_mul_C]
        simp only [zero_sub, Nat.sub_zero, map_neg, map_mul, pow_succ]
        ring
      | succ j =>
        rw [mul_sub, Polynomial.coeff_sub, Polynomial.coeff_mul_X, Polynomial.coeff_mul_C,
          hQ j, hQ (j + 1)]
        by_cases hjl : j + 1 ≤ l
        · have hj1 : j ≤ l := by omega
          have hj2 : j + 1 ≤ l + 1 := by omega
          rw [ite_eq_left hj1, ite_eq_left hjl, ite_eq_left hj2,
            mul_sub, Polynomial.coeff_sub, Polynomial.coeff_mul_X, Polynomial.coeff_mul_C]
          have hpow : (Polynomial.X : Polynomial K) ^ (l - (j + 1)) * Polynomial.X =
              Polynomial.X ^ (l + 1 - (j + 1)) := by
            rw [← pow_succ]
            congr 1
            omega
          have hsub : l - j = l + 1 - (j + 1) := by omega
          rw [hsub, map_sub, map_mul]
          calc Polynomial.C (q.coeff j) * Polynomial.X ^ (l + 1 - (j + 1)) -
                Polynomial.C (q.coeff (j + 1)) * Polynomial.X ^ (l - (j + 1)) *
                  (Polynomial.C a * Polynomial.X)
              = Polynomial.C (q.coeff j) * Polynomial.X ^ (l + 1 - (j + 1)) -
                Polynomial.C (q.coeff (j + 1)) * Polynomial.C a *
                  (Polynomial.X ^ (l - (j + 1)) * Polynomial.X) := by ring
            _ = (Polynomial.C (q.coeff j) - Polynomial.C (q.coeff (j + 1)) * Polynomial.C a) *
                  Polynomial.X ^ (l + 1 - (j + 1)) := by rw [hpow]; ring
        · by_cases hjle : j ≤ l
          · have hjeq : j = l := by omega
            subst j
            have hq0 : q.coeff (l + 1) = 0 :=
              Polynomial.coeff_eq_zero_of_natDegree_lt
                (lt_of_le_of_lt (hdeg_prod l (fun i => u i.castSucc)) (Nat.lt_succ_self l))
            rw [ite_eq_left le_rfl, ite_eq_right hjl, ite_eq_left le_rfl,
              mul_sub, Polynomial.coeff_sub, Polynomial.coeff_mul_X, Polynomial.coeff_mul_C, hq0]
            simp
          · have hnot : ¬ j + 1 ≤ l + 1 := by omega
            rw [ite_eq_right hjle, ite_eq_right hjl, ite_eq_right hnot]
            simp
  refine ⟨w, fun j => ?_⟩
  rw [hhom D w j, hprod_eq, hp_coeff j]
  split_ifs with hj
  · rfl
  · rfl

/-- Over `ℂ`, the homogeneous recurrence for last-mark descendant correlators factors into a
finite product of linear factors `Z - w_t * λ`. -/
theorem descendantCorrelator_linearFactorRecurrence
    (Y : SmoothProjectiveComplexVariety)
    [ModObj (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))).X Y.over]
    [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (haction : letI : MulAction (𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶
          (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))).X) (ComplexPoint Y.over) :=
        CategoryTheory.Hom.mulAction (𝟙_ (Over (Spec (CommRingCat.of ℂ))))
      ∀ (g : 𝟙_ (Over (Spec (CommRingCat.of ℂ))) ⟶
          (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))).X) (x : ComplexPoint Y.over),
        (TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ) (sigma := ULift (Fin 1))
          (ClosedPointAction.baseIso.hom ≫ g) ⟨0⟩) • x = g • x)
    (n : ℕ) (d : effectiveNumericalCurveClasses Y.structureMap) :
    let H := BorelCohomologyRing (ComplexPoint Y.over) ℂ
    letI : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
      (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
    ∃ (l : ℕ) (w : Fin l → ℂ),
      let P : Polynomial (Polynomial ℂ) :=
        ∏ t, (Polynomial.X - Polynomial.C (Polynomial.C (w t) * Polynomial.X))
      ∀ (B : H ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) H)
        (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ → List H →
          Module.Dual (Polynomial ℂ) H),
        GeometricBorelFundamentalSolutionInputs Y B cor →
        ∀ xs : List H, xs.length = n →
          ∀ (b : H) (q : ℕ), P.sum (fun j c => c * cor d (q + j) xs b) = 0 := by
  intro H
  let _ : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
    (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
  obtain ⟨D, c, hcD, hrec⟩ :=
    descendantCorrelator_homogeneousRecurrence Y haction (n + 1) d
  obtain ⟨w, hw⟩ := exists_linearFactorProduct_of_homogeneous D c hcD
  refine ⟨D, w, ?_⟩
  intro P B cor hB xs hxs b q
  rw [Polynomial.sum_def]
  have hsub : P.support ⊆ Finset.range (D + 1) := by
    intro j hj
    rw [Polynomial.mem_support_iff] at hj
    rw [Finset.mem_range, Nat.lt_succ_iff]
    by_contra hgt
    exact hj (by rw [hw j, ite_eq_right hgt])
  rw [Finset.sum_subset hsub (fun j _ hj => by
    rw [Polynomial.notMem_support_iff.mp hj, zero_mul])]
  have hterm (j : ℕ) (hj : j ∈ Finset.range (D + 1)) :
      P.coeff j * cor d (q + j) xs b =
        Polynomial.C ((c D)⁻¹) * (Polynomial.C (c j) * Polynomial.X ^ (D - j) *
          cor d (q + j) xs b) := by
    rw [hw j, ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)), map_mul]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
    hrec B cor hB xs (by omega) b q, mul_zero]

end HodgeAtoms
