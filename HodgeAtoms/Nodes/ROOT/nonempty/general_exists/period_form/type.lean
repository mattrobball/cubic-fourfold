module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.Topology.Algebra.Module.Alternating.AlmostComplexType
public import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form.det_form.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form.formula

public section

open MvPolynomial Matrix Function

namespace HodgeAtoms

variable {k : ℕ}

/-- The value of the determinant form when one of the later arguments is multiplied by a complex
number. -/
theorem complexDetForm_vecCons_update_smul {n : ℕ} (a : Fin (n + 1) → ℂ)
    (w : Fin n → Fin (n + 1) → ℂ) (l : Fin n) (c : ℂ) :
    complexDetForm (n + 1) (vecCons a (update w l (c • w l))) =
      c * complexDetForm (n + 1) (vecCons a w) := by
  have h : vecCons a (update w l (c • w l)) = update (vecCons a w) l.succ (c • w l) :=
    Fin.cons_update _ _ _ _
  rw [h, complexDetForm_update_smul]
  congr 2
  rw [show w l = vecCons a w l.succ from rfl, update_eq_self]

/-- The sum over the slots of the effect of the complex structure on a complex multilinear term. -/
theorem sum_complexDetForm_update_I (a : Fin (k + 1) → ℂ) (w : Fin k → Fin (k + 1) → ℂ) :
    ∑ m, complexDetForm (k + 1) (vecCons a (update w m (Complex.I • w m))) =
      (k * Complex.I) * complexDetForm (k + 1) (vecCons a w) := by
  simp only [complexDetForm_vecCons_update_smul, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_assoc]

/-- The sum over the slots of the effect of the complex structure on the alternating sum of terms
with one vector inside a real linear map. -/
theorem sum_alternating_update_I (N x : Fin (k + 1 + 2) → ℂ)
    (L : (Fin (k + 1 + 2) → ℂ) → Fin (k + 1 + 2) → ℂ) (v : Fin (k + 1) → Fin (k + 1 + 2) → ℂ) :
    ∑ m, ∑ j : Fin (k + 1), (-1 : ℂ) ^ (j : ℕ) * complexDetForm (k + 1 + 2)
        (vecCons (L (update v m (Complex.I • v m) j)) (vecCons N
          (vecCons x (j.removeNth (update v m (Complex.I • v m)))))) =
      ∑ j : Fin (k + 1), (-1 : ℂ) ^ (j : ℕ) * complexDetForm (k + 1 + 2)
        (vecCons (L (Complex.I • v j)) (vecCons N (vecCons x (j.removeNth v)))) +
      (k * Complex.I) * ∑ j : Fin (k + 1), (-1 : ℂ) ^ (j : ℕ) * complexDetForm (k + 1 + 2)
        (vecCons (L (v j)) (vecCons N (vecCons x (j.removeNth v)))) := by
  rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum, Fin.sum_univ_succAbove _ j, update_self, Fin.removeNth_update]
  have h (l : Fin k) : complexDetForm (k + 1 + 2)
      (vecCons (L (update v (j.succAbove l) (Complex.I • v (j.succAbove l)) j)) (vecCons N
        (vecCons x (j.removeNth (update v (j.succAbove l) (Complex.I • v (j.succAbove l))))))) =
      Complex.I * complexDetForm (k + 1 + 2)
        (vecCons (L (v j)) (vecCons N (vecCons x (j.removeNth v)))) := by
    rw [update_of_ne (Fin.succAbove_ne j l).symm]
    have h1 : j.removeNth (update v (j.succAbove l) (Complex.I • v (j.succAbove l))) =
        update (j.removeNth v) l (Complex.I • j.removeNth v l) :=
      Fin.removeNth_update_succAbove j l _ v
    have h2 : vecCons N (vecCons x (update (j.removeNth v) l (Complex.I • j.removeNth v l))) =
        update (vecCons N (vecCons x (j.removeNth v))) l.succ.succ
          (Complex.I • vecCons N (vecCons x (j.removeNth v)) l.succ.succ) := by
      rw [show vecCons x (update (j.removeNth v) l (Complex.I • j.removeNth v l)) =
        update (vecCons x (j.removeNth v)) l.succ (Complex.I • j.removeNth v l) from
          Fin.cons_update _ _ _ _]
      exact Fin.cons_update _ _ _ _
    rw [h1, h2, complexDetForm_vecCons_update_smul]
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- **The period lift has type `(k + 1, 0) + (k, 1)`.** Write `𝒟` for the derivation of alternating
forms given by the complex structure `i`; it is `(p - q) i` on forms of type `(p, q)`. The period
lift, a form of degree `k + 1`, satisfies `(𝒟 - (k + 1) i) (𝒟 - (k - 1) i) = 0`. -/
@[blueprint "nl_period_lift_type"]
theorem alternatingDerivation_periodLift {d : ℕ} {F : MvPolynomial (Fin (k + 1 + 2)) ℂ}
    (hF : F.IsHomogeneous (d + 1)) (x : Fin (k + 1 + 2) → ℂ)
    (hx : ∃ i, eval x (pderiv i F) ≠ 0) :
    (Complex.I • ContinuousLinearMap.id ℝ (Fin (k + 1 + 2) → ℂ)).alternatingDerivation
        ((Complex.I • ContinuousLinearMap.id ℝ (Fin (k + 1 + 2) → ℂ)).alternatingDerivation
          (periodLift F x)) =
      (2 * k * Complex.I) •
        (Complex.I • ContinuousLinearMap.id ℝ (Fin (k + 1 + 2) → ℂ)).alternatingDerivation
          (periodLift F x) + ((k : ℂ) ^ 2 - 1) • periodLift F x := by
  -- the four building blocks
  set P : Fin (k + 1 + 2) → ℂ := (1 / 2 : ℂ) •
    (fderiv ℝ (dualVector F) x (dualVector F x) -
      Complex.I • fderiv ℝ (dualVector F) x (Complex.I • dualVector F x)) with hP
  set L := fderiv ℝ (dualVector F) x with hLdef
  set N := dualVector F x with hN
  let C (v : Fin (k + 1) → Fin (k + 1 + 2) → ℂ) : ℂ :=
    complexDetForm (k + 1 + 2) (vecCons P (vecCons x v))
  let S (v : Fin (k + 1) → Fin (k + 1 + 2) → ℂ) : ℂ :=
    ∑ j : Fin (k + 1), (-1 : ℂ) ^ (j : ℕ) * complexDetForm (k + 1 + 2)
      (vecCons (L (v j)) (vecCons N (vecCons x (j.removeNth v))))
  let S' (v : Fin (k + 1) → Fin (k + 1 + 2) → ℂ) : ℂ :=
    ∑ j : Fin (k + 1), (-1 : ℂ) ^ (j : ℕ) * complexDetForm (k + 1 + 2)
      (vecCons (L (Complex.I • v j)) (vecCons N (vecCons x (j.removeNth v))))
  have hW (v : Fin (k + 1) → Fin (k + 1 + 2) → ℂ) : periodLift F x v = C v + S v :=
    periodLift_apply hF x hx v
  have hC (v : Fin (k + 1) → Fin (k + 1 + 2) → ℂ) :
      ∑ m, C (update v m (Complex.I • v m)) = ((k + 1) * Complex.I) * C v := by
    have h (m : Fin (k + 1)) : C (update v m (Complex.I • v m)) = Complex.I * C v := by
      have h1 : vecCons x (update v m (Complex.I • v m)) =
          update (vecCons x v) m.succ (Complex.I • vecCons x v m.succ) := Fin.cons_update _ _ _ _
      change complexDetForm (k + 1 + 2) (vecCons P (vecCons x (update v m (Complex.I • v m)))) = _
      rw [h1, complexDetForm_vecCons_update_smul]
    simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have hS (v : Fin (k + 1) → Fin (k + 1 + 2) → ℂ) :
      ∑ m, S (update v m (Complex.I • v m)) = S' v + (k * Complex.I) * S v :=
    sum_alternating_update_I N x L v
  have hS' (v : Fin (k + 1) → Fin (k + 1 + 2) → ℂ) :
      ∑ m, S' (update v m (Complex.I • v m)) = -S v + (k * Complex.I) * S' v := by
    refine (sum_alternating_update_I N x (fun u => L (Complex.I • u)) v).trans ?_
    congr 1
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h : L (Complex.I • Complex.I • v j) = (-1 : ℂ) • L (v j) := by
      rw [smul_smul, Complex.I_mul_I, neg_one_smul, map_neg, neg_one_smul]
    simp only [h, complexDetForm_vecCons_smul]
    ring
  have hD (v : Fin (k + 1) → Fin (k + 1 + 2) → ℂ) :
      (Complex.I • ContinuousLinearMap.id ℝ (Fin (k + 1 + 2) → ℂ)).alternatingDerivation
        (periodLift F x) v = ((k + 1) * Complex.I) * C v + (S' v + (k * Complex.I) * S v) := by
    rw [ContinuousLinearMap.alternatingDerivation_apply, ← hC, ← hS, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ => hW _
  ext v
  rw [ContinuousLinearMap.alternatingDerivation_apply]
  refine (Finset.sum_congr rfl fun m _ => hD (update v m (Complex.I • v m))).trans ?_
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, hD, hW]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hC, hS,
    hS']
  linear_combination (((k : ℂ) + 1) ^ 2 * C v + k ^ 2 * S v - 2 * k * (k + 1) * C v
    - 2 * k ^ 2 * S v) * Complex.I_sq

end HodgeAtoms
