module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form.formula
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form.det_form.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form.det_form.scale
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form.dual_vector.smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form.plane.determinants
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form.plane.fermat
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.period_form.smooth
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.ContinuousAlternatingMap
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.FinCases

public section

open MvPolynomial Matrix

namespace HodgeAtoms

/-- The vector `(y₀, -y₀, y₁, -y₁, y₂, -y₂)`. -/
local notation "emb(" y ")" => (![y 0, -y 0, y 1, -y 1, y 2, -y 2] : Fin 6 → ℂ)

/-- The Fermat cubic in six variables. -/
local notation "F₀" => (∑ i, X i ^ 3 : MvPolynomial (Fin 6) ℂ)

/-- The product rule for the determinant form. -/
theorem hasDerivAt_complexDetForm {n : ℕ} {w : ℝ → Fin n → Fin n → ℂ} {w' : Fin n → Fin n → ℂ}
    {t : ℝ} (h : HasDerivAt w w' t) :
    HasDerivAt (fun r => complexDetForm n (w r))
      (∑ i, complexDetForm n (Function.update (w t) i (w' i))) t := by
  have h1 : HasFDerivAt (fun v => (complexDetForm n).toContinuousMultilinearMap v)
      ((complexDetForm n).toContinuousMultilinearMap.linearDeriv (w t)) (w t) :=
    (complexDetForm n).toContinuousMultilinearMap.hasFDerivAt (w t)
  refine (h1.comp_hasDerivAt t h).congr_deriv ?_
  exact ContinuousMultilinearMap.linearDeriv_apply _ _ _

/-- The period lift is differentiable where the gradient is not zero. -/
theorem differentiableAt_periodLift {n : ℕ} (F : MvPolynomial (Fin (n + 2)) ℂ)
    (x : Fin (n + 2) → ℂ) (hx : ∃ i, eval x (pderiv i F) ≠ 0) :
    DifferentiableAt ℝ (periodLift F) x := by
  have h := contDiffAt_periodLift_param (A := ℝ) (fun _ => F) ((0 : ℝ), x)
    (fun i => ((contDiff_eval_real (pderiv i F)).comp contDiff_snd).contDiffAt) hx
  have h1 : DifferentiableAt ℝ (fun q : ℝ × (Fin (n + 2) → ℂ) => periodLift F q.2) ((0 : ℝ), x) :=
    h.differentiableAt (by simp)
  exact DifferentiableAt.comp (g := fun q : ℝ × (Fin (n + 2) → ℂ) => periodLift F q.2)
    (f := fun x => ((0 : ℝ), x)) x h1 ((differentiableAt_const _).prodMk differentiableAt_id)

/-- The period lift of the Fermat cubic on four vectors of the space of the vectors
`(y₀, -y₀, y₁, -y₁, y₂, -y₂)`, at a point of this space, has derivative zero in the direction of the
dual vector. -/
@[blueprint "nl_fermat_period_normal_derivative"]
theorem fderiv_periodLift_fermatCubic_normal {y : Fin 3 → ℂ} (hy : y ≠ 0) (c : ℂ)
    (z : Fin 4 → Fin 3 → ℂ) :
    fderiv ℝ (fun x => periodLift (n := 4) F₀ x (fun j => emb((z j)))) emb(y)
      (c • dualVector F₀ emb(y)) = 0 := by
  set N := dualVector F₀ with hNdef
  set u := c • N emb(y) with hu
  have hx := planeVector_ne_zero hy
  have hN : ContDiffAt ℝ 2 N emb(y) := contDiffAt_dualVector _ _ (exists_pderiv_fermatCubic_ne hx)
  have hline : HasDerivAt (fun r : ℝ => emb(y) + r • u) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add emb(y)
  have h0 : emb(y) + (0 : ℝ) • u = emb(y) := by simp
  have hN1 : HasDerivAt (fun r : ℝ => N (emb(y) + r • u)) (fderiv ℝ N emb(y) u) 0 := by
    have h : HasFDerivAt N (fderiv ℝ N emb(y)) (emb(y) + (0 : ℝ) • u) := by
      rw [h0]
      exact (hN.differentiableAt (by simp)).hasFDerivAt
    exact h.comp_hasDerivAt (0 : ℝ) hline
  have hN2 (v : Fin 6 → ℂ) : ∃ w, HasDerivAt (fun r : ℝ => fderiv ℝ N (emb(y) + r • u) v) w 0 := by
    have h : DifferentiableAt ℝ (fderiv ℝ N) (emb(y) + (0 : ℝ) • u) := by
      rw [h0]
      exact (hN.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
    exact ⟨_, ((h.comp (0 : ℝ) hline.differentiableAt).clm_apply
      (differentiableAt_const v)).hasDerivAt⟩
  choose w hw using hN2
  -- each term of the sum has derivative zero
  have hterm (j : Fin 4) : HasDerivAt (fun r : ℝ => complexDetForm 6
      (vecCons (fderiv ℝ N (emb(y) + r • u) emb((z j))) (vecCons (N (emb(y) + r • u))
        (vecCons (emb(y) + r • u) (j.removeNth (fun j => emb((z j)))))))) 0 0 := by
    have hrow : HasDerivAt (fun r : ℝ => (vecCons (fderiv ℝ N (emb(y) + r • u) emb((z j)))
        (vecCons (N (emb(y) + r • u)) (vecCons (emb(y) + r • u)
          (j.removeNth (fun j => emb((z j)))))) : Fin 6 → Fin 6 → ℂ))
        (vecCons (w emb((z j))) (vecCons (fderiv ℝ N emb(y) u) (vecCons u 0))) 0 := by
      rw [hasDerivAt_pi]
      intro i
      refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i) i
      · exact hw _
      · exact hN1
      · exact hline
      · exact hasDerivAt_const _ _
    refine (hasDerivAt_complexDetForm hrow).congr_deriv ?_
    rw [h0]
    refine Finset.sum_eq_zero fun i _ => ?_
    refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i) i
    · refine complexDetForm_eq_zero_of_four (s := ![2, 3, 4, 5]) (by decide)
        (q := vecCons y (j.removeNth z)) fun i => ?_
      fin_cases i <;> rfl
    · refine complexDetForm_eq_zero_of_four (s := ![2, 3, 4, 5]) (by decide)
        (q := vecCons y (j.removeNth z)) fun i => ?_
      fin_cases i <;> rfl
    · refine complexDetForm_eq_zero_of_smul (i := 2) (j := 1) (by decide) (c := c) ?_
      rfl
    · refine (complexDetForm 6).map_coord_zero i.succ.succ.succ ?_
      rw [Function.update_self]
      rfl
  -- the curve stays away from the origin
  have hne : ∀ᶠ r : ℝ in nhds 0, emb(y) + r • u ≠ 0 := by
    refine hline.continuousAt.eventually_ne ?_
    rw [h0]
    exact hx
  have hsum : HasDerivAt (fun r : ℝ => periodLift (n := 4) F₀ (emb(y) + r • u)
      (fun j => emb((z j)))) 0 0 := by
    have h : HasDerivAt (fun r : ℝ => ∑ j : Fin 4, (-1) ^ (j : ℕ) * complexDetForm 6
        (vecCons (fderiv ℝ N (emb(y) + r • u) emb((z j))) (vecCons (N (emb(y) + r • u))
          (vecCons (emb(y) + r • u) (j.removeNth (fun j => emb((z j)))))))) 0 0 := by
      refine (HasDerivAt.fun_sum fun j _ => (hterm j).const_mul ((-1 : ℂ) ^ (j : ℕ))).congr_deriv ?_
      simp
    refine h.congr_of_eventuallyEq (hne.mono fun r hr => ?_)
    refine (periodLift_apply (k := 3) fermatCubic_isHomogeneous _
      (exists_pderiv_fermatCubic_ne hr) _).trans ?_
    refine (congrArg₂ (· + ·) ?_ rfl).trans (zero_add _)
    refine complexDetForm_eq_zero_of_four (s := ![2, 3, 4, 5]) (by decide) (q := z) fun i => ?_
    fin_cases i <;> rfl
  -- conclude by the chain rule
  have hW : HasFDerivAt (fun x => periodLift (n := 4) F₀ x (fun j => emb((z j))))
      (fderiv ℝ (fun x => periodLift (n := 4) F₀ x (fun j => emb((z j)))) emb(y))
      (emb(y) + (0 : ℝ) • u) := by
    rw [h0]
    exact ((differentiableAt_periodLift (n := 4) F₀ _
      (exists_pderiv_fermatCubic_ne hx)).continuousAlternatingMap_apply
      fun _ => differentiableAt_const _).hasFDerivAt
  have h : HasDerivAt (fun r : ℝ => periodLift (n := 4) F₀ (emb(y) + r • u) (fun j => emb((z j))))
      (fderiv ℝ (fun x => periodLift (n := 4) F₀ x (fun j => emb((z j)))) emb(y) u) 0 :=
    HasFDerivAt.comp_hasDerivAt (l := fun x => periodLift (n := 4) F₀ x (fun j => emb((z j))))
      (f := fun r : ℝ => emb(y) + r • u) (0 : ℝ) hW hline
  exact h.unique hsum

end HodgeAtoms
