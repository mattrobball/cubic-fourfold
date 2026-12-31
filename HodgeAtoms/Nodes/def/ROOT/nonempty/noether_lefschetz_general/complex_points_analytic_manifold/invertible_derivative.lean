module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Algebra.Proj.Dehomogenize
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_points.zero_locus
public import HodgeAtoms.Nodes.«def».cubic_fourfold.analytic_transport.biholomorphism_public.projectiveAffineCoords
import Mathlib.Algebra.Homology.ComplexShape
import Mathlib.CategoryTheory.Countable
import Mathlib.RingTheory.Coalgebra.Basic
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.MvPolynomial
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import TauCeti.Data.Finsupp.Weight

@[expose] public section

open Set Topology HodgeAtoms
open scoped Manifold ContDiff

/-- At a point of the projective zero locus where the permuted dehomogenized equation has
nonzero partial derivative in the last coordinate, the derivative of the equation in the last
coordinate is invertible at the point. This is the one-variable derivative of the
dehomogenized polynomial. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.complex_points_analytic_manifold.invertible_derivative"]
theorem «def.ROOT.nonempty.noether_lefschetz_general.complex_points_analytic_manifold.invertible_derivative»
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (p : cubicFourfoldComplexPoints F hF hhom) (j : Fin 6) (_hj : p.1.rep j ≠ 0)
    (e : Fin 5 ≃ {k : Fin 6 // k ≠ j}) (i : Fin 5)
    (s : Fin 4 ⊕ Fin 1 ≃ Fin 5) (_hsi : s (Sum.inr 0) = i) :
    let f : MvPolynomial (Fin 5) ℂ :=
      MvPolynomial.rename e.symm (AlgebraicGeometry.Proj.dehomogenize ℂ j F)
    let P : Fin 1 → MvPolynomial (Fin 4 ⊕ Fin 1) ℂ :=
      fun _ => MvPolynomial.rename s.symm f
    let G : (Fin 4 → ℂ) × (Fin 1 → ℂ) → (Fin 1 → ℂ) :=
      fun q t => MvPolynomial.eval (Sum.elim q.1 q.2) (P t)
    let a : Fin 4 → ℂ := fun k => projectiveAffineCoords p.1 j (e (s (Sum.inl k))).1
    let b : Fin 1 → ℂ := fun k => projectiveAffineCoords p.1 j (e (s (Sum.inr k))).1
    MvPolynomial.eval (fun k => projectiveAffineCoords p.1 j (e k).1) (MvPolynomial.pderiv i f) ≠ 0 →
    G (a, b) = 0 → (fderiv ℂ (fun w => G (a, w)) b).IsInvertible := by
  classical
  intro f P G a b hderiv hab
  set c0 : Fin 5 → ℂ := fun k => projectiveAffineCoords p.1 j (e k).1 with hc0
  set D : ℂ := MvPolynomial.eval (Function.update c0 i (b 0)) (MvPolynomial.pderiv i f) with hD
  have hb0 : b 0 = c0 i := by
    show projectiveAffineCoords p.1 j (e (s (Sum.inr 0))).1 = c0 i
    rw [_hsi]
  have hD0 : D ≠ 0 := by
    show MvPolynomial.eval (Function.update c0 i (b 0)) (MvPolynomial.pderiv i f) ≠ 0
    rw [hb0, Function.update_eq_self]
    exact hderiv
  have hcomp : ∀ w : Fin 1 → ℂ, (Sum.elim a w) ∘ s.symm = Function.update c0 i (w 0) := by
    intro w
    funext k
    simp only [Function.comp_apply]
    by_cases hk : k = i
    · rw [hk]
      have h1 : s.symm i = Sum.inr 0 := by
        rw [← _hsi]; exact Equiv.symm_apply_apply s (Sum.inr 0)
      rw [h1, Sum.elim_inr]
      exact (Function.update_self i (w 0) c0).symm
    · cases hs : s.symm k with
      | inl m =>
        rw [Sum.elim_inl, Function.update_of_ne hk]
        have hsk : s (Sum.inl m) = k := by
          rw [← hs]; exact Equiv.apply_symm_apply s k
        show projectiveAffineCoords p.1 j (e (s (Sum.inl m))).1 = c0 k
        rw [hsk]
      | inr m =>
        have h0 : m = 0 := Subsingleton.elim m 0
        subst h0
        have hsk : s (Sum.inr 0) = k := by
          rw [← hs]; exact Equiv.apply_symm_apply s k
        rw [_hsi] at hsk
        exact (hk hsk.symm).elim
  have hG : ∀ w : Fin 1 → ℂ, G (a, w) = fun _ => MvPolynomial.eval (Function.update c0 i (w 0)) f := by
    intro w
    funext t
    show MvPolynomial.eval (Sum.elim a w) (MvPolynomial.rename s.symm f) =
      MvPolynomial.eval (Function.update c0 i (w 0)) f
    rw [MvPolynomial.eval_rename, hcomp w]
  have hderivAtGen : ∀ (g : MvPolynomial (Fin 5) ℂ),
      HasDerivAt (fun y => MvPolynomial.eval (Function.update c0 i y) g)
        (MvPolynomial.eval (Function.update c0 i ((ContinuousLinearMap.proj (R := ℂ)
          (φ := fun _ : Fin 1 => ℂ) 0) b)) (MvPolynomial.pderiv i g))
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0) b) := by
    intro g
    induction g using MvPolynomial.induction_on with
    | C c =>
      simp [MvPolynomial.eval_C, MvPolynomial.pderiv_C]
      exact hasDerivAt_const _ c
    | add p q hp hq =>
      simp only [MvPolynomial.eval_add, map_add]
      exact hp.add hq
    | mul_X p k hp =>
      by_cases hk : k = i
      · rw [hk]
        have hpp : MvPolynomial.pderiv i (p * MvPolynomial.X i) =
            MvPolynomial.pderiv i p * MvPolynomial.X i + p := by
          rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_self, mul_one]
        rw [hpp]
        simp only [MvPolynomial.eval_mul, MvPolynomial.eval_X, Function.update_self, map_add,
          map_mul]
        convert (hp.mul (hasDerivAt_id _)) using 1
        · ext y
          simp [Pi.mul_apply]
        · simp [mul_one, id]
      · have hpp : MvPolynomial.pderiv i (p * MvPolynomial.X k) =
            MvPolynomial.pderiv i p * MvPolynomial.X k := by
          rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_of_ne hk, mul_zero, add_zero]
        rw [hpp]
        simp only [MvPolynomial.eval_mul, MvPolynomial.eval_X, Function.update_of_ne hk, map_add,
          map_mul]
        exact hp.mul_const (c0 k)
  have hderivAt := hderivAtGen f
  have hscalar : HasFDerivAt (fun w : Fin 1 → ℂ => MvPolynomial.eval (Function.update c0 i (w 0)) f)
      ((ContinuousLinearMap.toSpanSingleton ℂ D).comp
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0)) b :=
    HasFDerivAt.comp (f := ⇑(ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0)) (x := b)
      hderivAt.hasFDerivAt
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0).hasFDerivAt
  have hFD : HasFDerivAt (fun w => fun _ => MvPolynomial.eval (Function.update c0 i (w 0)) f)
      (ContinuousLinearMap.pi (fun _ : Fin 1 =>
        (ContinuousLinearMap.toSpanSingleton ℂ D).comp
          (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0))) b := by
    apply hasFDerivAt_pi''
    intro i
    simp only [ContinuousLinearMap.proj_pi]
    exact hscalar
  have hfun : (fun w => G (a, w)) = fun w => fun _ => MvPolynomial.eval (Function.update c0 i (w 0)) f :=
    funext hG
  rw [hfun, hFD.fderiv]
  let e : (Fin 1 → ℂ) ≃L[ℂ] (Fin 1 → ℂ) :=
    { toFun := fun w t => D * w 0
      invFun := fun w t => D⁻¹ * w 0
      map_add' := by
        intro x y
        funext t
        simp [Pi.add_apply, mul_add]
      map_smul' := by
        intro c x
        funext t
        simp [Pi.smul_apply, smul_eq_mul, mul_comm, mul_assoc]
      left_inv := by
        intro w
        funext t
        have h0 : t = 0 := Subsingleton.elim t 0
        subst h0
        simp only [← mul_assoc, inv_mul_cancel₀ hD0, one_mul]
      right_inv := by
        intro w
        funext t
        have h0 : t = 0 := Subsingleton.elim t 0
        subst h0
        simp only [← mul_assoc, mul_inv_cancel₀ hD0, one_mul]
      continuous_toFun := continuous_pi (fun t => continuous_const.mul (continuous_apply 0))
      continuous_invFun := continuous_pi (fun t => continuous_const.mul (continuous_apply 0)) }
  refine ⟨e, ?_⟩
  ext w t
  have h0 : t = 0 := Subsingleton.elim t 0
  subst h0
  simp only [ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, ContinuousLinearMap.proj_apply]
  show (D * w 0) = (w 0) * D
  rw [mul_comm]
