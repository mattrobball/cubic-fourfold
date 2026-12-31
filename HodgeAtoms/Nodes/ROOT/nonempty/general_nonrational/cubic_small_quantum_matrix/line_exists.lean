module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.cubic_line_through_point
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.line_degree
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section

namespace HodgeAtoms

open MvPolynomial

/-- Every smooth cubic fourfold in complex projective five-space contains a line. For every
line contained in it, the conclusion of `lineDegree` holds: after a choice of linear coordinates,
the canonical quotient-`Proj` line is isomorphic over `ℂ` to `P¹`, it is an integral closed curve
on `X`, the restricted Serre twist is `O(1)` relative to that isomorphism, and its degree is one. -/
@[blueprint "ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists"]
theorem lineExistsAndDegree
    (F : MvPolynomial (Fin 6) ℂ)
    (hF : F ≠ 0)
    (hhom : F ∈ homogeneousSubmodule (Fin 6) ℂ 3)
    (hSmooth : AlgebraicGeometry.Smooth
      («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.hom) :
    ∃ ℓ : Fin 4 → MvPolynomial (Fin 6) ℂ,
      (∀ i, ℓ i ∈ homogeneousSubmodule (Fin 6) ℂ 1) ∧
      LinearIndependent ℂ ℓ ∧
      F ∈ Ideal.span (Set.range ℓ) ∧
      (∀ (ℓ' : Fin 4 → MvPolynomial (Fin 6) ℂ),
        (hℓ' : ∀ i, ℓ' i ∈ homogeneousSubmodule (Fin 6) ℂ 1) →
        (hind' : LinearIndependent ℂ ℓ') →
        (hcontain' : F ∈ Ideal.span (Set.range ℓ')) →
        type_of% (lineDegree ℓ' hℓ' hind' F hF hhom hcontain')) := by
  have hH : F.IsHomogeneous 3 := (mem_homogeneousSubmodule 3 F).1 hhom
  -- A homogeneous cubic in six variables has a nonzero zero: restrict to the affine line
  -- `(1, s, 0, 0, 0, 0)`. With no root there the restriction is a nonzero constant `c`, so
  -- `F (u, 1, 0, 0, 0, 0) = c * u ^ 3` for `u ≠ 0`, and by continuity `F` vanishes at `e₁`.
  obtain ⟨p, hp, hpF⟩ : ∃ p : Fin 6 → ℂ, p ≠ 0 ∧ MvPolynomial.eval p F = 0 := by
    by_contra hno
    push Not at hno
    let v : ℂ → Fin 6 → ℂ := fun s => ![1, s, 0, 0, 0, 0]
    let w : ℂ → Fin 6 → ℂ := fun u => ![u, 1, 0, 0, 0, 0]
    let f : Fin 6 → Polynomial ℂ := ![1, Polynomial.X, 0, 0, 0, 0]
    have hev : ∀ s, Polynomial.eval s (MvPolynomial.aeval f F) = MvPolynomial.eval (v s) F := by
      intro s
      have hgen : ∀ G : MvPolynomial (Fin 6) ℂ, Polynomial.eval s (MvPolynomial.aeval f G) =
          MvPolynomial.eval (fun i => Polynomial.eval s (f i)) G := by
        intro G
        induction G using MvPolynomial.induction_on with
        | C a => simp
        | add p q hp hq => simp [hp, hq]
        | mul_X p i hp => simp [hp]
      have hpt : (fun i => Polynomial.eval s (f i)) = v s := by
        funext i
        fin_cases i <;> simp [v, f]
      rw [hgen F, hpt]
    have hv : ∀ s, v s ≠ 0 := fun s h0 => one_ne_zero (by simpa [v] using congrFun h0 0 : (1 : ℂ) = 0)
    have hdeg : (MvPolynomial.aeval f F : Polynomial ℂ).degree = 0 := by
      by_contra hd
      obtain ⟨s, hs⟩ := IsAlgClosed.exists_root _ hd
      exact hno (v s) (hv s) (by rw [← hev]; exact hs)
    obtain ⟨c, hc⟩ : ∃ c, (MvPolynomial.aeval f F : Polynomial ℂ) = Polynomial.C c :=
      ⟨_, Polynomial.eq_C_of_degree_eq_zero hdeg⟩
    have hconst : ∀ s, MvPolynomial.eval (v s) F = c := fun s => by
      rw [← hev, hc, Polynomial.eval_C]
    have hw : ∀ u : ℂ, u ≠ 0 → MvPolynomial.eval (w u) F = c * u ^ 3 := by
      intro u hu
      have hwu : w u = u • v u⁻¹ := by
        funext i
        fin_cases i <;> simp [v, w, hu]
      rw [hwu, hH.eval_smul, hconst]
      ring
    have hwc : Continuous w := by
      refine continuous_pi fun i => ?_
      fin_cases i <;> simp [w] <;> fun_prop
    have hcont : Continuous fun u => MvPolynomial.eval (w u) F :=
      (MvPolynomial.continuous_eval F).comp hwc
    have heq : (fun u => MvPolynomial.eval (w u) F) = fun u => c * u ^ 3 :=
      Continuous.ext_on (dense_compl_singleton (0 : ℂ)) hcont (by fun_prop)
        (fun u hu => hw u hu)
    have h0 : MvPolynomial.eval (w 0) F = 0 := by simpa using congrFun heq 0
    have hw0 : w 0 ≠ 0 := fun h => one_ne_zero (by simpa [w] using congrFun h 1 : (1 : ℂ) = 0)
    exact hno (w 0) hw0 h0
  obtain ⟨ℓ, hℓ, hind, -, hmem⟩ := cubicLineThroughPoint F hH p hp hpF
  refine ⟨ℓ, fun i => (mem_homogeneousSubmodule 1 _).2 (hℓ i), hind, hmem, ?_⟩
  intro ℓ' hℓ' hind' hcontain'
  exact lineDegree ℓ' hℓ' hind' F hF hhom hcontain'

end HodgeAtoms
