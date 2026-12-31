module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.divisor_shifted_of_ordinary_laurent
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.ordinaryFourierSolutionValue_glue_finite

public section
open AlgebraicGeometry
open scoped Classical LaurentPolynomial
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms

/-- Assemble finite descendant alphabets at zero divisor shift. The arbitrary
pointwise predicate carries the two homogeneous degree conditions. -/
theorem lineFactorPair_glue (Y : SmoothProjectiveComplexVariety)
    {B : Type} [LinearOrder B] (θ : B → ℤ) :
    let D := effectiveNumericalCurveClasses Y.structureMap
    let H := OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ
    ∀ (A : D × ℤ → (B →₀ ℕ) → LaurentPolynomial H)
      (P : D × ℤ → (B →₀ ℕ) → H → Polynomial H → Prop),
    (∀ U : Finset B,
      ∃ (t : D × ℤ → (↥U →₀ ℕ) → H) (v : D × ℤ → (↥U →₀ ℕ) → Polynomial H),
        t 0 0 = 0 ∧ v 0 0 = 1 ∧
        (∀ x m, x.2 < 0 ∨ (∃ b : ↥U, Odd (θ b.1) ∧ 1 < m b) →
          t x m = 0 ∧ v x m = 0) ∧
        (∀ x m, P x (m.embDomain (Function.Embedding.subtype _)) (t x m) (v x m)) ∧
        OrdinaryFourierSolutionValue Y (fun b : ↥U => θ b.1) (fun d => (d, 0)) (fun _ => 1) t v
          (fun x m p => (A x (m.embDomain (Function.Embedding.subtype _))).coeff p)) →
      ∃ (t : D × ℤ → (B →₀ ℕ) → H) (v : D × ℤ → (B →₀ ℕ) → Polynomial H),
        t 0 0 = 0 ∧ v 0 0 = 1 ∧
        (∀ x m, x.2 < 0 ∨ (∃ b : B, Odd (θ b) ∧ 1 < m b) →
          t x m = 0 ∧ v x m = 0) ∧
        (∀ x m, P x m (t x m) (v x m)) ∧
        DivisorShiftedFourierSolutionValue Y θ (fun d => (d, 0)) 0 (fun _ => 0) t v
          (fun x m p => (A x m).coeff p) := by
  intro D H A P hfin
  obtain ⟨t,v,ht,hv,hs,hP,hord⟩ := ordinaryFourierSolutionValue_glue_finite
    Y θ (fun _ => 1) rfl 1 one_ne_zero (fun x m p => (A x m).coeff p) P
      (by simpa only [one_smul, map_one] using hfin)
  refine ⟨t,v,ht,by simpa only [one_smul,map_one] using hv,hs,hP,?_⟩
  have h := divisorShiftedFourierSolutionValue_of_ordinary_laurent Y θ 0
    IsNilpotent.zero (fun _ => 0) 1 t v A ht
    (by simpa only [Complex.exp_zero, one_smul] using hord)
  have hu : Function.update (t 0) 0 0 = t 0 := Function.update_eq_self_iff.mpr ht.symm
  rw [hu, Function.update_eq_self] at h
  simpa only [map_zero, zero_mul, IsNilpotent.exp_zero, one_mul, one_smul] using h

end HodgeAtoms
