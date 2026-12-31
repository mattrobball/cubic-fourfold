module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.discrete_fourier_support.finite_actual_chamber_support.frame_bulk_expansion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.discrete_fourier_support.finite_actual_chamber_support.frame_basis_dbc

public noncomputable section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

attribute [local instance] Classical.propDecidable

variable {Z : Type} [TopologicalSpace Z] [MulAction ℂˣ Z] [ContinuousSMul ℂˣ Z]

/-- An evaluation on lists of Borel classes that is additive and homogeneous in a
fixed insertion slot expands a slot filled by a finitely supported combination of
basis elements into the corresponding finite combination of slot fillings. -/
theorem eval_slot_basis {N : ℕ} :
    let H := BorelCohomologyRing Z ℂ
    letI : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
      (borelLambda Z ℂ)).toRingHom
    ∀ (basis : Fin N → H)
      (E : List H → Module.Dual (Polynomial ℂ) H)
      (hadd : ∀ (pre post : List H) (x y : H),
        E (pre ++ (x + y) :: post) = E (pre ++ x :: post) + E (pre ++ y :: post))
      (hsmul : ∀ (pre post : List H) (c : Polynomial ℂ) (x : H),
        E (pre ++ (c • x) :: post) = c • E (pre ++ x :: post))
      (f : Fin N →₀ Polynomial ℂ)
      (pre post : List H),
      E (pre ++ (f.sum fun i c => c • basis i) :: post) =
        f.sum (fun i c => c • E (pre ++ basis i :: post)) := by
  intro H
  letI : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
    (borelLambda Z ℂ)).toRingHom
  intro basis E hadd hsmul f pre post
  classical
  have hzero : E (pre ++ (0 : (BorelCohomologyRing Z ℂ)) :: post) = 0 := by
    have h := hsmul pre post (0 : Polynomial ℂ) (0 : (BorelCohomologyRing Z ℂ))
    simpa using h
  induction f using Finsupp.induction_linear with
  | zero =>
    simp only [Finsupp.sum_zero_index]
    exact hzero
  | add f g ihf ihg =>
    have hfg : (f + g).sum (fun i c => c • basis i) =
        f.sum (fun i c => c • basis i) + g.sum (fun i c => c • basis i) := by
      rw [Finsupp.sum_add_index']
      · intro i
        simp
      · intro i b1 b2
        rw [add_smul]
    have hfgR : (f + g).sum (fun i c => c • E (pre ++ basis i :: post)) =
        f.sum (fun i c => c • E (pre ++ basis i :: post)) +
          g.sum (fun i c => c • E (pre ++ basis i :: post)) := by
      rw [Finsupp.sum_add_index']
      · intro i
        simp
      · intro i b1 b2
        rw [add_smul]
    rw [hfg, hadd, ihf, ihg, hfgR]
  | single a b =>
    rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
    exact hsmul pre post b (basis a)

/-- Expand the bulk letters of a normalized bulk coefficient in a basis. Each ordered
word contributes its basis-expansion coefficients, and each resulting basis-word
evaluation is a scalar multiple of the normalized bulk coefficient of the basis-letter
multiset by a scalar independent of the evaluation. -/
theorem descendantBulkCoefficient_basis_expand_sorted {N : ℕ} {J : Type*} [LinearOrder J] :
    let H := BorelCohomologyRing Z ℂ
    letI : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
      (borelLambda Z ℂ)).toRingHom
    ∀ (basis : Fin N → H) (degree : Fin N → ℕ)
      (hdegree : ∀ i q, q ≠ degree i → (basis i) q = 0)
      (E : List H → Module.Dual (Polynomial ℂ) H)
      (hadd : ∀ (pre post : List H) (x y : H),
        E (pre ++ (x + y) :: post) = E (pre ++ x :: post) + E (pre ++ y :: post))
      (hsmul : ∀ (pre post : List H) (c : Polynomial ℂ) (x : H),
        E (pre ++ (c • x) :: post) = c • E (pre ++ x :: post))
      (hsym : ∀ (pre : List H) (x y : H) (post : List H) (p q : ℕ),
        PureDegree p x → PureDegree q y →
        E (pre ++ x :: y :: post) =
          ((-1 : Polynomial ℂ) ^ (p * q)) • E (pre ++ y :: x :: post))
      (bulk : J → H) (bc : J → Fin N →₀ Polynomial ℂ)
      (hbc : ∀ j, bulk j = (bc j).sum (fun i c => c • basis i))
      (odd : J → Bool) (m : J →₀ ℕ)
      (hno : ¬ ∃ j ∈ m.support, odd j = true ∧ 1 < m j)
      (pre : List H),
      descendantBulkCoefficient odd m (fun w => E (pre ++ w.map bulk)) =
        (∑ w ∈ (Finsupp.toMultiset m).toList.permutations.toFinset,
          algebraMap ℚ (Polynomial ℂ)
            ((((Finsupp.toMultiset m).toList.length.factorial : ℚ)⁻¹) *
              ((-1 : ℚ) ^ ((Finsupp.toMultiset m).toList.countP odd *
                ((Finsupp.toMultiset m).toList.countP odd - 1) / 2 +
                  monomialInversionCount odd w)))
            • expandBasisWord bc w).sum
          (fun y c => (c * basisWordScalar degree y) •
            descendantBulkCoefficient (basisOdd degree) ((y : Multiset (Fin N)).toFinsupp)
              (fun z => E (pre ++ z.map basis))) := by
  intro H
  letI : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
    (borelLambda Z ℂ)).toRingHom
  intro basis degree hdegree E hadd hsmul hsym bulk bc hbc odd m hno pre
  classical
  rw [descendantBulkCoefficient_basis_expand (Z := Z) basis E hadd hsmul bulk bc hbc odd m hno pre]
  have hfun : (fun y c => c • E (pre ++ List.map basis y)) =
      (fun y c => (c * basisWordScalar degree y) •
        descendantBulkCoefficient (basisOdd degree) ((y : Multiset (Fin N)).toFinsupp)
          (fun z => E (pre ++ z.map basis))) := by
    funext y
    funext c
    rw [eval_basisWord_eq_smul_DBC (Z := Z) basis degree hdegree E hsym pre y]
    rw [smul_smul]
  rw [hfun]

end HodgeAtoms
