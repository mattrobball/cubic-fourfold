module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.discrete_fourier_support.finite_actual_chamber_support.atom_input_expansion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.discrete_fourier_support.finite_actual_chamber_support.frame_bulk_expansion
public import HodgeAtoms.Nodes.def.iritani.master_fourier_homogeneous_input.sign
public import HodgeAtoms.Nodes.change.descendant_bulk_coefficient.sorted
import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution

public noncomputable section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

attribute [local instance] Classical.propDecidable

variable {Z : Type} [TopologicalSpace Z] [MulAction ℂˣ Z] [ContinuousSMul ℂˣ Z]

/-- At descendant depth zero, the genus-zero fundamental solution of a finitely
supported combination of Borel classes is the combination of the input classes
when `(d, m) = (0, 0)`, and zero otherwise. -/
theorem genusZeroFundamentalSolution_zero_basis_expand {N : ℕ} {J : Type*} {D : Type*}
    [LinearOrder J] [Zero D] :
    let H := BorelCohomologyRing Z ℂ
    letI : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
      (borelLambda Z ℂ)).toRingHom
    ∀ (pairing : H ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) H) (bulk : J → H)
      (odd : J → Bool) (correlator : D → ℕ → List H → Module.Dual (Polynomial ℂ) H)
      (basis : Fin N → H) (f : Fin N →₀ Polynomial ℂ) (aOdd : Bool) (d : D) (m : J →₀ ℕ),
      genusZeroFundamentalSolution pairing bulk odd correlator
          (f.sum fun a c => c • basis a) aOdd d m 0 =
        if d = 0 ∧ m = 0 then f.sum fun a c => c • basis a else 0 := by
  intro H
  letI : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
    (borelLambda Z ℂ)).toRingHom
  intro pairing bulk odd correlator basis f aOdd d m
  classical
  by_cases hdm : d = 0 ∧ m = 0
  · unfold genusZeroFundamentalSolution
    simp [hdm]
  · unfold genusZeroFundamentalSolution
    simp [hdm]

/-- At descendant depth `k + 1`, with `(d, m) ≠ (0, 0)` and no odd bulk coordinate
of multiplicity at least two, the genus-zero fundamental solution of a finitely
supported combination of Borel classes expands as the corresponding combination of
basis-word atom correlators, with explicit scalar coefficients. -/
theorem genusZeroFundamentalSolution_succ_basis_expand {N : ℕ} {J : Type*} {D : Type*}
    [LinearOrder J] [Zero D] :
    let H := BorelCohomologyRing Z ℂ
    letI : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
      (borelLambda Z ℂ)).toRingHom
    letI : DecidableEq J := fun a b => Classical.propDecidable (a = b)
    ∀ (pairing : H ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) H) (bulk : J → H)
      (odd : J → Bool) (correlator : D → ℕ → List H → Module.Dual (Polynomial ℂ) H)
      (hadd : ∀ (d : D) (k : ℕ) (pre post : List H) (x y : H),
        correlator d k (pre ++ (x + y) :: post) =
          correlator d k (pre ++ x :: post) + correlator d k (pre ++ y :: post))
      (hsmul : ∀ (d : D) (k : ℕ) (pre post : List H) (c : Polynomial ℂ) (x : H),
        correlator d k (pre ++ (c • x) :: post) = c • correlator d k (pre ++ x :: post))
      (basis : Fin N → H) (bc : J → Fin N →₀ Polynomial ℂ)
      (hbc : ∀ j, bulk j = (bc j).sum (fun i c => c • basis i))
      (f : Fin N →₀ Polynomial ℂ) (aOdd : Bool) (d : D) (m : J →₀ ℕ) (k : ℕ)
      (hdm : ¬(d = 0 ∧ m = 0))
      (hno : ¬ ∃ j ∈ m.support, odd j = true ∧ 1 < m j),
      genusZeroFundamentalSolution pairing bulk odd correlator
          (f.sum fun a c => c • basis a) aOdd d m (k + 1) =
        f.sum fun (a : Fin N) (c : Polynomial ℂ) =>
          c • ((-1 : Polynomial ℂ) ^ (if aOdd then m.toMultiset.toList.countP odd else 0) •
            pairing.symm ((∑ w ∈ (Finsupp.toMultiset m).toList.permutations.toFinset,
                algebraMap ℚ (Polynomial ℂ)
                  ((((Finsupp.toMultiset m).toList.length.factorial : ℚ)⁻¹) *
                    ((-1 : ℚ) ^ (((Finsupp.toMultiset m).toList.countP odd) *
                      (((Finsupp.toMultiset m).toList.countP odd) - 1) / 2 +
                      monomialInversionCount odd w))) • expandBasisWord bc w).sum
              (fun (y : List (Fin N)) (c' : Polynomial ℂ) =>
                c' • correlator d k (basis a :: y.map basis)))) := by
  intro H
  letI : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
    (borelLambda Z ℂ)).toRingHom
  intro pairing bulk odd correlator hadd hsmul basis bc hbc f aOdd d m k hdm hno
  classical
  letI : DecidableEq J := fun a b => Classical.propDecidable (a = b)
  rw [genusZeroFundamentalSolution_basis_sum (Z := Z) pairing bulk odd correlator
    hadd hsmul basis f aOdd d m (k + 1)]
  have hsum : ∀ a : Fin N,
      genusZeroFundamentalSolution pairing bulk odd correlator (basis a) aOdd d m (k + 1) =
        ((-1 : Polynomial ℂ) ^ (if aOdd then m.toMultiset.toList.countP odd else 0) •
          pairing.symm ((∑ w ∈ (Finsupp.toMultiset m).toList.permutations.toFinset,
              algebraMap ℚ (Polynomial ℂ)
                ((((Finsupp.toMultiset m).toList.length.factorial : ℚ)⁻¹) *
                  ((-1 : ℚ) ^ (((Finsupp.toMultiset m).toList.countP odd) *
                    (((Finsupp.toMultiset m).toList.countP odd) - 1) / 2 +
                    monomialInversionCount odd w))) • expandBasisWord bc w).sum
            (fun (y : List (Fin N)) (c' : Polynomial ℂ) =>
              c' • correlator d k (basis a :: y.map basis)))) := by
    intro a
    unfold genusZeroFundamentalSolution
    dsimp only
    rw [if_neg hdm]
    show ((-1 : Polynomial ℂ) ^ (if aOdd then m.toMultiset.toList.countP odd else 0) •
        pairing.symm (descendantBulkCoefficient odd m fun word =>
          correlator d k ([basis a] ++ word.map bulk))) = _
    rw [descendantBulkCoefficient_basis_expand basis (fun L => correlator d k L)
      (fun pre post x y => hadd d k pre post x y)
      (fun pre post c x => hsmul d k pre post c x)
      bulk bc hbc odd m hno [basis a]]
    simp only [List.singleton_append]
  have hfun : (fun (a : Fin N) (c : Polynomial ℂ) =>
        c • genusZeroFundamentalSolution pairing bulk odd correlator (basis a) aOdd d m (k + 1)) =
      fun (a : Fin N) (c : Polynomial ℂ) =>
        c • ((-1 : Polynomial ℂ) ^ (if aOdd then m.toMultiset.toList.countP odd else 0) •
          pairing.symm ((∑ w ∈ (Finsupp.toMultiset m).toList.permutations.toFinset,
              algebraMap ℚ (Polynomial ℂ)
                ((((Finsupp.toMultiset m).toList.length.factorial : ℚ)⁻¹) *
                  ((-1 : ℚ) ^ (((Finsupp.toMultiset m).toList.countP odd) *
                    (((Finsupp.toMultiset m).toList.countP odd) - 1) / 2 +
                    monomialInversionCount odd w))) • expandBasisWord bc w).sum
            (fun (y : List (Fin N)) (c' : Polynomial ℂ) =>
              c' • correlator d k (basis a :: y.map basis)))) := by
    funext a
    funext c
    rw [hsum a]
  rw [hfun]

end HodgeAtoms
