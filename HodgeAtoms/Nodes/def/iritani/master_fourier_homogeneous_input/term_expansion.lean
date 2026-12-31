module

public import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.sign
public import HodgeAtoms.Nodes.«def».iritani.rational_bulk_lattice_inclusion
public import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution
import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity.api
import HodgeAtoms.Nodes.«def».iritani.rational_bulk_lattice_inclusion.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.genuszero
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.hat_surjective.loop_degree

public section

open scoped TensorProduct

namespace HodgeAtoms

/-- A parameter polynomial acts on the localized loop module as multiplication by its image. -/
theorem borelLoopLocalization_smul_eq_mul (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y]
    [ContinuousSMul ℂˣ Y] (s : MvPolynomial Bool ℂ) (v : LocalizedBorelLoopCohomology Y ℂ) :
    (algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ) s) • v =
      (algebraMap (MvPolynomial Bool ℂ) (LocalizedBorelLoopCohomology Y ℂ) s) * v := by
  induction v using TensorProduct.induction_on with
  | zero => rw [smul_zero, mul_zero]
  | tmul x y =>
    have hA : algebraMap (MvPolynomial Bool ℂ) (LocalizedBorelLoopCohomology Y ℂ) s =
        algebraMap (MvPolynomial Bool ℂ) (HomogeneousParameterLocalization ℂ) s ⊗ₜ[MvPolynomial Bool ℂ]
          (1 : BorelLoopCohomologyRing Y ℂ) :=
      rfl
    rw [hA, Algebra.TensorProduct.tmul_mul_tmul, one_mul, TensorProduct.smul_tmul',
      smul_eq_mul]
  | add x y hx hy => rw [smul_add, mul_add, hx, hy]

variable {F : Type} [TopologicalSpace F] [MulAction ℂˣ F] [ContinuousSMul ℂˣ F]

/-- An operator linear over the localized parameters commutes with powers of the loop
parameter. -/
theorem localizedLoop_map_z_pow_mul
    (K : LocalizedBorelLoopCohomology F ℂ →ₗ[HomogeneousParameterLocalization ℂ]
      LocalizedBorelLoopCohomology F ℂ) (t : ℕ) (v : LocalizedBorelLoopCohomology F ℂ) :
    K ((algebraMap (MvPolynomial Bool ℂ) (LocalizedBorelLoopCohomology F ℂ)
        (MvPolynomial.X false)) ^ t * v) =
      (algebraMap (MvPolynomial Bool ℂ) (LocalizedBorelLoopCohomology F ℂ)
        (MvPolynomial.X false)) ^ t * K v := by
  rw [← map_pow, ← borelLoopLocalization_smul_eq_mul F _ v, map_smul,
    borelLoopLocalization_smul_eq_mul F]

variable [Module (Polynomial ℂ) (BorelCohomologyRing F ℂ)]

/-- A monomial in the equivariant parameter shifts the degree of a homogeneous class by twice
its exponent. -/
theorem borelLambda_monomial_smul_homogeneous
    (hsm : ∀ (p : Polynomial ℂ) (x : BorelCohomologyRing F ℂ),
      p • x = Polynomial.aeval (borelLambda F ℂ) p * x)
    (x : BorelCohomologyRing F ℂ) (n : ℕ) (hx : ∀ q, q ≠ n → x q = 0) (a : ℂ) (j q : ℕ)
    (hq : q ≠ n + 2 * j) :
    ((Polynomial.C a * Polynomial.X ^ j : Polynomial ℂ) • x) q = 0 := by
  obtain ⟨c, hc⟩ := borelLambda_pow_mul_component F x n hx j
  rw [hsm, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, mul_assoc, hc,
    ← Algebra.smul_def, DirectSum.smul_apply,
    DirectSum.of_eq_of_ne (β := fun k => (borelCohomology (ModuleCat.of ℂ ℂ) F k : Type)) _ q c hq,
    smul_zero]

variable {D I J : Type*} [Zero D] [LinearOrder I] [LinearOrder J]

/-- If an operator on the localized loops expands at infinity, on constant homogeneous classes, as
the genus-zero fundamental solution of the insertions indexed by `I`, then on a polynomial multiple
of a homogeneous class times a power of the loop parameter it expands as the shifted fundamental
solution of the same insertions indexed by `J`, up to the sign of the reindexing. -/
theorem fundamentalSolutionTerm_expansion
    (hsm : ∀ (p : Polynomial ℂ) (x : BorelCohomologyRing F ℂ),
      p • x = Polynomial.aeval (borelLambda F ℂ) p * x)
    (K : LocalizedBorelLoopCohomology F ℂ →ₗ[HomogeneousParameterLocalization ℂ]
      LocalizedBorelLoopCohomology F ℂ)
    (B : BorelCohomologyRing F ℂ ≃ₗ[Polynomial ℂ]
      Module.Dual (Polynomial ℂ) (BorelCohomologyRing F ℂ))
    (cor : D → ℕ → List (BorelCohomologyRing F ℂ) →
      Module.Dual (Polynomial ℂ) (BorelCohomologyRing F ℂ))
    (hcor : ∀ (d : D) (k : ℕ) (p : Polynomial ℂ) (x : BorelCohomologyRing F ℂ)
      (xs : List (BorelCohomologyRing F ℂ)), cor d k ((p • x) :: xs) = p • cor d k (x :: xs))
    (e : J ≃ I) (bulkJ : J → BorelCohomologyRing F ℂ) (bulkI : I → BorelCohomologyRing F ℂ)
    (oddJ : J → Bool) (oddI : I → Bool)
    (hbulk : ∀ j, bulkI (e j) = bulkJ j) (hodd : ∀ j, oddI (e j) = oddJ j)
    (d : D) (v : J →₀ ℕ) (hv : ∀ j, oddI (e j) = true → v j ≤ 1)
    (hexp : ∀ (a : BorelCohomologyRing F ℂ) (n : ℕ), (∀ q, q ≠ n → a q = 0) →
      BorelLoopExpansionAtInfinity F ℂ
        (K ((1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ] Polynomial.C a))
        (fun i : ℤ => if i ≤ 0 then
          genusZeroFundamentalSolution B bulkI oddI cor a (decide (n % 2 = 1)) d
            (v.mapDomain e) (-i).toNat
          else 0))
    (x : BorelCohomologyRing F ℂ) (n : ℕ) (hx : ∀ q, q ≠ n → x q = 0)
    (c : Polynomial ℂ) (t : ℕ) :
    BorelLoopExpansionAtInfinity F ℂ
      (K (borelLoopToRational F (Polynomial.C (c • x) * Polynomial.X ^ t)))
      (fun i => if i ≤ (t : ℤ) then
        monomialEpsilonSign e oddI v •
          (c • genusZeroFundamentalSolution B bulkJ oddJ cor x (decide (n % 2 = 1)) d v
            (((t : ℤ) - i).toNat))
        else 0) := by
  -- one monomial of the scalar at a time
  have hterm : ∀ j : ℕ, BorelLoopExpansionAtInfinity F ℂ
      (K (borelLoopToRational F (Polynomial.C
        ((Polynomial.C (c.coeff j) * Polynomial.X ^ j : Polynomial ℂ) • x) * Polynomial.X ^ t)))
      (fun i => if i - (t : ℤ) ≤ 0 then
        genusZeroFundamentalSolution B bulkI oddI cor
          ((Polynomial.C (c.coeff j) * Polynomial.X ^ j : Polynomial ℂ) • x)
          (decide ((n + 2 * j) % 2 = 1)) d (v.mapDomain e) (-(i - (t : ℤ))).toNat
        else 0) := by
    intro j
    rw [borelLoopToRational_C_mul_X_pow, localizedLoop_map_z_pow_mul, borelLoopToRational_apply]
    exact borelLoopExpansionAtInfinity_z_pow_mul F ℂ t
      (hexp _ (n + 2 * j) (borelLambda_monomial_smul_homogeneous hsm x n hx (c.coeff j) j))
  have hsum := borelLoopExpansionAtInfinity_sum F ℂ (Finset.range (c.natDegree + 1)) _ _
    (fun j _ => hterm j)
  have hleft : K (borelLoopToRational F (Polynomial.C (c • x) * Polynomial.X ^ t)) =
      ∑ j ∈ Finset.range (c.natDegree + 1), K (borelLoopToRational F (Polynomial.C
        ((Polynomial.C (c.coeff j) * Polynomial.X ^ j : Polynomial ℂ) • x) * Polynomial.X ^ t)) := by
    rw [← map_sum, ← map_sum, ← Finset.sum_mul, ← map_sum, ← Finset.sum_smul,
      ← Polynomial.as_sum_range_C_mul_X_pow c]
  have hright : (fun i : ℤ => if i ≤ (t : ℤ) then
        monomialEpsilonSign e oddI v •
          (c • genusZeroFundamentalSolution B bulkJ oddJ cor x (decide (n % 2 = 1)) d v
            (((t : ℤ) - i).toNat))
        else 0) =
      fun i => ∑ j ∈ Finset.range (c.natDegree + 1), if i - (t : ℤ) ≤ 0 then
        genusZeroFundamentalSolution B bulkI oddI cor
          ((Polynomial.C (c.coeff j) * Polynomial.X ^ j : Polynomial ℂ) • x)
          (decide ((n + 2 * j) % 2 = 1)) d (v.mapDomain e) (-(i - (t : ℤ))).toNat
        else 0 := by
    funext i
    by_cases hi : i ≤ (t : ℤ)
    · have hi' : i - (t : ℤ) ≤ 0 := by omega
      have hneg : -(i - (t : ℤ)) = (t : ℤ) - i := by ring
      simp only [ite_eq_left hi, ite_eq_left hi', hneg]
      have hpar : ∀ j, decide ((n + 2 * j) % 2 = 1) = decide (n % 2 = 1) := fun j => by
        rw [Nat.add_mul_mod_self_left]
      simp only [hpar, genusZeroFundamentalSolution_smul B bulkI oddI cor hcor,
        genusZeroFundamentalSolution_transport e B bulkJ bulkI oddJ oddI cor hbulk hodd
          x _ d v _ hv]
      rw [← Finset.sum_smul, ← Polynomial.as_sum_range_C_mul_X_pow c, smul_comm]
    · have hi' : ¬ i - (t : ℤ) ≤ 0 := by omega
      simp only [ite_eq_right hi, ite_eq_right hi', Finset.sum_const_zero]
  rw [hleft, hright]
  exact hsum

end HodgeAtoms
