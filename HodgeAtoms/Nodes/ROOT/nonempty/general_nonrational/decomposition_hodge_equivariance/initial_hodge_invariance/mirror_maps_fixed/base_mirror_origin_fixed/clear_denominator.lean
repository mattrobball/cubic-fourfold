module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda
import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.blowup_map_taylor.child3_r_two_q_lambda

public section

namespace HodgeAtoms

/-- Clear the positive normal factors before evaluating at zero equivariant parameter. -/
theorem borelLoopExpansionAtInfinity_clear_positive_factors
    (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    (R : Type) [CommRing R]
    {V : Type} [AddCommGroup V] (E : BorelCohomologyRing Y R →+ V)
    (hE : ∀ x, E (borelLambda Y R * x) = 0)
    {v : LocalizedBorelLoopCohomology Y R} {a : ℤ → BorelCohomologyRing Y R}
    (ha : BorelLoopExpansionAtInfinity Y R v a) (m : ℕ) :
    ∃ b : ℤ → BorelCohomologyRing Y R, BorelLoopExpansionAtInfinity Y R
      (algebraMap (MvPolynomial Bool R) (LocalizedBorelLoopCohomology Y R)
        (∏ i ∈ Finset.range m, (MvPolynomial.X true + (i + 1) • MvPolynomial.X false)) * v) b ∧
      ∀ i : ℤ, E (b i) = m.factorial • E (a (i - m)) := by
  induction m with
  | zero =>
    refine ⟨a, ?_, ?_⟩
    · simpa only [Finset.range_zero, Finset.prod_empty, map_one, one_mul] using ha
    · intro i
      simp
  | succ m ih =>
    obtain ⟨b, hb, hev⟩ := ih
    refine ⟨fun i => borelLambda Y R * b i + (m + 1) • b (i - 1), ?_, ?_⟩
    · have hz := borelLoopExpansionAtInfinity_zsmul Y R ((m + 1 : ℕ) : ℤ)
        (borelLoopExpansionAtInfinity_z_mul Y R hb)
      have hadd := borelLoopExpansionAtInfinity_add Y R
        (borelLoopExpansionAtInfinity_lambda_mul Y R hb) hz
      rw [Finset.prod_range_succ, mul_comm (∏ i ∈ Finset.range m,
        (MvPolynomial.X true + (i + 1) • MvPolynomial.X false : MvPolynomial Bool R)),
        map_mul, map_add, map_nsmul, mul_assoc, add_mul, smul_mul_assoc]
      simpa only [natCast_zsmul] using hadd
    · intro i
      rw [map_add, hE, zero_add, map_nsmul, hev, Nat.factorial_succ, mul_smul,
        show i - 1 - (m : ℤ) = i - ((m + 1 : ℕ) : ℤ) by omega]

end HodgeAtoms
