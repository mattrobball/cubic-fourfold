module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.polynomial_diagonal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.binary_denominator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.infinity_conv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.zero_conv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normalize_recurrence
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.singular_cohomology_gring

public section
open scoped TensorProduct
namespace HodgeAtoms

/-- The two expansions of a localized Borel loop differ by a recurrent
sequence along each diagonal, with the same recurrence on all diagonals. -/
theorem bigJFixed_diagonal (F : Type) [TopologicalSpace F] :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    let E := borelTrivialActionPolynomialEquiv F (fun _ _ => rfl)
    ∀ (v : LocalizedBorelLoopCohomology F ℂ) (a : ℤ → BorelCohomologyRing F ℂ)
      (e : LaurentSeries (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))),
      BorelLoopExpansionAtInfinity F ℂ v a → CenterInverseLambdaExpansion F v e →
      ∃ (s : Finset ℕ) (c : ℕ → ℂ), ∀ r k : ℤ,
        let diff (l : ℤ) := (Polynomial.toLaurent (E.symm (a l))).coeff (r-l) -
          (e.coeff (-(r-l))).coeff l
        diff k = ∑ j ∈ s, c j • diff (k - (j + 1 : ℤ)) := by
  let : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  let : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  intro E v a e ha he
  obtain ⟨_, d, p, _, hv, hconv⟩ := (borelLoopExpansionAtInfinity_iff F ℂ v a).mp ha
  obtain ⟨N, s, c, hs, hN, hc, hd⟩ := bigJFixed_denominator d.val d.property
  obtain ⟨g, hg, hg'⟩ := bigJFixed_zero_conv F N s c hN v e he
  have clearD : algebraMap (MvPolynomial Bool ℂ) (LocalizedBorelLoopCohomology F ℂ) d.val * v =
      (1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ] p := by
    rw [hv, ← Algebra.smul_def, TensorProduct.smul_tmul', Algebra.smul_def,
      Localization.mk_eq_mk', IsLocalization.mul_mk'_eq_mk'_of_mul,
      IsLocalization.mk'_mul_cancel_left, map_one]
  rw [← hd, clearD] at hg
  refine bigJFixed_normalize_recurrence s c hs hc
    (fun r l : ℤ => (Polynomial.toLaurent (E.symm (a l))).coeff (r-l) -
      (e.coeff (-(r-l))).coeff l) ?_
  intro r k
  simp only [smul_sub, Finset.sum_sub_distrib]
  apply sub_eq_zero.mpr
  have h := bigJFixed_infinity_conv F N s c hN a k r
  dsimp only at h
  rw [← hd, hconv k] at h
  exact h.symm.trans ((bigJFixed_polynomial_diagonal F p g hg k (r+N-k)).symm.trans (hg' k r))

end HodgeAtoms
