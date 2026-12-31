module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.fundamental_solution_tangent_coefficient
public import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.localizedZ
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity.api
import HodgeAtoms.Nodes.change.fundamental_solution_tangent_coefficient.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.localizedZ.api

public section

namespace HodgeAtoms

/-- Expansion of a series whose expansion at infinity is the tangent coefficient of an input `p`
in the series of the single monomials `X ^ k` at `(i, 0)`, over any space with an action of the
one-dimensional torus and any degree monoid. -/
@[blueprint "borel_dressed_series_expansion"]
theorem borelDressedSeries_expansion {N : ℕ} {F D : Type} [TopologicalSpace F] [MulAction ℂˣ F]
    [ContinuousSMul ℂˣ F] [AddMonoid D] [DecidableEq D] [Finset.HasAntidiagonal D]
    [Module (Polynomial ℂ) (BorelCohomologyRing F ℂ)]
    (hC : ∀ (c : ℂ) (w : BorelCohomologyRing F ℂ), Polynomial.C c • w = c • w)
    (bulk : (Fin N ×ₗ ℕ) → BorelCohomologyRing F ℂ) (odd : (Fin N ×ₗ ℕ) → Bool)
    (b : Fin N → BorelCohomologyRing F ℂ) (oddb : Fin N → Bool)
    (B : BorelCohomologyRing F ℂ ≃ₗ[Polynomial ℂ]
      Module.Dual (Polynomial ℂ) (BorelCohomologyRing F ℂ))
    (cor : D → ℕ → List (BorelCohomologyRing F ℂ) →
      Module.Dual (Polynomial ℂ) (BorelCohomologyRing F ℂ))
    (p : D → ((Fin N ×ₗ ℕ) →₀ ℕ) → ((Fin N × ℕ) →₀ Polynomial ℂ))
    (f : D → ((Fin N ×ₗ ℕ) →₀ ℕ) → LocalizedBorelLoopCohomology F ℂ)
    (hf : ∀ d m, BorelLoopExpansionAtInfinity F ℂ (f d m)
      (fundamentalSolutionTangentCoefficient B bulk odd cor b oddb p d m))
    (s : Fin N → ℕ → D → ((Fin N ×ₗ ℕ) →₀ ℕ) → LocalizedBorelLoopCohomology F ℂ)
    (hs : ∀ i k d m, BorelLoopExpansionAtInfinity F ℂ (s i k d m)
      (fundamentalSolutionTangentCoefficient B bulk odd cor b oddb
        (fun d' m' => if d' = 0 ∧ m' = 0 then
          Finsupp.single (i, 0) ((Polynomial.X : Polynomial ℂ) ^ k) else 0) d m))
    (d : D) (m : (Fin N ×ₗ ℕ) →₀ ℕ) (hm : ∀ j, odd j = true → m j ≤ 1) :
    f d m = ∑ degrees ∈ Finset.antidiagonal d, ∑ powers ∈ Finset.antidiagonal m,
      bulkKoszulSign (fun j => if odd j then 1 else 0)
          ((powers.1.toMultiset.sort ++ powers.2.toMultiset.sort).get) •
        ∑ term ∈ (p degrees.1 powers.1).support, ∑ k ∈ (p degrees.1 powers.1 term).support,
          ((p degrees.1 powers.1 term).coeff k) •
            ((localizedZ F) ^ term.2 * s term.1 k degrees.2 powers.2) := by
  refine borelLoopExpansionAtInfinity_eq_of_same F ℂ (hf d m) ?_
  have hseq : fundamentalSolutionTangentCoefficient B bulk odd cor b oddb p d m =
      fun t => ∑ degrees ∈ Finset.antidiagonal d, ∑ powers ∈ Finset.antidiagonal m,
        bulkKoszulSign (fun j => if odd j then 1 else 0)
            ((powers.1.toMultiset.sort ++ powers.2.toMultiset.sort).get) •
          ∑ term ∈ (p degrees.1 powers.1).support, ∑ k ∈ (p degrees.1 powers.1 term).support,
            ((p degrees.1 powers.1 term).coeff k) •
              fundamentalSolutionTangentCoefficient B bulk odd cor b oddb
                (fun d' m' => if d' = 0 ∧ m' = 0 then
                  Finsupp.single (term.1, 0) ((Polynomial.X : Polynomial ℂ) ^ k) else 0)
                degrees.2 powers.2 (t - (term.2 : ℤ)) := by
    funext t
    refine (fundamentalSolutionTangentCoefficient_expand B bulk odd cor b oddb p d m t hm).trans ?_
    refine Finset.sum_congr rfl fun degrees _ => Finset.sum_congr rfl fun powers _ => ?_
    refine congrArg _ (Finset.sum_congr rfl fun term _ => Finset.sum_congr rfl fun k _ => ?_)
    exact hC _ _
  rw [hseq]
  refine borelLoopExpansionAtInfinity_sum F ℂ _ _ _ fun degrees _ => ?_
  refine borelLoopExpansionAtInfinity_sum F ℂ _ _ _ fun powers _ => ?_
  refine borelLoopExpansionAtInfinity_zsmul F ℂ _ ?_
  refine borelLoopExpansionAtInfinity_sum F ℂ _ _ _ fun term _ => ?_
  refine borelLoopExpansionAtInfinity_sum F ℂ _ _ _ fun k _ => ?_
  refine borelLoopExpansionAtInfinity_smul F ℂ _ ?_
  rw [localizedZ_def]
  exact borelLoopExpansionAtInfinity_z_pow_mul F ℂ term.2 (hs term.1 k degrees.2 powers.2)

end HodgeAtoms
