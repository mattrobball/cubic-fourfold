module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.center_inverse_lambda_expansion
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.localizedZ
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.geometry_public.CohomologyRing
import HodgeAtoms.Nodes.«def».iritani.center_inverse_lambda_expansion.zero
import HodgeAtoms.Nodes.«def».iritani.center_inverse_lambda_expansion.mul
import HodgeAtoms.Nodes.«def».iritani.center_inverse_lambda_expansion.monomial
import HodgeAtoms.Nodes.«def».iritani.center_inverse_lambda_expansion.exists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.center_map_jacobian.child2_expansion_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.degreewise_completion_continuity.stationary_substitution_finiteness.center_inverse_lambda_expansion_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.child4
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.base_map_basis
import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_borel_laurent_evaluation.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.localizedZ.api

public section

open AlgebraicGeometry CategoryTheory
open scoped DirectSum

namespace HodgeAtoms

/-- The inverse-lambda expansion of a localized Borel loop class on a trivial-action space whose
ordinary cohomology vanishes above degree `M` has `z`-exponents bounded below and, for each
`z`-exponent, only finitely many nonzero `λ`-powers. -/
theorem bigJFixed_expansion_support (F : Type) [TopologicalSpace F] :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    ∀ (M : ℕ), (∀ (h : OrdinaryCohomologyRing F ℂ) (k : ℕ), M < k → h k = 0) →
    ∀ (v : LocalizedBorelLoopCohomology F ℂ)
      (s : LaurentSeries (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))),
      CenterInverseLambdaExpansion F v s →
      (∃ K : ℤ, ∀ (a k : ℤ), k < K → (s.coeff (-a)).coeff k = 0) ∧
      (∀ k : ℤ, {a : ℤ | (s.coeff (-a)).coeff k ≠ 0}.Finite) := by
  let : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  let : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  intro M hM v s hs
  have hInt : DirectSum.IsInternal (localizedBorelLoopDegree F ℂ) :=
    localizedBorelLoopDegree_isInternal F ℂ
  obtain ⟨u, hu⟩ := hInt.2 v
  have hmain : ∀ w : ⨁ C : ℤ, localizedBorelLoopDegree F ℂ C,
      ∃ s' : LaurentSeries (LaurentPolynomial (OrdinaryCohomologyRing F ℂ)),
        CenterInverseLambdaExpansion F (DirectSum.coeAddMonoidHom (localizedBorelLoopDegree F ℂ) w) s' ∧
        (∃ K : ℤ, ∀ (j m : ℤ), m < K → (s'.coeff j).coeff m = 0) ∧
        (∀ m : ℤ, {j : ℤ | (s'.coeff j).coeff m ≠ 0}.Finite) := by
    intro w
    induction w using DirectSum.induction_on with
    | zero =>
      refine ⟨0, ?_, ⟨0, fun _ _ _ => by simp⟩, fun _ => by simp⟩
      simpa using centerInverseLambdaExpansion_zero F
    | of C x =>
      obtain ⟨s', hs'⟩ := exists_centerInverseLambdaExpansion F x.1
      have hdeg : ∀ (j m : ℤ), (s'.coeff j).coeff m ≠ 0 →
          ∃ k : ℕ, k ≤ M ∧ (k : ℤ) + 2 * m - 2 * j = C := by
        intro j m hne
        have hex : ∃ k : ℕ, (((s'.coeff j).coeff m) k) ≠ 0 := by
          by_contra hall
          push Not at hall
          apply hne
          exact DFinsupp.ext hall
        obtain ⟨k, hk⟩ := hex
        have hkM : k ≤ M := by
          by_contra hgt
          exact hk (hM ((s'.coeff j).coeff m) k (Nat.lt_of_not_le hgt))
        exact ⟨k, hkM, centerInverseLambdaExpansion_coeff_degree_eq F x.1 C s' x.2 hs' j m k hk⟩
      refine ⟨s', ?_, ?_, ?_⟩
      · simpa [DirectSum.coeAddMonoidHom_of] using hs'
      · refine ⟨min 0 (C + 2 * s'.order - (M : ℤ)), fun j m hm => ?_⟩
        by_contra hne
        obtain ⟨k, hkM, heq⟩ := hdeg j m hne
        have hjord : s'.order ≤ j := by
          by_contra hlt
          have h0 : s'.coeff j = 0 := HahnSeries.coeff_eq_zero_of_lt_order (lt_of_not_ge hlt)
          rw [h0] at hne
          exact hne (by simp)
        omega
      · intro m
        refine (Set.finite_Icc (m - |C| - 1) (m + |C| + (M : ℤ) + 1)).subset ?_
        intro j hj
        obtain ⟨k, hkM, heq⟩ := hdeg j m hj
        have hC1 : -|C| ≤ C := neg_abs_le C
        have hC2 : C ≤ |C| := le_abs_self C
        constructor <;> omega
    | add w₁ w₂ ih₁ ih₂ =>
      obtain ⟨s₁, hs₁, ⟨K₁, hK₁⟩, hf₁⟩ := ih₁
      obtain ⟨s₂, hs₂, ⟨K₂, hK₂⟩, hf₂⟩ := ih₂
      refine ⟨s₁ + s₂, ?_, ⟨min K₁ K₂, fun j m hm => ?_⟩, fun m => ?_⟩
      · rw [map_add]
        have hadd := centerInverseLambdaExpansion_add_smul F _ _ s₁ s₂ (1 : ℂ) hs₁ hs₂
        simpa using hadd
      · rw [HahnSeries.coeff_add]
        have hca : (s₁.coeff j + s₂.coeff j).coeff m = (s₁.coeff j).coeff m + (s₂.coeff j).coeff m :=
          rfl
        rw [hca,
          hK₁ j m (lt_of_lt_of_le hm (min_le_left _ _)),
          hK₂ j m (lt_of_lt_of_le hm (min_le_right _ _)), add_zero]
      · refine ((hf₁ m).union (hf₂ m)).subset ?_
        intro j hj
        change ((s₁ + s₂).coeff j).coeff m ≠ 0 at hj
        rw [HahnSeries.coeff_add] at hj
        have hca : (s₁.coeff j + s₂.coeff j).coeff m = (s₁.coeff j).coeff m + (s₂.coeff j).coeff m :=
          rfl
        rw [hca] at hj
        by_contra hnot
        simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hnot
        rw [hnot.1, hnot.2, add_zero] at hj
        exact hj rfl
  obtain ⟨s', hs', ⟨K, hK⟩, hfin⟩ := hmain u
  rw [hu] at hs'
  have hss' : s = s' := centerInverseLambdaExpansion_unique F v s s' hs hs'
  rw [hss']
  refine ⟨⟨K, fun a k hk => hK (-a) k hk⟩, fun k => ?_⟩
  exact (hfin k).preimage (fun a₁ _ a₂ _ h => neg_injective h)

/-- Every smooth projective complex variety has a finite complex basis of its cohomology ring
and a uniform upper bound on its nonzero cohomological degrees. -/
theorem bigJFixed_cohomology_degree_bound (F : SmoothProjectiveComplexVariety) :
    ∃ (N : ℕ) (_ : Module.Basis (Fin N) ℂ (QRR.CohomologyRing F)) (M : ℕ),
      ∀ (h : QRR.CohomologyRing F) (k : ℕ), M < k → h k = 0 := by
  classical
  obtain ⟨N, b, deg, hdeg⟩ := exists_homogeneous_basis_ordinaryCohomologyRing F
  refine ⟨N, b, Finset.univ.sup deg, fun h k hk => ?_⟩
  have hrepr : h = ∑ r : Fin N, (b.repr h r) • b r := (b.sum_repr h).symm
  rw [hrepr, DFinsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun r _ => ?_
  rw [DFinsupp.smul_apply]
  obtain ⟨x, hx⟩ := hdeg r
  rw [hx]
  have hle : deg r ≤ Finset.univ.sup deg := Finset.le_sup (f := deg) (Finset.mem_univ r)
  have hne : deg r ≠ k := by omega
  rw [DirectSum.of_eq_of_ne _ _ _ hne.symm, smul_zero]

/-- On a trivial-action space, the localized loop parameter `z` has inverse-lambda expansion equal
to the constant series with value `T 1` in degree `0`. -/
theorem bigJFixed_expansion_localizedZ (F : Type) [TopologicalSpace F] :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    CenterInverseLambdaExpansion F (localizedZ F)
      (HahnSeries.single 0 (LaurentPolynomial.T 1)) := by
  let : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  let : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  have h1 : CenterInverseLambdaExpansion F 1
      (HahnSeries.single 0 (1 : LaurentPolynomial (OrdinaryCohomologyRing F ℂ))) := by
    have hm := centerInverseLambdaExpansion_monomial F (1 : OrdinaryCohomologyRing F ℂ) 0
    simpa [map_one] using hm
  have hmul := centerInverseLambdaExpansion_laurent_mul F
    (LaurentPolynomial.T (1 : ℤ) : LaurentPolynomial (OrdinaryCohomologyRing F ℂ))
    (1 : LocalizedBorelLoopCohomology F ℂ)
    (HahnSeries.single 0 (1 : LaurentPolynomial (OrdinaryCohomologyRing F ℂ)))
    (HahnSeries.single 0 (LaurentPolynomial.T (1 : ℤ)))
    (fun n => by
      by_cases hn : n = 0
      · subst hn; simp
      · simp [hn]) h1
  have hz : fixedDivisorBorelLaurentEvaluation F (LaurentPolynomial.T (1 : ℤ)) = localizedZ F := by
    have hspec := (fixedDivisorBorelLaurentEvaluation_spec F).2.2 1
    rw [pow_one, Nat.cast_one] at hspec
    rw [localizedZ_def]
    exact hspec
  simpa [hz, mul_one] using hmul

end HodgeAtoms
