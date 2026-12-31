module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.restricts_to_twisted_cone
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.bigJFixedExpansionStages.expansion_support
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.jump_stage
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.diagonal
public import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity.pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.remove_moving
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.singular_cohomology_gring

public section
set_option cleanup.letToHave false
open scoped TensorProduct
open AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms
open QRR

/-- Once the moving moments at infinity are known, they determine every
coefficient of the restricted expansion, including its nonnegative input. -/
theorem bigJFixed_stage_restriction
    {Γ J : Type} [AddCommMonoid Γ] [LinearOrder J]
    (ω : Γ → ℝ) (degx : J → ℤ) (pos : J → ℕ)
    (hω : ∀ n : ℕ, {d : Γ | ω d < (n : ℝ)}.Finite)
    (hpos : ∀ n : ℕ, {j : J | pos j ≤ n}.Finite)
    {Y : Type} [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    (F : SmoothProjectiveComplexVariety) (i : C(ComplexPoint F.over, Y)) :
    letI : MulAction ℂˣ (ComplexPoint F.over) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint F.over))
    letI : ContinuousSMul ℂˣ (ComplexPoint F.over) :=
      trivialTorusAction_continuousSMul (ComplexPoint F.over)
    let H := CohomologyRing F
    let E := borelTrivialActionPolynomialEquiv (ComplexPoint F.over) (fun _ _ => rfl)
    ∀ (hi : ∀ t : ℂˣ, ∀ x, i (t • x) = t • i x)
      (fam : Γ → (J →₀ ℕ) → LocalizedBorelLoopCohomology Y ℂ)
      (a : Γ → (J →₀ ℕ) → ℤ → BorelCohomologyRing Y ℂ)
      (e : Γ → (J →₀ ℕ) → LaurentSeries (LaurentPolynomial H))
      (f : ∀ n, EulerLoopStage ω degx pos H n),
      (∀ d m, BorelLoopExpansionAtInfinity Y ℂ (fam d m) (a d m)) →
      (∀ d m, CenterInverseLambdaExpansion (ComplexPoint F.over)
        (localizedBorelPullback i hi (fam d m)) (e d m)) →
      HasInverseLambdaStageCoefficients (H := H) ω degx pos e f →
      ∀ (n : ℕ) (moving : ℤ → EulerStage ω degx pos n ⊗[ℂ] H),
        let g (k : ℤ) := (LinearMap.mulRight ℂ
          (laurentToEulerStage ω degx pos n (LaurentPolynomial.T k))).rTensor H (moving k)
        let A (k : ℤ) := ∑ᶠ (p : Γ × (J →₀ ℕ)) (l : ℤ),
          (eulerStageMonomial ω degx pos n p.1 p.2 *
            laurentToEulerStage ω degx pos n (LaurentPolynomial.T l)) ⊗ₜ[ℂ]
            (Polynomial.toLaurent (E.symm
              (borelCohomologyRingPullback (R := ℂ) i hi (a p.1 p.2 k)))).coeff l
        (∃ (s : Finset ℕ) (c : ℕ → ℂ), ∀ k : ℤ,
          g k = ∑ j ∈ s, c j • g (k - (j + 1 : ℤ))) →
        (∃ L : ℤ, ∀ k < L, A k = moving k) →
        ∀ k, eulerLoopCoeff ω degx pos H n k (f n) = A k - moving k := by
  let : MulAction ℂˣ (ComplexPoint F.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint F.over))
  let : ContinuousSMul ℂˣ (ComplexPoint F.over) :=
    trivialTorusAction_continuousSMul (ComplexPoint F.over)
  intro H E hi fam a e f ha he hf n moving g A hm ht
  refine bigJFixed_remove_moving (H := H) ω degx pos n (f n) A moving ?_ hm ht
  let b (d : Γ) (m : J →₀ ℕ) (k : ℤ) :=
    borelCohomologyRingPullback (R := ℂ) i hi (a d m k)
  let u (d : Γ) (m : J →₀ ℕ) (k l : ℤ) :=
    (Polynomial.toLaurent (E.symm (b d m k))).coeff l
  obtain ⟨_, _, M, hM⟩ := bigJFixed_cohomology_degree_bound F
  refine bigJFixed_jump_stage (H := H) ω degx pos hω hpos e f hf u ?_ ?_ ?_ n
  · intro d m k
    exact (Polynomial.toLaurent (E.symm (b d m k))).coeff.support.finite_toSet.subset
      (fun _ h => Finsupp.mem_support_iff.mpr h)
  · exact fun d m =>
      (bigJFixed_expansion_support (ComplexPoint F.over) M hM _ (e d m) (he d m)).2
  · intro d m
    exact bigJFixed_diagonal (ComplexPoint F.over) _ (b d m) (e d m)
      (borelLoopExpansionAtInfinity_pullback (ComplexPoint F.over) (fun _ _ => rfl)
        i hi _ _ (ha d m)) (he d m)

end HodgeAtoms
