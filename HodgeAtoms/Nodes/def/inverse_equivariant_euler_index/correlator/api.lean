module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».inverse_equivariant_euler_index.correlator
import all HodgeAtoms.Nodes.«def».inverse_equivariant_euler_index.correlator
import HodgeAtoms.Nodes.«def».qrr_twisted_correlator.api
public import HodgeAtoms.Nodes.«def».inverse_equivariant_euler_index.rank_factor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid_public.effectiveNumericalCurveClasses

public section

open CategoryTheory AlgebraicGeometry AlgebraicTopology TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped LaurentPolynomial

namespace HodgeAtoms

/-- The inverse-Euler-twisted correlator of a numerical class vanishes once the total psi power
is large. -/
theorem inverseEulerTwistedCorrelator_snd_eq_zero_of_large
    (Y : SmoothProjectiveComplexVariety) (W : Finset ℤ) (hW : 0 ∉ W)
    (V : W → FiniteLocallyFreeSheaf Y.scheme) (n : ℕ)
    (d : effectiveNumericalCurveClasses Y.structureMap) :
    ∃ B : ℤ, ∀ b : Fin n → ℕ, B < ∑ i, (b i : ℤ) →
      (inverseEulerTwistedCorrelator Y W hW V n b).2 d = 0 := by
  classical
  obtain ⟨B, hB⟩ := Finset.exists_le
    ((representedStableMapHomologyClasses_finite Y d).toFinset.image
      fun β => Stack.gwVirtualDimension Y n β)
  refine ⟨B, fun b hb => ?_⟩
  unfold inverseEulerTwistedCorrelator
  dsimp only
  refine Finset.sum_eq_zero fun β hβ => ?_
  refine MultilinearMap.ext fun a => ?_
  have h0 := qrrTwistedCorrelator_fst_eq_zero_of_lt_sum Y hW V n b β a
    ((hB _ (Finset.mem_image_of_mem _ hβ)).trans_lt hb)
  simp [h0]

/-- Unfolding equation for the numerical-class component of `inverseEulerTwistedCorrelator`:
it is the finite sum over the represented stable-map homology classes of the fixed-class
correlator `e_T(Rπ_* f^* V)⁻¹`, written as the rank factor
`∏_α (α λ)^{-R_α}` in `ℂ[λ,λ⁻¹]` times the `λ^{-j}`-twisted correlator `c_j(Rπ_* f^* V)`. -/
theorem inverseEulerTwistedCorrelator_snd
    (Y : SmoothProjectiveComplexVariety) (W : Finset ℤ) (hW : 0 ∉ W)
    (V : W → FiniteLocallyFreeSheaf Y.scheme) (n : ℕ) (b : Fin n → ℕ)
    (d : effectiveNumericalCurveClasses Y.structureMap)
    (a : Fin n → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) :
    (inverseEulerTwistedCorrelator Y W hW V n b).2 d a =
      ∑ β ∈ (representedStableMapHomologyClasses_finite Y d).toFinset,
        ((LinearMap.mulLeft ℂ
            (AddMonoidAlgebra.map (algebraMap ℚ ℂ).toAddMonoidHom
              (inverseEulerRankFactor β W V) : ℂ[T;T⁻¹])).comp
          (Polynomial.aeval (LaurentPolynomial.T (-1) : ℂ[T;T⁻¹])).toLinearMap).compMultilinearMap
            ((qrrTwistedCorrelator Y W hW V n b).1 β) a := by
  classical
  have hmain : (inverseEulerTwistedCorrelator Y W hW V n b).2 d =
      ∑ β ∈ (representedStableMapHomologyClasses_finite Y d).toFinset,
        ((LinearMap.mulLeft ℂ
            (AddMonoidAlgebra.map (algebraMap ℚ ℂ).toAddMonoidHom
              (inverseEulerRankFactor β W V) : ℂ[T;T⁻¹])).comp
          (Polynomial.aeval (LaurentPolynomial.T (-1) : ℂ[T;T⁻¹])).toLinearMap).compMultilinearMap
            ((qrrTwistedCorrelator Y W hW V n b).1 β) := rfl
  rw [hmain]
  have hsumapply : ∀ (s : Finset (AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)))
      (g : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over) →
        MultilinearMap (RingHom.id ℂ)
          (fun _ : Fin n => OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) ℂ[T;T⁻¹]),
      (∑ x ∈ s, g x) a = ∑ x ∈ s, g x a := by
    intro s g
    induction s using Finset.induction_on with
    | empty => rfl
    | insert β s hβ ih =>
        rw [Finset.sum_insert hβ, Finset.sum_insert hβ]
        change (g β) a + ((∑ x ∈ s, g x) a) = (g β) a + ∑ x ∈ s, g x a
        rw [ih]
  exact hsumapply _ _

end HodgeAtoms
