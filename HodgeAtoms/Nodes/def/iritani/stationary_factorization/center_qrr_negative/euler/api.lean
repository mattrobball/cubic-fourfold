module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».inverse_equivariant_euler_index.euler_class
import all HodgeAtoms.Nodes.«def».inverse_equivariant_euler_index.euler_class
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.twist_data_public.energy
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.euler_twist
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.euler_twist.api
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.center_qrr_negative.rank
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.center_qrr_negative.classes
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.center_qrr_negative.singleton
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.center_qrr_negative.product
import Mathlib.Tactic

public section
open CategoryTheory AlgebraicGeometry AlgebraicTopology TauCeti.AlgebraicGeometry
open scoped Classical DirectSum LaurentPolynomial
namespace HodgeAtoms.QRR

/-- After removing its rank and weight monomial, the graded Euler class
is the inverse QRR twisting polynomial evaluated at the inverse variable. -/
theorem normalized_graded_euler (F : SmoothProjectiveComplexVariety)
    {W : Finset ℤ} (hW : 0 ∉ W) (V : W → FiniteLocallyFreeSheaf F.scheme) :
    let tc := twistCohomologyClass F hW V (-1)
    gradedBundleEquivariantEulerClass F W V *
      AddMonoidAlgebra.map (algebraMap ℂ (CohomologyRing F)).toAddMonoidHom
        (∏ a : W, equivariantEulerFactor a (-(bundleRank F (V a) : ℤ))) =
      ∑ j ∈ Finset.range (tc.natDegree+1), AddMonoidAlgebra.single (-(j : ℤ)) (tc.coeff j) := by
  intro tc
  let ev : Polynomial (CohomologyRing F) →+* LaurentPolynomial (CohomologyRing F) :=
    Polynomial.eval₂RingHom' LaurentPolynomial.C (LaurentPolynomial.T (-1))
      (fun a => (LaurentPolynomial.commute_T _ _).symm)
  have hev (i : ℕ) (x : CohomologyRing F) :
      ev (Polynomial.monomial i x) = AddMonoidAlgebra.single (-(i : ℤ)) x := by
    dsimp only [ev]
    rw [Polynomial.eval₂RingHom'_apply, Polynomial.eval₂_monomial, LaurentPolynomial.T_pow,
      mul_neg_one, LaurentPolynomial.single_eq_C_mul_T]
  have ht : ev tc = ∑ j ∈ Finset.range (tc.natDegree+1),
      AddMonoidAlgebra.single (-(j : ℤ)) (tc.coeff j) := by
    conv_lhs => rw [tc.as_sum_range, map_sum]
    exact Finset.sum_congr rfl fun i _ => hev i _
  rw [← ht]
  let l := (Finset.univ : Finset W).sort (· ≤ ·)
  let r (a : W) := (V a).rank (genericPoint F.scheme)
  let c (a : W) (i : ℕ) : CohomologyRing F := DirectSum.of (cohomologyPart F) (2*i)
    ((algebraicBundleSingularChernCharacter F.over (r a)
      ⟨V a, isConstantRank_rank_genericPoint (V a)⟩ ℂ).1 i)
  let Y (a : W) : LaurentPolynomial (CohomologyRing F) :=
    ∑ i ∈ Finset.range (r a + 1), LaurentPolynomial.C (((a : ℤ) : ℂ)^(r a-i) • c a i) *
      LaurentPolynomial.T ((r a-i : ℕ) : ℤ)
  let R (a : W) := equivariantEulerFactor a (-(bundleRank F (V a) : ℤ))
  have hne (a : W) : (a : ℤ) ≠ 0 := fun h => hW (h ▸ a.2)
  let P (a : W) := twistCohomologyClass F (W := {(a : ℤ)})
    (by simp [Ne.symm (hne a)]) (fun _ => V a) (-1)
  have hp : tc = (l.map P).prod := twistCohomologyClass_neg_product F hW V
  have hr : (l.map R).prod = ∏ a, R a := by
    dsimp only [l]
    rw [← List.prod_toFinset R (Finset.sort_nodup _ _), Finset.sort_toFinset]
  change (l.map Y).prod * AddMonoidAlgebra.map _ (∏ a, R a) = ev tc
  rw [hp, ← hr]
  apply normalized_factor_product
  intro a
  have hrank : bundleRank F (V a) = r a := by
    rw [bundleRank_def]
    exact ((FiniteLocallyFreeSheaf.isConstantRank_iff (V a) _).mp
      (exists_isConstantRank F (V a)).choose_spec (genericPoint F.scheme)).symm
  have hc (i : ℕ) (hi : r a < i) : c a i = 0 := by
    obtain ⟨f,hf,_⟩ := bundle_chern_evaluation F (V a)
    exact (hf i).trans ((congrArg f (TauCeti.coeff_chernSeries_of_lt _ hi)).trans (map_zero f))
  dsimp only [R]
  rw [hrank]
  exact normalized_single_factor a (hne a) (r a) (c a) (P a)
    (twistCohomologyClass_singleton_coeff F a (hne a) (V a)) hc ev hev

end HodgeAtoms.QRR
