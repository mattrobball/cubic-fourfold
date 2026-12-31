module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_window

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_restriction_coefficient
public import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_action
public import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex
public import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.coefficients
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_bounds
public import TauCeti.RingTheory.NovikovSeries.Basic
public import TauCeti.RingTheory.SuperMvPowerSeries.Basic
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.Algebra.Polynomial.Laurent

import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_action.api
import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex.api
import HodgeAtoms.Nodes.«def».iritani.finite_slice_restriction_coefficient.api
import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.graded
import Mathlib.Data.Finset.Fold
import TauCeti.Algebra.Polynomial.Laurent.Coeff

public noncomputable section

open scoped BigOperators Classical
open TauCeti

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "Idx(" a "," b "," r ")" => (Σ q, a q) ⊕ (Σ q, Fin (r - 1) × b q)
local notation "𝒮(" p "," e "," A ")" => TauCeti.NovikovSeries
  (TauCeti.SuperMvPowerSeries p (AlgHom.id A A)) _ e



/-- Coefficientwise continuity of matrix multiplication on uniformly lower bounded vectors.
It suffices to approximate on a prescribed finite set of Laurent and curve indices. -/
theorem mulVec_eq_of_finite_approximation {K Wdeg V : Type} [Fintype K] [LinearOrder K]
    [AddCommMonoid Wdeg] [AddCommGroup V] (p : K → ZMod 2) (eW : Wdeg →+ ℝ)
    (heW_pos : ∀ d, d ≠ 0 → 0 < eW d) (heW_fin : ∀ C : ℝ, {d | eW d < C}.Finite)
    (Ψraw : Matrix K K 𝒮(p,eW,LaurentSeries (LaurentPolynomial ℂ)))
    (aVecOf φVecOf : V → K → 𝒮(p,eW,LaurentSeries (LaurentPolynomial ℂ)))
    (haVec_add : ∀ u v, aVecOf (u + v) = aVecOf u + aVecOf v)
    (hφVec_add : ∀ u v, φVecOf (u + v) = φVecOf u + φVecOf v)
    (lo : Wdeg → (K →₀ ℕ) → ℤ) (y : V)
    (h : ∀ (d0 : Wdeg) (m0 : K →₀ ℕ) (Kpair : Finset (Wdeg × ℤ)),
      ∃ y' : V, φVecOf y' = Ψraw.mulVec (aVecOf y') ∧
        (∀ (i : K) (k z : ℤ), ((((φVecOf (y-y') i).coeff d0).coeff m0).coeff k).coeff z = 0) ∧
        (∀ (i : K) (d : Wdeg) (m : K →₀ ℕ) (k : ℤ), Finsupp.degree m ≤ Finsupp.degree m0 →
          (k < lo d m ∨ (d,k) ∈ Kpair) → (((aVecOf (y-y') i).coeff d).coeff m).coeff k = 0)) :
    φVecOf y = Ψraw.mulVec (aVecOf y) := by
  let RW := 𝒮(p,eW,LaurentSeries (LaurentPolynomial ℂ))
  let coefW (a : RW) d m k z := (((a.coeff d).coeff m).coeff k).coeff z
  funext i0
  refine NovikovSeries.ext fun d0 => SuperMvPowerSeries.ext (funext fun m0 =>
    HahnSeries.ext (funext fun k0 => LaurentPolynomial.ext fun z0 => ?_))
  let Ad0 := (finite_add_eq_of_energy heW_pos heW_fin d0).toFinset
  have hAd0 : ∀ q : Wdeg × Wdeg, q ∈ Ad0 ↔ q.1 + q.2 = d0 := fun _ => Set.Finite.mem_toFinset _
  have hloΨ : ∀ (j : K) (d1 : Wdeg) (m1 : K →₀ ℕ),
      ∃ lo : ℤ, ∀ k < lo, (((Ψraw i0 j).coeff d1).coeff m1).coeff k = 0 :=
    fun j d1 m1 => laurentSeries_coeff_low (((Ψraw i0 j).coeff d1).coeff m1)
  choose loΨ hloΨ_spec using hloΨ
  let Kpair : Finset (Wdeg × ℤ) :=
    (Finset.univ : Finset K).biUnion fun j =>
      Ad0.biUnion fun pd =>
        (Finset.HasAntidiagonal.antidiagonal m0).biUnion fun pm =>
          (Finset.Icc (lo pd.2 pm.2) (k0 - loΨ j pd.1 pm.1)).image fun k2 => (pd.2, k2)
  obtain ⟨y', hy'_eq, hφ, ha⟩ := h d0 m0 Kpair
  let err := y - y'
  have hy_eq : y = y' + err := (sub_add_cancel y y').symm.trans (add_comm _ _)
  have herr_φ : coefW (φVecOf err i0) d0 m0 k0 z0 = 0 := hφ i0 k0 z0
  have herr_a : coefW ((Ψraw.mulVec (aVecOf err)) i0) d0 m0 k0 z0 = 0 :=
    mulVec_coeff_zero_of_window p eW Ψraw (aVecOf err) i0 d0 m0 k0 z0 Ad0 hAd0 loΨ hloΨ_spec lo ha
  show coefW (φVecOf y i0) d0 m0 k0 z0 = coefW ((Ψraw.mulVec (aVecOf y)) i0) d0 m0 k0 z0
  have h1 : φVecOf y = φVecOf y' + φVecOf err := by rw [hy_eq, hφVec_add]
  have h2 : Ψraw.mulVec (aVecOf y) = Ψraw.mulVec (aVecOf y') + Ψraw.mulVec (aVecOf err) := by
    rw [hy_eq, haVec_add, Matrix.mulVec_add]
  have hcoef_add : ∀ (x1 x2 : RW), coefW (x1 + x2) d0 m0 k0 z0 =
      coefW x1 d0 m0 k0 z0 + coefW x2 d0 m0 k0 z0 := fun x1 x2 => by
    dsimp only [coefW]
    rw [NovikovSeries.coeff_add, SuperMvPowerSeries.coeff_add,
      HahnSeries.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  rw [h1, h2, Pi.add_apply, Pi.add_apply, hcoef_add, hcoef_add, hy'_eq, herr_φ, herr_a]


end HodgeAtoms
