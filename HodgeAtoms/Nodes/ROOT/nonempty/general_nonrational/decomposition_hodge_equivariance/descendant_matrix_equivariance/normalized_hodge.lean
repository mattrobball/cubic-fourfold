module

public import HodgeAtoms.Nodes.«def».iritani.descendant_matrix_evaluation
public import HodgeAtoms.Nodes.«def».iritani.loop_bulk_substitution
public import Mathlib.Data.Matrix.Basic
import HodgeAtoms.Nodes.«def».iritani.descendant_matrix_evaluation.api
import HodgeAtoms.Nodes.«def».iritani.descendant_coefficient_family.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_matrix_equivariance.linear_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_matrix_equivariance.hodge_conj

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.birkhoff_equivariance.loop_coefficients
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.api
import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.coefficients
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.coefficient_equivariance.betti_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.smooth_projective_betti_hodge_structure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.complex_point_action_hom
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_operator.restricted_product.complex_betti_transport_public.complexBettiToTauCeti

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_matrix_equivariance.normalized_conjugation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_matrix_equivariance.input_invariant

public section
open AlgebraicTopology
open scoped DirectSum TensorProduct
open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical

namespace HodgeAtoms

set_option quotPrecheck false

local notation "𝒮(" p "," e "," A ")" => TauCeti.NovikovSeries
  (TauCeti.SuperMvPowerSeries p (AlgHom.id A A)) _ e

/-- A descendant block evaluated at an equivariant parameter transforms by
conjugation, including after removal of its invertible constant matrix. -/
theorem isDescendantMatrixEvaluation_normalized_hodge
    {J K Λ : Type} [Fintype J] [Fintype K] [LinearOrder K] [AddCommGroup Λ]
    (Y : SmoothProjectiveComplexVariety)
    (b : Module.Basis J ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (degree : K → ℤ) (p : K → ZMod 2) (hp : ∀ i, Odd (degree i) ↔ p i = 1)
    (D : AddSubmonoid Λ) (e : D →+ ℝ)
    (hpos : ∀ d, d ≠ 0 → 0 < e d) (hfin : ∀ C : ℝ, {d | e d < C}.Finite)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → Λ × ℤ)
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    (U : Matrix K K ℂ) (hU : ∀ i j, U i j ≠ 0 → p i = p j)
    (u : J → 𝒮(p,e,LaurentSeries ℂ))
    (M : Matrix J J (𝒮(p,e,LaurentSeries (LaurentPolynomial ℂ))))
    (hM : IsDescendantMatrixEvaluation Y b degree p D e exponent character u M)
    (W : Matrix J J ℂ) (hW : IsUnit W) :
    let H : Type := ⨁ r : ℕ, (Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) r : Type)
    letI : FiniteDimensional ℚ H := (TwistInvariance.componentwiseBettiHodgeFacts Y.over).1
    let Hdg : RationalHodgeStructure H := TwistInvariance.smoothProjectiveBettiHodgeStructure Y.over
    let E := eulerBettiComparison Y
    let c := complexBettiToTauCeti (TopCat.of (ComplexPoint Y.over))
    ∀ pt, let g : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ := (c.symm.trans ((E.symm.trans
      (hodgeGroupComplexPointActionHom H Hdg pt)).trans E)).trans c
    let V := OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ
    let lin : K → 𝒮(p,e,LaurentSeries ℂ) := fun i => ∑ j, loopConstS p e (U i j) *
      TauCeti.NovikovSeries.single 0
        (TauCeti.SuperMvPowerSeries.X p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) j)
    let v (i : J) := ∑ j, loopConstS p e (W i j) * u j
    let R := 𝒮(p,e,LaurentSeries (LaurentPolynomial ℂ))
    let origin (a : R) : R := TauCeti.NovikovSeries.single 0
      (TauCeti.SuperMvPowerSeries.C p _ ((a.coeff 0).coeff 0))
    let N := Ring.inverse (M.map origin) * M
    let T := W.map (loopConstR p e)
    let Ti := (Ring.inverse W).map (loopConstR p e)
    g 1 = 1 →
    (∀ (n : ℕ) (x : V), (∃ y, x = DirectSum.of _ n y) → ∃ y, g.symm x = DirectSum.of _ n y) →
    (∀ (n : ℕ) (x : V), (∃ y, x = DirectSum.of _ n y) → ∃ y, g x = DirectSum.of _ n y) →
    (∀ j, g (b j) = ∑ i, W i j • b i) →
    (∀ a, NovikovSuperSubstitution p e lin (u a) (v a)) →
    IsUnit (M.map origin) →
    ∀ i j, IsLoopBulkSubstitution p e lin (N i j) ((T * N * Ti) i j) := by
  intro H Hdg E c pt g V lin v R origin N T Ti h1 hd hf hb hu hO i j
  have h' := hM
  rw [isDescendantMatrixEvaluation_iff, isDescendantCoefficientFamily_iff] at h'
  obtain ⟨_, _, hcol⟩ := h'
  have hval := hcol j
  rw [ordinaryFourierSolutionValue_def_rawTerm] at hval
  obtain ⟨B, cor, hin, _⟩ := hval
  obtain ⟨hB, hc⟩ := ordinaryFundamentalSolutionInputs_invariant Y B cor hin pt h1
  let lift : ℂ → R := fun a => TauCeti.NovikovSeries.single 0
    (TauCeti.SuperMvPowerSeries.C p _ (HahnSeries.C (LaurentPolynomial.C a)))
  have hlift : (loopConstR p e : ℂ → R) = lift := funext (loopConstR_apply p e)
  have hconj : IsDescendantMatrixEvaluation Y b degree p D e exponent character v
      (T * M * Ti) := by
    unfold T Ti
    rw [hlift]
    simpa only [v, loopConstS_apply] using
      isDescendantMatrixEvaluation_hodge_conj Y b degree p D e exponent character B cor hin g
        hB hc hd hf W hW hb u M hM
  have hs : ∀ a b, IsLoopBulkSubstitution p e lin (M a b) ((T * M * Ti) a b) := by
    simp only [lin, loopConstS_apply] at hu ⊢
    exact isDescendantMatrixEvaluation_linear_transport Y b degree p hp D e hpos hfin
      exponent character U hU u v M _ hM hconj hu
  have hzero (t : K) : ((lin t).coeff 0).coeff 0 = 0 := by
    unfold lin
    rw [TauCeti.NovikovSeries.coeff_sum, superCoeff_sum]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [loopConstS_apply, TauCeti.NovikovSeries.single_mul_single, zero_add,
      TauCeti.NovikovSeries.coeff_single_same, TauCeti.SuperMvPowerSeries.coeff_C_mul,
      TauCeti.SuperMvPowerSeries.coeff_X_ne, mul_zero]
    exact Ne.symm (Finsupp.single_ne_zero.mpr one_ne_zero)
  have hfix (A : Matrix J J ℂ) : (A.map (loopConstR p e)).map origin = A.map (loopConstR p e) := by
    refine Matrix.ext fun a b => ?_
    simp only [Matrix.map_apply, origin, loopConstR_apply,
      TauCeti.NovikovSeries.coeff_single_same, TauCeti.SuperMvPowerSeries.coeff_zero_C]
  have hi : Ti * T = 1 := by
    unfold Ti T
    rw [← RingHom.mapMatrix_apply (loopConstR p e) W,
      ← RingHom.mapMatrix_apply (loopConstR p e) (Ring.inverse W),
      ← map_mul, Ring.inverse_mul_cancel W hW, map_one]
  exact loopBulkSubstitution_normalized_conjugation p e hpos hfin lin hzero T Ti M
    (hfix W) (hfix _) hi hO hs i j

end HodgeAtoms
