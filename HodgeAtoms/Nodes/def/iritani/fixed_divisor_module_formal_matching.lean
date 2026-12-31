module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_module_pole_coordinates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching
import TauCeti.Algebra.Polynomial.Laurent.Coeff
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.fixed_divisor_discrete_modes
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.fixed_divisor_normalized_laurent_polynomial
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.fixed_divisor_pole_laurent_expansion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.fixed_divisor_shifted_kirwan_germ
public import HodgeAtoms.Nodes.def.iritani_formal_gaussian_stationary_transform
public import TauCeti.RingTheory.LaurentSeries.LaurentPolynomial
public import Mathlib.Algebra.Homology.ComplexShape
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Normed.Group.AddTorsor
public import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.FieldTheory.Galois.Abelian
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import Mathlib.Topology.Compactness.Paracompact
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Topology.Metrizable.CompletelyMetrizable
public import TauCeti.Algebra.Star.Basic
public import TauCeti.Topology.Algebra.ProperAction.Basic
public import Mathlib.RingTheory.PowerSeries.Exp

@[expose] public noncomputable section

namespace HodgeAtoms

/-- The common Laurent polynomial for module-valued geometric pole data has
zero scalar component. Its two expansions are the discrete and stationary values. -/
@[blueprint "fixed_divisor_module_formal_matching"]
theorem fixedDivisorModuleFormalMatching {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [Module Rᵐᵒᵖ M] [IsCentralScalar R M] [Algebra ℚ (TrivSqZeroExt R M)]
    (z : Rˣ) (exceptional : Option {d : R // IsNilpotent d})
    (p : ℕ →₀ M) (a : ℕ+ →₀ M) :
    let E := TrivSqZeroExt R M
    let incl := TrivSqZeroExt.inlHom R M
    let Z := Units.map incl.toMonoidHom z
    let data := fixedDivisorModulePoleCoordinates (exceptional.map Subtype.val) p a
    let P := fixedDivisorNormalizedLaurentPolynomial (Z : E) data.1 data.2
    let modes := fixedDivisorDiscreteModes Z data.1 data.2
    let atZero := LaurentPolynomial.toLaurentSeries P
    let atInfinity := LaurentPolynomial.toLaurentSeries (LaurentPolynomial.invert P)
    (∀ i, (P.coeff i).fst = 0) ∧
    (∀ n : ℤ, let germ := fixedDivisorShiftedKirwanGerm Z data.1 data.2 n
      (∀ j : ℤ, j < 0 → germ.coeff j = 0) ∧ germ.coeff 0 = modes.coeff n) ∧
    modes = HahnSeries.ofPowerSeries ℤ E (PowerSeries.rescale (↑(Z⁻¹) : E) (PowerSeries.exp E)) * atZero ∧
    match exceptional with
    | none => iritaniFormalGaussianStationaryTransform Z none
        (fixedDivisorPoleLaurentExpansion (-1) Z 0 data.1 data.2) = -Polynomial.C atInfinity
    | some d =>
      let D : {b : E // IsNilpotent b} := ⟨incl d.val, d.property.map incl⟩
      let exponent := Polynomial.C (algebraMap E (LaurentSeries E) (D.val * (↑(Z⁻¹) : E))) * Polynomial.X
      iritaniFormalGaussianStationaryTransform Z (some D)
        (fixedDivisorPoleLaurentExpansion 1 Z (-D.val) data.1 data.2) =
        IsNilpotent.exp exponent * Polynomial.C atInfinity := by
  intro E incl Z data P modes atZero atInfinity
  refine ⟨?_, fixedDivisorShiftedGermCoefficients Z data.1 data.2, ?_, ?_⟩
  · -- The normalized polynomial is linear in every polynomial coefficient and residue.
    intro i
    have hp : ∀ n, (data.1.coeff n).fst = 0 :=
      (fixedDivisorModulePoleCoordinates_fst_zero (exceptional.map Subtype.val) p a).1
    have ha : ∀ k, (data.2 k).fst = 0 :=
      (fixedDivisorModulePoleCoordinates_fst_zero (exceptional.map Subtype.val) p a).2
    change ((fixedDivisorNormalizedLaurentPolynomial (Z : E) data.1 data.2).coeff i).fst = 0
    simp only [fixedDivisorNormalizedLaurentPolynomial, Polynomial.sum_def, Finsupp.sum,
      AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sum, Finsupp.add_apply,
      Finsupp.finsetSum_apply, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_sum,
      LaurentPolynomial.coeff_C_mul_T]
    simp [TrivSqZeroExt.fst_mul, hp, ha, apply_ite]
  · exact fixedDivisorDiscreteLaurentFactorization Z data.1 data.2
  · have stationary := fixedDivisorStationaryLaurentFactorization Z data.1 data.2
    cases exceptional with
    | none => exact stationary.1
    | some d => exact stationary.2 ⟨incl d.val, d.property.map incl⟩

end HodgeAtoms
