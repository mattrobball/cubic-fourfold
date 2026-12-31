module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.fixed_divisor_discrete_modes
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.fixed_divisor_normalized_laurent_polynomial
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.fixed_divisor_pole_laurent_expansion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.fixed_divisor_shifted_kirwan_germ
import HodgeAtoms.Nodes.def.iritani.fixed_divisor_module_pole_coordinates
import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_module_formal_matching
import HodgeAtoms.Nodes.def.iritani_formal_gaussian_stationary_transform
public import TauCeti.RingTheory.LaurentSeries.LaurentPolynomial
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCohomologyGAlgebra
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.singular_cohomology_gring
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.AffineScheme
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Homology.HomotopyCategory.Shift
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.Topology.Compactness.Paracompact
public import TauCeti.Algebra.Star.Basic
public import TauCeti.Topology.Algebra.ProperAction.Basic
import Mathlib.RingTheory.PowerSeries.Exp

public noncomputable section

open CategoryTheory

namespace HodgeAtoms

set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency false

/-- The paired expansions of one fixed-divisor pole presentation in the
two chambers, including the common ordinary Laurent coefficient family. -/
@[blueprint "fixed_divisor_normalized_expansion_agreement"]
def FixedDivisorNormalizedExpansionAgreement (F : Type) [TopologicalSpace F] :
    let A := LaurentPolynomial (OrdinaryCohomologyRing F ℂ)
    let R : Type := ↥(Subalgebra.center ℂ A)
    Option {d : R // IsNilpotent d} → Polynomial A → (ℕ+ →₀ A) → Prop := by
  let agreement {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M]
      [IsCentralScalar R M] (rat : ℚ →+* R) (z : Rˣ)
      (exceptional : Option {d : R // IsNilpotent d}) (p : ℕ →₀ M) (a : ℕ+ →₀ M) : Prop :=
    let E := TrivSqZeroExt R M
    let incl := TrivSqZeroExt.inlHom R M
    letI : Algebra ℚ E := (incl.comp rat).toAlgebra
    let Z := Units.map incl.toMonoidHom z
    let data := fixedDivisorModulePoleCoordinates (exceptional.map Subtype.val) p a
    let P := fixedDivisorNormalizedLaurentPolynomial (Z : E) data.1 data.2
    let modes := fixedDivisorDiscreteModes Z data.1 data.2
    let atInfinity := LaurentPolynomial.toLaurentSeries (LaurentPolynomial.invert P)
    ∃ Q : ℤ →₀ M,
      (∀ i, P.coeff i = TrivSqZeroExt.inr (Q i)) ∧
      (∀ n : ℤ, let germ := fixedDivisorShiftedKirwanGerm Z data.1 data.2 n
        (∀ j : ℤ, j < 0 → germ.coeff j = 0) ∧ germ.coeff 0 = modes.coeff n) ∧
      modes = HahnSeries.ofPowerSeries ℤ E (PowerSeries.rescale (↑(Z⁻¹) : E) (PowerSeries.exp E)) *
        LaurentPolynomial.toLaurentSeries P ∧
      match exceptional with
      | none => iritaniFormalGaussianStationaryTransform Z none (fixedDivisorPoleLaurentExpansion (-1) Z 0 data.1 data.2) =
          -Polynomial.C atInfinity
      | some d =>
        let D : {b : E // IsNilpotent b} := ⟨incl d.val, d.property.map incl⟩
        let exponent := Polynomial.C (algebraMap E (LaurentSeries E) (D.val * (↑(Z⁻¹) : E))) * Polynomial.X
        iritaniFormalGaussianStationaryTransform Z (some D) (fixedDivisorPoleLaurentExpansion 1 Z (-D.val) data.1 data.2) =
          IsNilpotent.exp exponent * Polynomial.C atInfinity
  let A := LaurentPolynomial (OrdinaryCohomologyRing F ℂ)
  let R : Type := ↥(Subalgebra.center ℂ A)
  let scalar : R →+* A := (Subalgebra.center ℂ A).val.toRingHom
  letI left : Module R A := Module.compHom A scalar
  letI right : Module Rᵐᵒᵖ A := Module.compHom A (scalar.comp (RingEquiv.toOpposite R).symm.toRingHom)
  letI symmetric : @IsCentralScalar R A left.toSMul right.toSMul := ⟨fun _ _ => rfl⟩
  let centralPower (i : ℤ) : R := ⟨LaurentPolynomial.T i,
    Subalgebra.mem_center_iff.mpr fun b => (LaurentPolynomial.commute_T i b).eq.symm⟩
  let z : Rˣ := ⟨centralPower 1, centralPower (-1),
    Subtype.ext (by change (LaurentPolynomial.T 1 : A) * LaurentPolynomial.T (-1) = 1; rw [← LaurentPolynomial.T_add]; norm_num),
    Subtype.ext (by change (LaurentPolynomial.T (-1) : A) * LaurentPolynomial.T 1 = 1; rw [← LaurentPolynomial.T_add]; norm_num)⟩
  exact fun exceptional p a =>
    @agreement R A _ _ left right symmetric ((algebraMap ℂ R).comp (algebraMap ℚ ℂ))
      z exceptional (AddMonoidAlgebra.coeff p) a

/-- The formal module matching gives the normalized agreement for every presentation. -/
theorem fixedDivisorNormalizedExpansionAgreement_of_module (F : Type) [TopologicalSpace F]
    (exceptional : Option {d : ↥(Subalgebra.center ℂ (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))) // IsNilpotent d})
    (p : Polynomial (LaurentPolynomial (OrdinaryCohomologyRing F ℂ)))
    (a : ℕ+ →₀ LaurentPolynomial (OrdinaryCohomologyRing F ℂ)) :
    FixedDivisorNormalizedExpansionAgreement F exceptional p a := by
  let A := LaurentPolynomial (OrdinaryCohomologyRing F ℂ)
  let R : Type := ↥(Subalgebra.center ℂ A)
  let scalar : R →+* A := (Subalgebra.center ℂ A).val.toRingHom
  letI : Module R A := Module.compHom A scalar
  letI : Module Rᵐᵒᵖ A := Module.compHom A (scalar.comp (RingEquiv.toOpposite R).symm.toRingHom)
  letI : IsCentralScalar R A := ⟨fun _ _ => rfl⟩
  let E := TrivSqZeroExt R A
  let ringE : CommRing E := TrivSqZeroExt.commRing
  letI : CommRing E := ringE
  letI : CommSemiring E := ringE.toCommSemiring
  letI : Ring E := ringE.toRing
  letI : Semiring E := ringE.toSemiring
  letI : Monoid E := ringE.toMonoid
  let incl : R →+* E := TrivSqZeroExt.inlHom R A
  letI : Algebra ℚ E := (incl.comp ((algebraMap ℂ R).comp (algebraMap ℚ ℂ))).toAlgebra
  let centralPower (i : ℤ) : R := ⟨LaurentPolynomial.T i,
    Subalgebra.mem_center_iff.mpr fun b => (LaurentPolynomial.commute_T i b).eq.symm⟩
  let z : Rˣ := ⟨centralPower 1, centralPower (-1),
    Subtype.ext (by change (LaurentPolynomial.T 1 : A) * LaurentPolynomial.T (-1) = 1; rw [← LaurentPolynomial.T_add]; norm_num),
    Subtype.ext (by change (LaurentPolynomial.T (-1) : A) * LaurentPolynomial.T 1 = 1; rw [← LaurentPolynomial.T_add]; norm_num)⟩
  let Z := Units.map incl.toMonoidHom z
  let data := fixedDivisorModulePoleCoordinates (exceptional.map Subtype.val) (AddMonoidAlgebra.coeff p) a
  let P := fixedDivisorNormalizedLaurentPolynomial (Z : E) data.1 data.2
  have matching := fixedDivisorModuleFormalMatching (R := R) (M := A) z exceptional (AddMonoidAlgebra.coeff p) a
  unfold FixedDivisorNormalizedExpansionAgreement
  dsimp only
  refine ⟨Finsupp.mapRange TrivSqZeroExt.snd (by rfl) P.coeff, ?_, matching.2⟩
  intro i
  apply TrivSqZeroExt.ext
  · simpa only [TrivSqZeroExt.fst_inr] using matching.1 i
  · simp only [TrivSqZeroExt.snd_inr, Finsupp.mapRange_apply]
    rfl

end HodgeAtoms
