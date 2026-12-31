module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.fixed_divisor_discrete_modes
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.cup_power.singular_cohomology_gring
public import HodgeAtoms.Nodes.def.iritani.borel_trivial_action_localized_equiv
import HodgeAtoms.Nodes.def.iritani.fixed_divisor_module_pole_coordinates
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCohomologyGAlgebra
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.AffineScheme
public import Mathlib.Algebra.Homology.HomotopyCategory.Shift
public import Mathlib.Algebra.MvPolynomial.Nilpotent
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
public import Mathlib.RingTheory.MvPolynomial
public import Mathlib.RingTheory.Smooth.StandardSmooth
public import Mathlib.Topology.Algebra.Group.Units
public import Mathlib.Topology.Compactness.Paracompact
public import TauCeti.GroupTheory.Finiteness
public import TauCeti.Topology.Algebra.ProperAction.Basic

public noncomputable section

namespace HodgeAtoms

set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency false

/-- The mode in the ordinary Laurent cohomology of the divisor, obtained
from the signed pole coordinates by projecting the existing discrete transform. -/
@[blueprint "fixed_divisor_ordinary_discrete_mode"]
def fixedDivisorOrdinaryDiscreteMode (F : Type) [TopologicalSpace F] :
    let A := LaurentPolynomial (OrdinaryCohomologyRing F ℂ)
    Option (Subalgebra.center ℂ A) → Polynomial A → (ℕ+ →₀ A) → ℤ → A := by
  let mode {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] [Module Rᵐᵒᵖ M]
      [IsCentralScalar R M] (rat : ℚ →+* R) (z : Rˣ) (exceptional : Option R)
      (p : ℕ →₀ M) (a : ℕ+ →₀ M) (n : ℤ) : M :=
    let E := TrivSqZeroExt R M
    let incl := TrivSqZeroExt.inlHom R M
    letI : Algebra ℚ E := (incl.comp rat).toAlgebra
    let Z := Units.map incl.toMonoidHom z
    let data := fixedDivisorModulePoleCoordinates exceptional p a
    ((fixedDivisorDiscreteModes Z data.1 data.2).coeff n).snd
  let A := LaurentPolynomial (OrdinaryCohomologyRing F ℂ)
  let R : Type := ↥(Subalgebra.center ℂ A)
  let scalar : R →+* A := (Subalgebra.center ℂ A).val.toRingHom
  letI left : Module R A := Module.compHom A scalar
  letI right : Module Rᵐᵒᵖ A := Module.compHom A (scalar.comp (RingEquiv.toOpposite R).symm.toRingHom)
  letI symmetric : @IsCentralScalar R A left.toSMul right.toSMul := ⟨fun _ _ => rfl⟩
  let power (i : ℤ) : R := ⟨LaurentPolynomial.T i,
    Subalgebra.mem_center_iff.mpr fun b => (LaurentPolynomial.commute_T i b).eq.symm⟩
  let z : Rˣ := ⟨power 1, power (-1),
    Subtype.ext (by change (LaurentPolynomial.T 1 : A) * LaurentPolynomial.T (-1) = 1; rw [← LaurentPolynomial.T_add]; norm_num),
    Subtype.ext (by change (LaurentPolynomial.T (-1) : A) * LaurentPolynomial.T 1 = 1; rw [← LaurentPolynomial.T_add]; norm_num)⟩
  exact fun exceptional p a n => @mode R A _ _ left right symmetric
    ((algebraMap ℂ R).comp (algebraMap ℚ ℂ)) z exceptional (AddMonoidAlgebra.coeff p) a n

end HodgeAtoms
