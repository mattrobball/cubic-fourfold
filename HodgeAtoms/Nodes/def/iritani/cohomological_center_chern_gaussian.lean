module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».iritani.center_gaussian_chern_evaluation
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.cup_power.singular_cohomology_gring
public import TauCeti.Algebra.Polynomial.Laurent.Basic
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCohomologyGAlgebra
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.AffineScheme
public import Mathlib.Algebra.Homology.HomotopyCategory.Shift
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.Order.SuccPred.Fin
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
public import Mathlib.Topology.Algebra.Group.Units
public import Mathlib.Topology.Algebra.ProperAction.Basic
public import TauCeti.GroupTheory.Finiteness
public import Mathlib.RingTheory.LaurentSeries

public noncomputable section

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false

/-- Let the central Chern classes and the loop parameter act on every
cohomology coefficient of the input, with its original parity. -/
@[blueprint "cohomological_center_chern_gaussian"]
def cohomologicalCenterChernGaussian (F : Type) [TopologicalSpace F]
    (r : ℕ) (hr : 2 ≤ r) (j : Fin (r - 1)) :
    let A := LaurentPolynomial (OrdinaryCohomologyRing F ℂ)
    (Fin r → Subalgebra.center ℂ A) → LaurentSeries A → LaurentSeries A := by
  let applyToModule {R M : Type} [CommRing R] [AddCommGroup M]
      [Module R M] [Module Rᵐᵒᵖ M] [IsCentralScalar R M]
      (scalar : ℂ →+* R) (z : Rˣ) (ch : Fin r → R) (f : LaurentSeries M) : LaurentSeries M :=
    let E := TrivSqZeroExt R M
    let incl := TrivSqZeroExt.inlHom R M
    letI : Algebra ℂ E := (incl.comp scalar).toAlgebra
    letI : Algebra ℚ E := ((algebraMap ℂ E).comp (algebraMap ℚ ℂ)).toAlgebra
    letI : IsScalarTower ℚ ℂ E := IsScalarTower.of_algebraMap_eq' rfl
    (centerGaussianChernEvaluation r hr j (Units.map incl.toMonoidHom z) (incl ∘ ch)
      (f.map (TrivSqZeroExt.inrHom R M))).map (TrivSqZeroExt.sndHom R M)
  let A := LaurentPolynomial (OrdinaryCohomologyRing F ℂ)
  let R : Type := ↥(Subalgebra.center ℂ A)
  let scalar : R →+* A := (Subalgebra.center ℂ A).val.toRingHom
  letI left : Module R A := Module.compHom A scalar
  letI right : Module Rᵐᵒᵖ A := Module.compHom A (scalar.comp (RingEquiv.toOpposite R).symm.toRingHom)
  letI symmetric : @IsCentralScalar R A left.toSMul right.toSMul := ⟨fun _ _ => rfl⟩
  let u : Aˣ := LaurentPolynomial.genericUnit (OrdinaryCohomologyRing F ℂ)
  let z : Rˣ :=
    ⟨⟨(u : A), Subalgebra.mem_center_iff.mpr fun b => by
        rw [LaurentPolynomial.genericUnit_val]
        exact (LaurentPolynomial.commute_T 1 b).eq.symm⟩,
     ⟨(↑u⁻¹ : A), Subalgebra.mem_center_iff.mpr fun b => by
        rw [LaurentPolynomial.genericUnit_inv]
        exact (LaurentPolynomial.commute_T (-1) b).eq.symm⟩,
     Subtype.ext u.val_inv, Subtype.ext u.inv_val⟩
  exact @applyToModule R A _ _ left right symmetric (algebraMap ℂ R) z

end HodgeAtoms
