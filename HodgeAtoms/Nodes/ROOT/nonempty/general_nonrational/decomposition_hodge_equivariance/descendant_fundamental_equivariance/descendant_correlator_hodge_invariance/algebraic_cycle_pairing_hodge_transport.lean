module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.twist_invarianceChild3
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.rational_hodge_structure
public import Mathlib.CategoryTheory.Groupoid.Discrete
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.RingTheory.GradedAlgebra.TensorProduct
public import Mathlib.RingTheory.HopfAlgebra.TensorProduct
public import TauCeti.Algebra.TensorProduct.BaseChange
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.rational_hodge_structure.transport

@[expose] public section

open AlgebraicGeometry AlgebraicTopology AlgebraicTopology.Singular CategoryTheory
open scoped CategoryTheory
open scoped TensorProduct

namespace HodgeAtoms

/-- The canonical Betti Hodge structure of `Y` transports to total rational singular
cohomology along the direct sum of the degreewise cochain-model comparisons. -/
@[blueprint "algebraic_cycle_pairing_hodge_transport"]
theorem algebraicCyclePairingHodgeTransport
    (Y : SmoothProjectiveComplexVariety) :
    let TY := Y.analytification
    let H := OrdinaryCohomologyRing (ComplexPoint Y.over) ℚ
    let comp :
        (DirectSum ℕ fun d => (Cohomology ℚ TY d : Type)) ≃ₗ[ℚ] H :=
      DirectSum.congrLinearEquiv fun d => (cochainModelComparison ℚ TY d).toLinearEquiv
    let compC := LinearEquiv.baseChange ℚ ℂ _ _ comp
    letI : FiniteDimensional ℚ H :=
      letI : FiniteDimensional ℚ (DirectSum ℕ fun d => (Cohomology ℚ TY d : Type)) :=
        ((geometricHodgeFacts).1 Y.over).1
      comp.finiteDimensional
    ∃ D : RationalHodgeStructure H,
      D.piece = (fun pq =>
        ((canonicalRationalHodgeStructure Y.over).piece pq).map compC.toLinearMap) := by
  intro TY H comp compC
  letI : FiniteDimensional ℚ (DirectSum ℕ fun d => (Cohomology ℚ TY d : Type)) :=
    ((geometricHodgeFacts).1 Y.over).1
  letI : FiniteDimensional ℚ H := comp.finiteDimensional
  obtain ⟨D, hD⟩ := exists_rationalHodgeStructure_transport comp.symm
    (canonicalRationalHodgeStructure Y.over)
  exact ⟨D, funext (by simpa only [LinearEquiv.symm_symm] using hD)⟩

end HodgeAtoms
