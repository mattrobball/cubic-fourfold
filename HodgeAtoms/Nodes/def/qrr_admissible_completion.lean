module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading
import HodgeAtoms.Nodes.«def».qrr_admissible_completion.polynomial_grading_public.PolyIndex

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped DirectSum

namespace HodgeAtoms.QRR

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
  (effectiveNumericalCurveClasses energyOnEffectiveNumericalClasses)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring
  (actualNovikovGrading)

/-- A graded coefficient ring with a topology, a graded module over it with a topology and a
positive part, the admissible inputs in the module and the small elements of the ring. -/
structure AdmissibleCompletion : Type 1 where
  /-- The coefficient ring. -/
  ring : AlgCat.{0} ℂ
  /-- The homogeneous parts of the coefficient ring. -/
  ringDegree : ℤ → Submodule ℂ ring
  /-- The topology of the coefficient ring. -/
  ringTopology : TopologicalSpace ring
  /-- The loop module. -/
  loop : ModuleCat.{0} ring
  /-- The homogeneous parts of the loop module. -/
  loopDegree : ℤ → AddSubmonoid loop
  /-- The topology of the loop module. -/
  loopTopology : TopologicalSpace loop
  /-- The positive part of the loop module. -/
  loopPositive : Submodule ring loop
  /-- The admissible inputs. -/
  admissibleInputs : Set loop
  /-- The small elements of the coefficient ring. -/
  small : Set ring


end HodgeAtoms.QRR

namespace HodgeAtoms



end HodgeAtoms
