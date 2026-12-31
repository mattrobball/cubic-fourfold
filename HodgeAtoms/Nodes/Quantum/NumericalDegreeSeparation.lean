module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.actual_ample_energy_on_effective_numerical_classes
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Algebra.Quotient

@[expose] public section

open AlgebraicGeometry

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

/-- The existing degree homomorphisms indexed by all invertible sheaves separate points of the
existing numerical curve quotient. -/
@[blueprint "change.5ec9e6fb75fefb061a0b09ba"]
theorem degreeOnNumericalQuotient_jointly_injective
    (V : SmoothProjectiveComplexVariety) :
    Function.Injective (fun beta => fun L : TauCeti.AlgebraicGeometry.InvertibleSheaf V.scheme =>
      degreeOnNumericalQuotient V.structureMap L beta) := by
  classical
  intro beta gamma h
  induction beta using QuotientAddGroup.induction_on with
  | H a =>
      induction gamma using QuotientAddGroup.induction_on with
      | H b =>
          apply (QuotientAddGroup.eq_iff_sub_mem).2
          apply AddSubgroup.mem_iInf.mpr
          intro L
          have hdegree := congrFun h L
          have hpairing :
              HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing V.structureMap L a =
                HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing V.structureMap L b := by
            simpa [degreeOnNumericalQuotient] using hdegree
          rw [AddMonoidHom.mem_ker, map_sub, hpairing, sub_self]


end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
