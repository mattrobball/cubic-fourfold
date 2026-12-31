module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_numerical_group_public.borelGeneratedCurveSubgroup
import all HodgeAtoms.Nodes.«def».iritani.master_equivariant_numerical_group_public.borelGeneratedCurveSubgroup

public noncomputable section

open AlgebraicGeometry CategoryTheory AlgebraicTopology.Singular

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)

/-- Pushing an effective integral homology curve class of `W` forward along the Borel fibre
inclusion lands in the Borel-generated curve subgroup, and its class in the equivariant numerical
curve group is the ordinary equivariant curve class. -/
@[blueprint "HodgeAtoms.ordinaryEquivariantCurveClass_mem_borelGenerated"]
theorem ordinaryEquivariantCurveClass_mem_borelGenerated (W : Over S)
    [MulAction ℂˣ (ComplexPoint W)] [ContinuousSMul ℂˣ (ComplexPoint W)]
    (m : ↥(projectiveEffectiveCurveHomology W)) :
    ∃ hc : homologyMap ℤ 2 (borelFibreInclusion (ComplexPoint W) 2)
        (IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint W)) 2 m.1) ∈
        borelGeneratedCurveSubgroup W,
      (QuotientAddGroup.mk ⟨_, hc⟩ : EquivariantNumericalCurveGroup W) =
        ordinaryEquivariantCurveClass W m := by
  have rep : ∃ z : borelGeneratedCurveSubgroup W,
      ordinaryEquivariantCurveClass W m = QuotientAddGroup.mk z ∧
        z.val = homologyMap ℤ 2 (borelFibreInclusion (ComplexPoint W) 2)
          (IntegralKronecker.homologyComparison (TopCat.of (ComplexPoint W)) 2 m.1) :=
    ⟨_, rfl, rfl⟩
  obtain ⟨z, hz, he⟩ := rep
  rw [← he, hz]
  exact ⟨z.property, rfl⟩

end HodgeAtoms
