module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.closed_subscheme_cycle_integral
import TauCeti.AlgebraicGeometry.Chow.TopDimension

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry.Chow

namespace HodgeAtoms.Stack

/-- The fundamental cycle generates the integral Chow group in top dimension. -/
@[blueprint "HodgeAtoms.Stack.integralTopChowMultiple"]
theorem integralTopChowMultiple (T : Scheme.{0}) [AlgebraicGeometry.IsIntegral T]
    [IsLocallyNoetherian T] [CompactSpace T] [T.Over (Spec (.of ℂ))]
    [LocallyOfFiniteType (T ↘ Spec (.of ℂ))] (d : ℕ)
    (hd : topologicalKrullDim T = (d : WithBot ℕ∞)) (α : ChowGroup T d) :
    ∃ m : ℤ, α = m • cycleClass (HodgeAtoms.Chow.closedSubschemeCycle (𝟙 T) (d : ℤ)) := by
  classical
  obtain ⟨β, rfl⟩ := cycleClass_surjective α
  refine ⟨β.val (genericPoint T), ?_⟩
  apply (ChowGroup.basisOfTopologicalKrullDimLE hd.le).repr.injective
  apply Finsupp.ext
  intro x
  have hx := ((mem_pointsOfDimension_iff_of_topologicalKrullDim_le hd.le).mp x.property).1
  have he : genericPoint T = x.val := TauCeti.mem_genericPoints_iff.mp hx _ (genericPoint_specializes _)
  rw [map_smul, Finsupp.smul_apply, ChowGroup.basisOfTopologicalKrullDimLE_repr_cycleClass,
    ChowGroup.basisOfTopologicalKrullDimLE_repr_cycleClass,
    HodgeAtoms.Chow.closedSubschemeCycle_eq_single_genericPoint _ d hd]
  simp [he]

end HodgeAtoms.Stack
