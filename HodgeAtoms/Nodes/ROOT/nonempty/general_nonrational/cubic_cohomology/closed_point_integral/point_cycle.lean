module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Chow.Basic
import HodgeAtoms.Nodes.«def».chow.first_chern_cap_section_indep_public.single_mem_cyclesOfDimension

@[expose] public section

open AlgebraicGeometry

namespace HodgeAtoms

open Classical in
/-- The algebraic cycle with coefficient one at a closed point of a scheme and zero
elsewhere belongs to the group of zero-cycles. -/
@[blueprint "ROOT.nonempty.general_nonrational.cubic_cohomology.closed_point_integral.point_cycle"]
theorem closedPointCycle_exists (X : Scheme) (x : X) (hx : IsClosed ({x} : Set X)) :
    ∃ cx : ↥(TauCeti.AlgebraicGeometry.Chow.cyclesOfDimension X 0),
      (cx : AlgebraicCycle X ℤ) = Function.locallyFinsuppWithin.single x 1 := by
  have hx₀ : x ∈ TauCeti.AlgebraicGeometry.Chow.pointsOfDimension X 0 :=
    TauCeti.AlgebraicGeometry.Chow.mem_pointsOfDimension.mpr ⟨0, Scheme.height_of_isClosed hx, rfl⟩
  exact ⟨⟨_, Chow.single_mem_cyclesOfDimension hx₀⟩, rfl⟩

end HodgeAtoms
