module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory MonObj

universe u

namespace HodgeAtoms.Offline

/-- For each actual Hodge-circle point, choose its factorization through the selected native
rational Hodge group. The subtype records the inclusion equation as data. -/
@[blueprint "ROOT.nonempty.general_nonrational.hodge_group.actual_circle_point_lift"]
noncomputable def hodgeGroupCirclePointLift
    (H : Type u) [AddCommGroup H] [Module ℚ H] [FiniteDimensional ℚ H]
    (D : RationalHodgeStructure H) (z : Circle) :
    {p : (Spec (CommRingCat.of ℝ)).asOver (Spec (CommRingCat.of ℚ)) ⟶
        (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).obj
          (Subobject.underlying.obj (hodgeGroup H D).1) //
      p ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map
        (Subobject.arrow (hodgeGroup H D).1) =
          circleActionRealSchemePoint H (Module.finrank ℚ H)
            (Module.finBasis ℚ H) D z} := by
  let hcont : circleImageContained H (Module.finrank ℚ H)
      (Module.finBasis ℚ H) D (hodgeGroup H D) := by
    simpa only [hodgeGroup] using
      (Classical.choose_spec
        (HodgeAtoms.exists_unique_smallest_rational_subgroup H D)).1.1
  let hfactor := hcont (circleActionRealSchemePoint H (Module.finrank ℚ H)
    (Module.finBasis ℚ H) D z) (Set.mem_range_self z)
  exact ⟨Classical.choose hfactor, Classical.choose_spec hfactor⟩

end HodgeAtoms.Offline

end
