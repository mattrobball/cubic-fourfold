module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.actual_circle_point_lift

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory MonObj

universe u

namespace HodgeAtoms.Offline

/-- Extend the chosen actual real Hodge-circle point to `Spec ℂ` by precomposition with the
native map `Spec ℂ → Spec ℝ`. The subtype equation records that its inclusion is exactly the
base change of the chosen real inclusion equation. -/
@[blueprint "ROOT.nonempty.general_nonrational.hodge_group.actual_complex_circle_point_lift"]
noncomputable def hodgeGroupComplexCirclePointLift
    (H : Type u) [AddCommGroup H] [Module ℚ H] [FiniteDimensional ℚ H]
    (D : RationalHodgeStructure H) (z : Circle) :
    (let complexToRealSpecPoint :
        (Spec (CommRingCat.of ℂ)).asOver (Spec (CommRingCat.of ℚ)) ⟶
          (Spec (CommRingCat.of ℝ)).asOver (Spec (CommRingCat.of ℚ)) :=
      Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ))) (by
        change Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ)) ≫
          Spec.map (CommRingCat.ofHom (algebraMap ℚ ℝ)) =
            Spec.map (CommRingCat.ofHom (algebraMap ℚ ℂ))
        rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]);
     {p : (Spec (CommRingCat.of ℂ)).asOver (Spec (CommRingCat.of ℚ)) ⟶
        (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).obj
          (Subobject.underlying.obj (hodgeGroup H D).1) //
      p ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map
        (Subobject.arrow (hodgeGroup H D).1) =
          complexToRealSpecPoint ≫ circleActionRealSchemePoint H
            (Module.finrank ℚ H) (Module.finBasis ℚ H) D z}) := by
  let complexToRealSpecPoint :
      (Spec (CommRingCat.of ℂ)).asOver (Spec (CommRingCat.of ℚ)) ⟶
        (Spec (CommRingCat.of ℝ)).asOver (Spec (CommRingCat.of ℚ)) :=
    Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ))) (by
      change Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap ℚ ℝ)) =
          Spec.map (CommRingCat.ofHom (algebraMap ℚ ℂ))
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp])
  let realLift := hodgeGroupCirclePointLift H D z
  refine ⟨complexToRealSpecPoint ≫ realLift.1, ?_⟩
  rw [Category.assoc, realLift.2]
  rfl

end HodgeAtoms.Offline

end
