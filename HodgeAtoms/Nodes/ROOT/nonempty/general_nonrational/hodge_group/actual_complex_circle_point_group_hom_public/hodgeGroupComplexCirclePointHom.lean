module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mon
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.actual_circle_point_group_hom_public.hodgeGroupCirclePointHom

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory MonObj

universe u

namespace HodgeAtoms.Offline

/-- Precompose the existing real Hodge-circle point hom with the native scalar-extension map
`Spec ℂ → Spec ℝ`, using the contravariant monoid-valued Yoneda functor on group points. -/
@[blueprint "ROOT.nonempty.general_nonrational.hodge_group.actual_complex_circle_point_group_hom"]
def hodgeGroupComplexCirclePointHom
    (H : Type u) [AddCommGroup H] [Module ℚ H] [FiniteDimensional ℚ H]
    (D : RationalHodgeStructure H) :
    Circle →* ((Spec (CommRingCat.of ℂ)).asOver (Spec (CommRingCat.of ℚ)) ⟶
      ((Grp.forget₂Mon (Over (Spec (CommRingCat.of ℚ)))).obj
        (Subobject.underlying.obj (hodgeGroup H D).1)).X) := by
  letI : MonObj ((Grp.forget (Over (Spec (CommRingCat.of ℚ)))).obj
      (Subobject.underlying.obj (hodgeGroup H D).1)) :=
    ((Grp.forget₂Mon (Over (Spec (CommRingCat.of ℚ)))).obj
      (Subobject.underlying.obj (hodgeGroup H D).1)).mon
  let complexToRealSpecPoint :
      (Spec (CommRingCat.of ℂ)).asOver (Spec (CommRingCat.of ℚ)) ⟶
        (Spec (CommRingCat.of ℝ)).asOver (Spec (CommRingCat.of ℚ)) :=
    Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ))) (by
      change Spec.map (CommRingCat.ofHom (algebraMap ℝ ℂ)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap ℚ ℝ)) =
          Spec.map (CommRingCat.ofHom (algebraMap ℚ ℂ))
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp])
  let pointPrecomposition :=
    ((yonedaMonObj ((Grp.forget (Over (Spec (CommRingCat.of ℚ)))).obj
      (Subobject.underlying.obj (hodgeGroup H D).1))).map
        (Opposite.op complexToRealSpecPoint)).hom
  exact pointPrecomposition.comp (hodgeGroupCirclePointHom H D)


end HodgeAtoms.Offline

end
