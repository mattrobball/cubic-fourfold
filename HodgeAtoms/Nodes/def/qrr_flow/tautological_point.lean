module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.tautological_curve_public.tautologicalCurve

public noncomputable section

open CategoryTheory Bicategory Opposite AlgebraicGeometry Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- Realize a section as a point of the tautological curve with the prescribed
stable map as its first projection and the identity as comparison. -/
def tautologicalCurvePoint (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    [(degreeStableMapProperty Y n β).IsClosedUnderMapObj]
    (T : Over (Spec (.of ℂ)))
    (ξ : ((degreeStableMapProperty Y n β).fullsubcategory.comp catULift.{1}).obj ⟨op T⟩)
    (s : T.left ⟶ ξ.obj.of.obj.curve.total) (hs : s ≫ ξ.obj.of.obj.curve.toBase = 𝟙 T.left) :
    (tautologicalCurve Y n β).1.obj ⟨op T⟩ := by
  let qT := ((degreeForgetfulMorphism Y n β).app ⟨op T⟩).toFunctor
  let F := (markedCurveFamilies.{0} n).obj ⟨op T.left⟩
  let z : MarkedCurveSections.Curve n T.left :=
    Functor.elementsMk _ ((ShrinkHoms.functor.{0} F).obj (qT.obj ξ))
      { section_ := InducedCategory.Hom.mk (yoneda.map s)
        id := InducedCategory.hom_ext (by
          change yoneda.map s ≫ yoneda.map ξ.obj.of.obj.curve.toBase = 𝟙 _
          rw [← yoneda.map_comp, hs, yoneda.map_id]) }
  exact ⟨ξ, ULiftHom.objUp.{1, 1} z, Iso.refl _⟩

end HodgeAtoms.Stack
