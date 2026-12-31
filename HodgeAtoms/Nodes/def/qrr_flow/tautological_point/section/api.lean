module

public import HodgeAtoms.Nodes.«def».qrr_flow.tautological_point
import all HodgeAtoms.Nodes.«def».qrr_flow.tautological_point

public section
open CategoryTheory Bicategory Opposite AlgebraicGeometry Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

variable (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))

set_option backward.isDefEq.respectTransparency false in
/-- The point of the tautological curve given by a stable map and a section of its curve has this stable map as its
family, and its section is the given section. -/
theorem tautologicalCurvePoint_section [(degreeStableMapProperty Y n β).IsClosedUnderMapObj]
    (T : Over (Spec (.of ℂ))) (ξ : ((degreeStableMapProperty Y n β).fullsubcategory.comp catULift.{1}).obj ⟨op T⟩)
    (s : T.left ⟶ ξ.obj.of.obj.curve.total) (hs : s ≫ ξ.obj.of.obj.curve.toBase = 𝟙 T.left) :
    ∃ e : (tautologicalCurvePoint Y n β T ξ s hs).fst ≅ ξ,
      yoneda.preimage ((tautologicalCurvePoint Y n β T ξ s hs).snd.val.section_.hom ≫
          (tautologicalCurvePoint Y n β T ξ s hs).iso.inv.hom.iso.hom.1.left.hom) ≫
        e.hom.down.hom.iso.hom.hom.curve.hom = s := by
  refine ⟨Iso.refl _, ?_⟩
  change yoneda.preimage (yoneda.map s ≫ 𝟙 _) ≫ 𝟙 _ = s
  rw [Category.comp_id, Category.comp_id, yoneda.preimage_map]

end HodgeAtoms.Stack
