module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.tautological_curve_public.tautologicalCurve
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.universal_sections_public.universalSections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.universal_target_morphism_public.universalTargetMorphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.universal_sections_public.universalSections.api
public section
open CategoryTheory Bicategory Opposite AlgebraicGeometry Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

variable (Y : SmoothProjectiveComplexVariety) (n : ℕ)
  (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))

/-- Realize a section over the exact given stable map so that the chosen
family contraction may be applied without transport along an arbitrary iso. -/
theorem exists_obj_of_section_eq [(degreeStableMapProperty Y n β).IsClosedUnderMapObj]
    (T : Over (Spec (.of ℂ)))
    (ξ : ((degreeStableMapProperty Y n β).fullsubcategory.comp catULift.{1}).obj ⟨op T⟩)
    (s : T.left ⟶ ξ.obj.of.obj.curve.total) (hs : s ≫ ξ.obj.of.obj.curve.toBase = 𝟙 T.left) :
    ∃ (x : (tautologicalCurve Y n β).1.obj ⟨op T⟩) (e : x.fst = ξ),
      yoneda.preimage (x.snd.val.section_.hom ≫ x.iso.inv.hom.iso.hom.1.left.hom) ≫
        (eqToHom e).down.hom.iso.hom.hom.curve.hom = s := by
  let qT := ((degreeForgetfulMorphism Y n β).app ⟨op T⟩).toFunctor
  let F := (markedCurveFamilies.{0} n).obj ⟨op T.left⟩
  let z : MarkedCurveSections.Curve n T.left :=
    Functor.elementsMk _ ((ShrinkHoms.functor.{0} F).obj (qT.obj ξ))
      { section_ := InducedCategory.Hom.mk (yoneda.map s)
        id := InducedCategory.hom_ext (by
          change yoneda.map s ≫ yoneda.map ξ.obj.of.obj.curve.toBase = 𝟙 _
          rw [← yoneda.map_comp, hs, yoneda.map_id]) }
  let x : (tautologicalCurve Y n β).1.obj ⟨op T⟩ := ⟨ξ, ULiftHom.objUp.{1, 1} z, Iso.refl _⟩
  refine ⟨x, rfl, ?_⟩
  change yoneda.preimage (yoneda.map s ≫ 𝟙 _) ≫ 𝟙 _ = s
  rw [Category.comp_id, Category.comp_id, yoneda.preimage_map]

end HodgeAtoms.Stack
