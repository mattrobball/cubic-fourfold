module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve.section_data_public.Family
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_family_category
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Basic
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_families
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism_public.ofPointedPullbackIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism_public.ofPointed_genusZero

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

open MarkedCurveSections

universe u

/-- A scheme expansion defines a marked stack object with a contraction
to the old curve presheaf compatible with all chart refinements. -/
@[blueprint "HodgeAtoms.Stack.expansion_chart_family_exists"]
theorem expansion_chart_family_exists {S Z : Scheme.{u}} {n : ℕ} {q : Z ⟶ S}
    (F : PrestableMap q n) (hF : GenusZero F.curve.toBase)
    {W : Scheme.{u}ᵒᵖ ⥤ Type u} (j : yoneda.obj Z ⟶ W) :
    ∃ (X : Family n S) (r : (familyOf X).space.left.obj ⟶ W)
      (a : familyOf X ≅ MarkedCurveFamily.ofPointed F.curve),
      a.hom.1.left.hom ≫ yoneda.map F.map ≫ j = r ∧
      ∀ (T : Scheme.{u}) (g : T ⟶ S),
        ∃ b : familyOf (((markedCurveStack n).map g.op.toLoc).toFunctor.obj X) ≅
            MarkedCurveFamily.ofPointed (F.curve.pullback g),
          b.hom.1.left.hom ≫ yoneda.map (F.pullback g).map ≫
              yoneda.map (pullback.fst q g) ≫ j =
            pullback.fst (familyOf X).space.hom.hom (yoneda.map g) ≫ r := by
  let X : Family n S := (ShrinkHoms.functor ((markedCurveFamilies n).obj ⟨op S⟩)).obj
    ⟨⟨MarkedCurveFamily.ofPointed F.curve⟩, MarkedCurveFamily.ofPointed_genusZero hF⟩
  refine ⟨X, yoneda.map F.map ≫ j, Iso.refl _, ?_, ?_⟩
  · exact Category.id_comp _
  intro T g
  refine ⟨(MarkedCurveFamily.ofPointedPullbackIso g F.curve).symm, ?_⟩
  change (PreservesPullback.iso yoneda F.curve.toBase g).inv ≫
    yoneda.map (F.pullback g).map ≫ yoneda.map (pullback.fst q g) ≫ j =
    pullback.fst (yoneda.map F.curve.toBase) (yoneda.map g) ≫ yoneda.map F.map ≫ j
  have he : yoneda.map (F.pullback g).map ≫ yoneda.map (pullback.fst q g) ≫ j =
      yoneda.map (pullback.fst F.curve.toBase g) ≫ yoneda.map F.map ≫ j := by
    exact (yoneda.map_comp_assoc (F.pullback g).map (pullback.fst q g) j).symm.trans
      ((congrArg (fun h => yoneda.map h ≫ j) (F.pullback_map_fst g)).trans
        (yoneda.map_comp_assoc (pullback.fst F.curve.toBase g) F.map j))
  exact (congrArg (fun h => (PreservesPullback.iso yoneda F.curve.toBase g).inv ≫ h)
    he).trans (PreservesPullback.iso_inv_fst_assoc yoneda F.curve.toBase g _)

end HodgeAtoms.Stack
