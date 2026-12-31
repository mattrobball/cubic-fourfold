module

public import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_bundle.chart_arrow

public noncomputable section

open TauCeti.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open HodgeAtoms.Stack.MarkedCurveSections

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

/-- The map on schematic marked charts is Cartesian already in schemes. -/
theorem contact_chart_map {n : ℕ} {x y : (markedCurveStack.{u} n).CoGrothendieck}
    (t : x ⟶ y)
    (P : PointedPrestableFamily x.base n)
    (e : (familyOf x.fiber).space.left.obj ≅ yoneda.obj P.total)
    (heBase : e.hom ≫ yoneda.map P.toBase = (familyOf x.fiber).space.hom.hom)
    (heMark : ∀ j, yoneda.map (P.marking j) ≫ e.inv = ((familyOf x.fiber).marking j).hom)
    (Q : PointedPrestableFamily y.base n)
    (e' : (familyOf y.fiber).space.left.obj ≅ yoneda.obj Q.total)
    (he'Base : e'.hom ≫ yoneda.map Q.toBase = (familyOf y.fiber).space.hom.hom)
    (he'Mark : ∀ j, yoneda.map (Q.marking j) ≫ e'.inv = ((familyOf y.fiber).marking j).hom) :
    ∃ φ : P.total ⟶ Q.total,
      e.hom ≫ yoneda.map φ = (familyHom t.fiber).left.hom ≫
        pullback.fst (familyOf y.fiber).space.hom.hom (AlgSpace.ofScheme.map t.base).hom ≫ e'.hom ∧
      IsPullback φ P.toBase Q.toBase t.base ∧
      ∀ j, P.marking j ≫ φ = t.base ≫ Q.marking j := by
  obtain ⟨φ, hφ, hb, hm⟩ := markedLift_chart_arrow t P e heBase heMark Q e' he'Base he'Mark
  refine ⟨φ, hφ, IsPullback.of_map yoneda hb ?_, hm⟩
  apply (markedLift_arrow_cartesian t).1.of_iso e e' (Iso.refl _) (Iso.refl _)
  · exact (Category.assoc _ _ _).trans hφ.symm
  · exact (Category.comp_id _).trans heBase.symm
  · exact (Category.comp_id _).trans he'Base.symm
  · exact (Category.comp_id _).trans (Category.id_comp _).symm

end HodgeAtoms.Stack
