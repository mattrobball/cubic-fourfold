module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_representation
public import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_bundle.arrow_cartesian

public noncomputable section

open TauCeti.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open HodgeAtoms.Stack.MarkedCurveSections

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

/-- A test arrow between two presented families induces a map of their
presenting schemes, over its base map and preserving all the markings. -/
theorem markedLift_chart_arrow {n : ℕ} {x y : (markedCurveStack.{u} n).CoGrothendieck}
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
      φ ≫ Q.toBase = P.toBase ≫ t.base ∧
      ∀ j, P.marking j ≫ φ = t.base ≫ Q.marking j := by
  obtain ⟨hb, hm⟩ := markedLift_arrow_cartesian t
  let p := (familyHom t.fiber).left.hom ≫
    pullback.fst (familyOf y.fiber).space.hom.hom (AlgSpace.ofScheme.map t.base).hom
  let φ := yoneda.preimage (e.inv ≫ p ≫ e'.hom)
  have hφ : yoneda.map φ = e.inv ≫ p ≫ e'.hom := yoneda.map_preimage _
  refine ⟨φ, ?_, ?_, fun j => ?_⟩
  · rw [hφ, Iso.hom_inv_id_assoc]
    exact Category.assoc _ _ _
  · apply yoneda.map_injective
    rw [Functor.map_comp, Functor.map_comp, hφ, Category.assoc, Category.assoc, he'Base]
    erw [hb.w, ← heBase, Category.assoc, Iso.inv_hom_id_assoc]
  · apply yoneda.map_injective
    apply (cancel_mono e'.inv).mp
    rw [Functor.map_comp, Functor.map_comp, hφ]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    erw [← Category.assoc, heMark, he'Mark]
    exact hm j

end HodgeAtoms.Stack
