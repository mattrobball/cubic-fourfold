module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.Basic
import StacksFrontier.AlgebraicGeometry.Descent.Germs.MorphismDescent
import StacksFrontier.AlgebraicGeometry.Variety.RationalPointsHomExt
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced
import Mathlib.Analysis.Complex.Polynomial.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_distinguished_insertions.complex_point_lift

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)

/-- Descend a map through a smooth cover by testing its prescribed
factorization at complex points of the cover. -/
theorem exists_descent_of_smooth_complexPoints {X Y Z : Over S}
    [Smooth Y.hom] [IsSeparated Z.hom] [LocallyOfFiniteType Z.hom]
    (p : X ⟶ Y) [Smooth p.left] [Surjective p.left] [QuasiCompact p.left]
    (g : X ⟶ Z) (f : ComplexPoint Y → ComplexPoint Z)
    (h : ∀ x : ComplexPoint X, Point.map g x = f (Point.map p x)) :
    ∃ d : Y ⟶ Z, p ≫ d = g ∧ ∀ y : ComplexPoint Y, Point.map d y = f y := by
  haveI : Smooth X.hom := by rw [← Over.w p]; infer_instance
  let W : Over S := Over.mk (pullback.fst p.left p.left ≫ X.hom)
  let a : W ⟶ X := Over.homMk (pullback.fst p.left p.left)
  let b : W ⟶ X := Over.homMk (pullback.snd p.left p.left) (by
    change pullback.snd p.left p.left ≫ X.hom = pullback.fst p.left p.left ≫ X.hom
    rw [← Over.w p, ← Category.assoc, ← Category.assoc, pullback.condition])
  have hab : a ≫ p = b ≫ p := by
    apply Over.OverMorphism.ext
    exact pullback.condition
  haveI : Smooth W.hom := inferInstanceAs (Smooth (pullback.fst p.left p.left ≫ X.hom))
  haveI : IsReduced W.left := Scheme.Hom.isReduced_of_smooth W.hom
  have he : a ≫ g = b ≫ g := by
    apply Stacks.Varieties.overHom_ext_of_points
    intro x
    rw [← Category.assoc, ← Category.assoc]
    refine (h (x ≫ a)).trans (Eq.trans ?_ (h (x ≫ b)).symm)
    exact congrArg f ((Category.assoc x a p).trans
      ((congrArg (x ≫ ·) hab).trans (Category.assoc x b p).symm))
  obtain ⟨d, hd⟩ := Stacks.AlgebraicGeometry.exists_desc_of_surjective_flat_quasiCompact'
    p.left g.left (congrArg Over.Hom.left he)
  have hw : d ≫ Z.hom = Y.hom := by
    apply (cancel_epi p.left).mp
    rw [← Category.assoc, hd, Over.w, Over.w]
  let D : Y ⟶ Z := Over.homMk d hw
  have hd' : p ≫ D = g := Over.OverMorphism.ext hd
  refine ⟨D, hd', fun y => ?_⟩
  obtain ⟨x, rfl⟩ := exists_complexPoint_lift_of_surjective p y
  change (x ≫ p) ≫ D = _
  rw [Category.assoc, hd']
  exact h x

end HodgeAtoms
