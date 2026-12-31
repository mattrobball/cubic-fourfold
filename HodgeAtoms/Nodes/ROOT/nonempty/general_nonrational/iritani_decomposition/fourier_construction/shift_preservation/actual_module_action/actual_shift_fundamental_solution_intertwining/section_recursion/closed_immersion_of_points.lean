module

public import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3.reduced_graph

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms

local notation "Sℂ" => Spec (CommRingCat.of ℂ)

/-- A proper morphism from a reduced scheme that is injective on complex points and has the same
image on complex points as a closed immersion of a smooth integral scheme is a closed immersion. -/
theorem isClosedImmersion_of_complexPoints {W V G : Over Sℂ} [LocallyOfFiniteType V.hom]
    [IsReduced W.left] [IsIntegral G.left] [Smooth G.hom]
    (g : W ⟶ V) [IsProper g.left] (j : G ⟶ V) [IsClosedImmersion j.left]
    (hi : Function.Injective (Point.map g))
    (h : ∀ x, ∃ y, Point.map g y = Point.map j x)
    (h' : ∀ y, ∃ x, Point.map j x = Point.map g y) : IsClosedImmersion g.left := by
  obtain ⟨l, hl⟩ := seidelReducedGraphLift j g hi h
  have hl' : l.left ≫ g.left = j.left := congrArg (fun m : G ⟶ V => m.left) hl
  haveI : IsClosedImmersion (l.left ≫ g.left) := by rw [hl']; infer_instance
  haveI : IsClosedImmersion l.left := IsClosedImmersion.of_comp l.left g.left
  haveI : LocallyOfFiniteType W.hom := by rw [← g.w]; infer_instance
  haveI : Surjective l.left := seidelComplexPointSurjective l (fun y => by
    obtain ⟨x, hx⟩ := h' y
    refine ⟨x, hi ?_⟩
    change (x ≫ l) ≫ g = y ≫ g
    rw [Category.assoc, hl]
    exact hx)
  haveI : IsIso l.left := isIso_of_isClosedImmersion_of_surjective l.left
  have he : g.left = inv l.left ≫ j.left := by rw [← hl', IsIso.inv_hom_id_assoc]
  rw [he]
  infer_instance

end HodgeAtoms
