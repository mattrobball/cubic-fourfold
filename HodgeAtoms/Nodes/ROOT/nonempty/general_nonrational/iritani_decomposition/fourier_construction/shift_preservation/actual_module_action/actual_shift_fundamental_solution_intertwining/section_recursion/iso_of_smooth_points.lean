module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3.reduced_graph
import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.seidelVariety_nonempty_helpers.seidel_points
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms

local notation "Sℂ" => Spec (CommRingCat.of ℂ)

/-- A proper morphism from an integral scheme to a smooth scheme over `ℂ` which is bijective on
complex points is an isomorphism. -/
@[blueprint "HodgeAtoms.isIso_of_proper_bijective_points"]
theorem isIso_of_proper_bijective_points {X Y : Over Sℂ} [IsIntegral X.left] [Smooth Y.hom]
    (p : X ⟶ Y) [IsProper p.left] (h : Function.Bijective (Point.map p)) : IsIso p.left := by
  have : Surjective p.left := seidelComplexPointSurjective p h.2
  have : IsReduced Y.left :=
    AlgebraicGeometry.Scheme.Hom.isReduced_of_smooth (Y.hom : Y.left ⟶ Sℂ)
  have hu : IsIrreducible (Set.univ : Set Y.left) := by
    have hi := (IrreducibleSpace.isIrreducible_univ X.left).image p.left
      p.left.continuous.continuousOn
    rwa [Set.image_univ, p.left.surjective.range_eq] at hi
  have : IrreducibleSpace Y.left := (irreducibleSpace_def _).mpr hu
  have : IsIntegral Y.left := isIntegral_of_irreducibleSpace_of_isReduced _
  exact isIsoOfProperBijectiveComplexPoints p h

end HodgeAtoms
