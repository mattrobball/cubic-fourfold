module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».countable_union_complement.closed_loci
public import HodgeAtoms.Nodes.ROOT.cubic_fiber_ambient_surface_classes
import HodgeAtoms.Nodes.ROOT.outside_countable_union_of_strata
import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.ambient_of_integral_surfaces
import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.families_cover
import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.dominant_ambient_fiber
import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.ambient_propagates

@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- On a very general cubic fiber, the rational Betti cycle-class map for
surfaces takes values in the line spanned by the hyperplane square. -/
@[blueprint "cubic_ambient_surface_classes"]
theorem cubicAmbientSurfaceClasses :
    let M := «def.parameter_space_of_cubics»
    let B := M.2.1
    let BOver := Over.mk (B.ι ≫ M.1.hom)
    ∃ U : Set B.toScheme, «def.countable_union_complement.closed_loci».{0, 0} B.toScheme U ∧
      ∀ b : ComplexPoint BOver, Point.underlying b ∈ U →
        cubicFiberHasOnlyAmbientSurfaceClasses b := by
  intro M B BOver
  obtain ⟨I, hI, F, hcover⟩ := cubicSurfaceFamiliesCover
  obtain ⟨U, hU, hprop⟩ := outsideCountableUnionOfStrata
    (B := B.toScheme) (P := ComplexPoint BOver)
    (S := fun b => TauCeti.AlgebraicGeometry.Chow.pointsOfDimension
      (Limits.pullback «def.parameter_space_of_cubics».2.2.2 b.left) 2)
    (ι := I) Point.underlying
    (fun i => {x | (F i).Contains x.1 x.2})
    (fun b D => cubicSurfaceClassAmbient b D)
    (fun b D => hcover b D)
    (by
      intro i hd b D hmem
      have hdense : Dense (Set.range (F i).toB) := by
        refine Dense.mono ?_ (dense_iff_closure_eq.2 hd)
        rintro _ ⟨⟨b', D'⟩, ⟨t, ht, -⟩, rfl⟩
        refine ⟨t (IsLocalRing.closedPoint ℂ), ?_⟩
        change (t ≫ (F i).toB) (IsLocalRing.closedPoint ℂ) = _
        rw [ht]
        rfl
      obtain ⟨b₀, D₀, h₀, ha⟩ := dominantCubicFamilyAmbientFiber (F i) hdense
      exact @cubicFamilyAmbientPropagates (F i) b₀ b D₀ D h₀ ha hmem)
  exact ⟨U, hU, fun b hb => cubicAmbientOfIntegralSurfaces b (hprop b hb)⟩

end HodgeAtoms
