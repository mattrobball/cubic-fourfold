module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.AlgebraicGeometry.Spaces.EtaleLocalRingChart
import StacksFrontier.AlgebraicGeometry.Spaces.GeometricModuleStalkQuasicoherent
import StacksFrontier.AlgebraicGeometry.Spaces.FittingIdealGeometricStalk
import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleSitePoint
import StacksFrontier.AlgebraicGeometry.Spaces.EtaleCharts

/-!
# Germs of an algebraic space come from refinements of a fixed neighbourhood

Every element of the étale local ring of an algebraic space at a geometric point is the germ
of a regular function on a small étale neighbourhood refining a given one, by a refinement
whose scheme map is étale.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Every element of the étale local ring of an algebraic space at a geometric point is the germ
of a function on a small étale neighbourhood refining the given neighbourhood `N₀`, through a
refinement whose underlying scheme map is étale. -/
theorem exists_etaleLocalRingGerm_eq_of_refinement
    {B : Stacks.AlgebraicGeometry.BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {F : (Stacks.AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF : Stacks.AlgebraicGeometry.IsAlgebraicSpace B S hS F)
    (x : Stacks.AlgebraicGeometry.Space.GeometricPoint B S hS F)
    (N₀ : Stacks.AlgebraicGeometry.Space.SmallEtaleNeighborhood x)
    (a : Stacks.AlgebraicGeometry.Space.etaleLocalRing B S hS F x) :
    ∃ (N : Stacks.AlgebraicGeometry.Space.SmallEtaleNeighborhood x) (f : N ⟶ N₀)
      (r : Γ(Stacks.AlgebraicGeometry.Space.neighborhoodChartScheme N, ⊤)),
      AlgebraicGeometry.Etale (Stacks.AlgebraicGeometry.Space.neighborhoodChartMap f) ∧
        Stacks.AlgebraicGeometry.Space.etaleLocalRingGerm B S hS F x (op N) r = a := by
  obtain ⟨N, r, hr⟩ := Stacks.AlgebraicGeometry.Space.exists_etaleLocalRingGerm_eq
    (B := B) (S := S) (hS := hS) ⟨F, hF⟩ x a
  have := Stacks.AlgebraicGeometry.Space.isCofiltered_smallEtaleNeighborhood B S hS F hF x
  let f := IsCofiltered.minToRight N N₀
  refine ⟨IsCofiltered.min N N₀, f,
    Stacks.AlgebraicGeometry.Space.chartRestrict (hF := hF) (IsCofiltered.minToLeft N N₀).hom r,
    Stacks.AlgebraicGeometry.Space.etale_of_etale_charts B S hS
      (IsCofiltered.min N N₀).chart.obj.hom N₀.chart.obj.hom
      (IsCofiltered.min N N₀).chart.property N₀.chart.property
      f.hom.hom.left (CostructuredArrow.w f.hom.hom), ?_⟩
  exact (Stacks.AlgebraicGeometry.Space.etaleLocalRingGerm_chartRestrict
    (hF := hF) (IsCofiltered.minToLeft N N₀) r).trans hr

end HodgeAtoms.Stack
