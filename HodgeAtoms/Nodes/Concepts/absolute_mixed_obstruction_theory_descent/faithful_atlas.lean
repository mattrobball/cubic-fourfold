module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.atlas_cartesian
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.lift_with_cells

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false

/-- The canonical atlas of an action quotient detects equality of arrows
on every test scheme, by its Cartesian square over the trivial torsor. -/
theorem stackActionQuotientAtlasMap_faithful {S : Scheme.{0}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (X : FppfSliceStack S) (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (V : LocallyDiscrete Scheme.{0}ᵒᵖ) :
    ((stackActionQuotientAtlasMap G X A).left.app V).toFunctor.Faithful := by
  obtain ⟨t, h, _⟩ := stackActionQuotientAtlasMap_cartesian G X A
  obtain ⟨c, hc⟩ := exists_twoCartesianCell h
  have inj := (isTwoCartesianWithCell_iff_points.mp hc).1
  constructor
  intro x y f g e
  apply inj V x y f g e
  exact Discrete.hom_eq

end HodgeAtoms.Stack
