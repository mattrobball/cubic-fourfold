module
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.pointed_chart_restrictions
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.marked_chart.chain
public section
open CategoryTheory AlgebraicGeometry Opposite
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
universe u
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- Compatibility with a section can be checked after changing the source torsor
by the identification with a trivial torsor. -/
theorem mixedPointedChartCancel {S : Scheme.{u}} (G : Grp (Over S))
    {x y z : (quotientSlice G.X (Over.mk (𝟙 S))).CoGrothendieck}
    (e : x = y) (a : y ⟶ z)
    (p : x.base ⟶ ((torsorTotalSpace G).obj x).X)
    (q : y.base ⟶ ((torsorTotalSpace G).obj y).X)
    (r : z.base ⟶ ((torsorTotalSpace G).obj z).X)
    (he : (eqToHom e).base ≫ q = p ≫ ((torsorTotalSpace G).map (eqToHom e)).hom)
    (ha : (eqToHom e ≫ a).base ≫ r = p ≫ ((torsorTotalSpace G).map (eqToHom e ≫ a)).hom) :
    a.base ≫ r = q ≫ ((torsorTotalSpace G).map a).hom := by
  subst y
  rw [eqToHom_refl, Category.id_comp] at ha
  rw [eqToHom_refl, (torsorTotalSpace G).map_id] at he
  have h : q = p := (Category.id_comp q).symm.trans (he.trans (Category.comp_id p))
  exact h.symm ▸ ha
end HodgeAtoms.Stack
