module

public import HodgeAtoms.Nodes.«def».general_analytic_line_bundle_of_invertible_sheaf
import all HodgeAtoms.Nodes.«def».general_analytic_line_bundle_of_invertible_sheaf

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- Equation lemma unfolding `generalAnalyticLineBundle` to `topologicalLineBundleOnPoints`. -/
theorem generalAnalyticLineBundle_eq
    {K : Type} [NontriviallyNormedField K] (Y : Over (Spec ↧K))
    (N : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left) :
    generalAnalyticLineBundle Y N =
      topologicalLineBundleOnPoints Y N.obj
        (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible N.obj) := by
  unfold generalAnalyticLineBundle
  rfl

/-- The base set of chart `i` of `generalAnalyticLineBundle` is the set of points lying over the
chart open `t.X i` of the chosen local trivializations. -/
theorem generalAnalyticLineBundle_baseSet
    {K : Type} [NontriviallyNormedField K] (Y : Over (Spec ↧K))
    (N : TauCeti.AlgebraicGeometry.InvertibleSheaf Y.left)
    (i : (TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible N.obj).I) :
    (generalAnalyticLineBundle Y N).baseSet i =
      Point.overOpen
        ((TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible N.obj).X i) := by
  rw [generalAnalyticLineBundle_eq]
  rfl

end HodgeAtoms
