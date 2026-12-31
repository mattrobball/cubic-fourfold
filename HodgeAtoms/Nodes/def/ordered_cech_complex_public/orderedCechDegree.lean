module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.StructureSheaf
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Ordered.Basic

@[expose] public section

universe u v w

open CategoryTheory TopologicalSpace Opposite

/-- The degree-`q` ordered Čech group: the product, over the strictly increasing tuples
`a : Fin (q + 1) → ι`, of the sections of `F` on the intersection of the `U (a j)`. It is the
degree-`q` term of the library's ordered Čech complex
`TauCeti.CategoryTheory.strictMonoCechComplexFunctor`. The index type lives in a universe no
larger than that of the coefficient groups. -/
@[blueprint "def.ordered_cech_complex.degree"]
noncomputable abbrev orderedCechDegree {X : TopCat.{u}} {ι : Type v} [LinearOrder ι]
    (F : X.Presheaf AddCommGrpCat.{max v w}) (U : ι → Opens X) (q : ℕ) :
    AddCommGrpCat.{max v w} :=
  ((TauCeti.CategoryTheory.strictMonoCechComplexFunctor U).obj F).X q



end
