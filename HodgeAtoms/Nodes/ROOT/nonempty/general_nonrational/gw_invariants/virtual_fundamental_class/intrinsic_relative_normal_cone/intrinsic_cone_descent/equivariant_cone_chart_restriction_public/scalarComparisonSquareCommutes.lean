module

public meta import HodgeAtoms.Blueprint.Attr
import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
public import Mathlib.CategoryTheory.Functor.Category
import Mathlib.Topology.Sheaves.Presheaf
import TauCeti.AlgebraicGeometry.Stack.Basic

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Bicategory
open TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack




/-- The scalar comparison square commutes precisely when its two composites agree at every object. -/
def scalarComparisonSquareCommutes
    {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
    {a : A ⥤ A} {b : B ⥤ B} {c : C ⥤ C} {d : D ⥤ D}
    {F : A ⥤ B} {G : C ⥤ D} {P : A ⥤ C} {R : B ⥤ D}
    (θ : F ⋙ R ≅ P ⋙ G)
    (top : a ⋙ F ≅ F ⋙ b) (bottom : c ⋙ G ≅ G ⋙ d)
    (left : a ⋙ P ≅ P ⋙ c) (right : b ⋙ R ≅ R ⋙ d) : Prop :=
  ∀ z : A,
    R.map (top.hom.app z) ≫ right.hom.app (F.obj z) ≫ d.map (θ.hom.app z) =
      θ.hom.app (a.obj z) ≫ G.map (left.hom.app z) ≫ bottom.hom.app (P.obj z)





namespace EquivariantConeChartRestrictionWitness

section


/- The predicate that the two induced 2-cells from `(eqC.φ ≫ fst[πN, t]) ≫ πN`
to `snd[πC₀, t] ≫ t` agree. The first uses `w.left`, the base comparison of
`incl₀`, and the commutation modification for `C₀ ×_X U`; the second uses the
commutation modification for `N ×_X U` and `eqC.overX`. -/


/- The condition on `w` that its two zero-section routes agree, using the
zero-section base-change comparison isomorphisms from `pullbackComparisons`. -/



end

end EquivariantConeChartRestrictionWitness


end HodgeAtoms.Stack
