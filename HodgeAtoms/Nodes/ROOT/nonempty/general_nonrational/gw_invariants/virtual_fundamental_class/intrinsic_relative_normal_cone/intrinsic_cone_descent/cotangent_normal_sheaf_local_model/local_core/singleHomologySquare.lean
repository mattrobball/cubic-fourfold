module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import TauCeti.Algebra.Homology.ShortComplex.PreservesHomology

public section
open CategoryTheory CategoryTheory.Limits HomologicalComplex
namespace HodgeAtoms.Stack.CotangentLocal

set_option backward.isDefEq.respectTransparency false in
/-- On a complex concentrated in one degree, the homology comparison for an
exact functor is the identification given by the functor on that term. -/
theorem single_mapHomology_square {A B : Type*} [Category* A] [Category* B]
    [Abelian A] [Abelian B] (F : A ⥤ B) [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] (n : ℤ) (M : A) :
    let K := (single A (ComplexShape.up ℤ) n).obj M
    ((K.sc n).mapHomologyIso F).hom ≫ F.map (singleObjHomologySelfIso (ComplexShape.up ℤ) n M).hom =
      homologyMap ((singleMapHomologicalComplex F (ComplexShape.up ℤ) n).hom.app M) n ≫
        (singleObjHomologySelfIso (ComplexShape.up ℤ) n (F.obj M)).hom := by
  intro K
  let P := (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K
  apply (cancel_epi (P.homologyπ n)).mp
  erw [CategoryTheory.ShortComplex.homologyπ_comp_mapHomologyIso_hom_assoc (K.sc n) F,
    homologyπ_naturality_assoc, homologyπ_singleObjHomologySelfIso_hom,
    ← CategoryTheory.Functor.map_comp, homologyπ_singleObjHomologySelfIso_hom]
  simp only [singleObjCyclesSelfIso_hom, CategoryTheory.Functor.map_comp,
    ← Category.assoc]
  erw [CategoryTheory.ShortComplex.mapCyclesIso_hom_iCycles (K.sc n) F, cyclesMap_i,
    singleMapHomologicalComplex_hom_app_self]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rfl
end HodgeAtoms.Stack.CotangentLocal
