module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.derived_single_cochain_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.derived_single_cochain_comparison_shift
public import Mathlib.CategoryTheory.Shift.CommShift
import StacksFrontier.Homology.PseudoCoherent.BaseChange

open CategoryTheory

namespace HodgeAtoms.Stack

/-- For a derived comparison commuting with shifts, evaluation in degree
minus one agrees with shifting the degree-zero evaluation. -/
public theorem derivedEvaluation_shift_one
    {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    [HasDerivedCategory A] [HasDerivedCategory B]
    (F : A ⥤ B) [F.Additive] (P : DerivedCategory A ⥤ DerivedCategory B)
    [P.CommShift ℤ]
    (α : DerivedCategory.Q ⋙ P ⟶ F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q) [NatTrans.CommShift α ℤ]
    (M : A) (N : B) (k : F.obj M ⟶ N) :
    P.map (((DerivedCategory.singleFunctors A).shiftIso 1 (-1) 0 (by decide)).hom.app M) ≫
        derivedSingleCochainComparison F P α (-1) M ≫ (DerivedCategory.singleFunctor B (-1)).map k =
      (P.commShiftIso (1 : ℤ)).hom.app ((DerivedCategory.singleFunctor A 0).obj M) ≫
        (derivedSingleCochainComparison F P α 0 M ≫
          (DerivedCategory.singleFunctor B 0).map k)⟦(1 : ℤ)⟧' ≫
          ((DerivedCategory.singleFunctors B).shiftIso 1 (-1) 0 (by decide)).hom.app N := by
  have h := derivedSingleCochainComparison_shift F P α 1 (P.commShiftIso (1 : ℤ)).hom
    (fun K => by
      have he := α.shift_app_comm (1 : ℤ) K
      rw [Functor.commShiftIso_comp_hom_app, Category.assoc] at he
      rw [← he, ← Category.assoc, ← P.map_comp, Iso.inv_hom_id_app, P.map_id, Category.id_comp])
    (-1) 0 (by decide) M
  have hn := ((DerivedCategory.singleFunctors B).shiftIso 1 (-1) 0 (by decide)).hom.naturality k
  change ((DerivedCategory.singleFunctor B 0).map k)⟦(1 : ℤ)⟧' ≫ _ =
    _ ≫ (DerivedCategory.singleFunctor B (-1)).map k at hn
  rw [← Category.assoc, h, Functor.map_comp]
  simp only [Category.assoc, hn]

end HodgeAtoms.Stack
