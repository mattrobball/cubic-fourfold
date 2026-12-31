module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.shift_comparison

open CategoryTheory
namespace HodgeAtoms.Stack

/-- A factorization of the evaluated differential gives the evaluation
of its boundary, including the change of ideal on the geometric side. -/
public theorem affineObstruction_connecting_glue
    {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    [HasDerivedCategory A] [HasDerivedCategory B]
    (F : A ⥤ B) [F.Additive] (P : DerivedCategory A ⥤ DerivedCategory B)
    [P.CommShift ℤ]
    (α : DerivedCategory.Q ⋙ P ⟶ F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q) [NatTrans.CommShift α ℤ]
    {L : DerivedCategory A} {T : DerivedCategory B} {J K : A} {N M I : B}
    (v : F.obj J ⟶ N) (w : F.obj K ⟶ M) (e : I ≅ N)
    (d : L ⟶ (DerivedCategory.singleFunctor A 0).obj K)
    (z : P.obj L ⟶ T) (y : T ⟶ ((DerivedCategory.singleFunctor B 0).obj I)⟦(1 : ℤ)⟧)
    (δ : (DerivedCategory.singleFunctor A 0).obj K ⟶
      ((DerivedCategory.singleFunctor A 0).obj J)⟦(1 : ℤ)⟧)
    (δ' : (DerivedCategory.singleFunctor B 0).obj M ⟶
      ((DerivedCategory.singleFunctor B 0).obj N)⟦(1 : ℤ)⟧)
    (ω : T ⟶ (DerivedCategory.singleFunctor B 0).obj M)
    (hn : P.map δ ≫ (P.commShiftIso (1 : ℤ)).hom.app ((DerivedCategory.singleFunctor A 0).obj J) ≫
        (derivedSingleCochainComparison F P α 0 J ≫ (DerivedCategory.singleFunctor B 0).map v)⟦(1 : ℤ)⟧' =
      (derivedSingleCochainComparison F P α 0 K ≫ (DerivedCategory.singleFunctor B 0).map w) ≫ δ')
    (hd : P.map d ≫ derivedSingleCochainComparison F P α 0 K ≫
      (DerivedCategory.singleFunctor B 0).map w = z ≫ ω)
    (hy : y ≫ ((DerivedCategory.singleFunctor B 0).map e.hom)⟦(1 : ℤ)⟧' = ω ≫ δ') :
    P.map ((d ≫ δ) ≫ ((DerivedCategory.singleFunctors A).shiftIso 1 (-1) 0 (by decide)).hom.app J) ≫
        derivedSingleCochainComparison F P α (-1) J ≫ (DerivedCategory.singleFunctor B (-1)).map (v ≫ e.inv) =
      z ≫ y ≫ ((DerivedCategory.singleFunctors B).shiftIso 1 (-1) 0 (by decide)).hom.app I := by
  have he := ((DerivedCategory.singleFunctors B).shiftIso 1 (-1) 0 (by decide)).hom.naturality e.hom
  change ((DerivedCategory.singleFunctor B 0).map e.hom)⟦(1 : ℤ)⟧' ≫ _ =
    _ ≫ (DerivedCategory.singleFunctor B (-1)).map e.hom at he
  rw [← cancel_mono ((DerivedCategory.singleFunctor B (-1)).map e.hom)]
  simp only [Category.assoc, ← Functor.map_comp, Iso.inv_hom_id, Category.comp_id]
  rw [← he, ← Category.assoc y, hy, P.map_comp, P.map_comp]
  simp only [Category.assoc]
  rw [derivedEvaluation_shift_one F P α J N v]
  have h := congrArg (fun f => P.map d ≫ f ≫
    ((DerivedCategory.singleFunctors B).shiftIso 1 (-1) 0 (by decide)).hom.app N) hn
  have h' := congrArg (fun f => f ≫ δ' ≫
    ((DerivedCategory.singleFunctors B).shiftIso 1 (-1) 0 (by decide)).hom.app N) hd
  simp only [Category.assoc] at h h'
  exact h.trans h'

end HodgeAtoms.Stack
