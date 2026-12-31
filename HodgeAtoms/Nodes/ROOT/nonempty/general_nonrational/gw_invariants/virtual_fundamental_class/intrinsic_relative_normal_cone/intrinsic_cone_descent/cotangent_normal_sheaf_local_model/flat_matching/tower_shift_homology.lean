module
public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.AlgebraicGeometry.TopDegreeBaseChange.TopSingleProjection
import StacksFrontier.Homology.DerivedIndexing.SingleDegreeShift
import TauCeti.Algebra.Homology.HomotopyCategory.ShiftSequence

public section
open CategoryTheory DerivedCategory HomologicalComplex Stacks.TopSingleProjection
namespace HodgeAtoms.Stack
variable {E : Type*} [Category* E] [Abelian E]
set_option backward.isDefEq.respectTransparency false

/-- Taking homology in degree minus one identifies the shifted single complex with its degree-zero object. -/
theorem towerSingleShift_cochain (M : E) :
    let X := (CochainComplex.singleFunctor E 0).obj M
    HomologicalComplex.homologyMap
      (((CochainComplex.singleFunctors E).shiftIso 1 (-1) 0 (by decide)).hom.app M) (-1) ≫
        (singleObjHomologySelfIso (ComplexShape.up ℤ) (-1) M).hom =
    ((HomologicalComplex.homologyFunctor E (ComplexShape.up ℤ) 0).shiftIso 1 (-1) 0
      (by decide)).hom.app X ≫ (singleObjHomologySelfIso (ComplexShape.up ℤ) 0 M).hom := by
  intro X
  apply (cancel_epi ((X⟦(1 : ℤ)⟧).homologyπ (-1))).mp
  erw [homologyπ_naturality_assoc, homologyπ_singleObjHomologySelfIso_hom,
    CochainComplex.homologyπ_homologyFunctor_shiftIso_hom_app_assoc,
    homologyπ_singleObjHomologySelfIso_hom, singleObjCyclesSelfIso_hom,
    singleObjCyclesSelfIso_hom, cyclesMap_i_assoc, CochainComplex.shiftCyclesIso_hom_iCycles_assoc]
  rw [Stacks.DerivedIndexing.singleFunctors_shiftIso_hom_app_f _ _ _ _ _ _ _ rfl]
  simp only [eqToHom_refl]
  rfl

variable [HasDerivedCategory E]

/-- On a derived single object the homology shift and the shift of the single functor induce the same identification. -/
theorem towerSingleShift_homology (M : E) :
    (DerivedCategory.homologyFunctor E (-1)).map
      (((DerivedCategory.singleFunctors E).shiftIso 1 (-1) 0 (by decide)).hom.app M) ≫
        (singleFunctorCompHomologyFunctorIso E (-1)).hom.app M =
    ((DerivedCategory.homologyFunctor E 0).shiftIso 1 (-1) 0 (by decide)).hom.app
      ((DerivedCategory.singleFunctor E 0).obj M) ≫
        (singleFunctorCompHomologyFunctorIso E 0).hom.app M := by
  let X := (CochainComplex.singleFunctor E 0).obj M
  let f := ((CochainComplex.singleFunctors E).shiftIso 1 (-1) 0 (by decide)).hom.app M
  let H := DerivedCategory.homologyFunctor E (-1)
  have h : ((DerivedCategory.singleFunctors E).shiftIso 1 (-1) 0 (by decide)).hom.app M =
      (Q.commShiftIso (1 : ℤ)).inv.app X ≫ Q.map f := by
    simp [DerivedCategory.singleFunctors, SingleFunctors.postcomp, X, f]
  have ht := shiftMap_homologyFunctor_map_Q (L := X) (n := 1) (𝟙 (X⟦(1 : ℤ)⟧)) (-1) 0 (by decide)
  simp only [ShiftedHom.map, Functor.shiftMap] at ht
  erw [CategoryTheory.Functor.map_id, Category.id_comp, CategoryTheory.Functor.map_id, Category.id_comp] at ht
  apply (cancel_epi (H.map ((Q.commShiftIso (1 : ℤ)).hom.app X))).mp
  rw [h, ← Category.assoc, ← Functor.map_comp, Iso.hom_inv_id_app_assoc]
  erw [singleFunctorCompHomologyFunctorIso_hom_app, singleFunctorCompHomologyFunctorIso_hom_app,
    homologyFunctorFactors_hom_naturality_assoc, ← Category.assoc (H.map _), ht]
  rw [Category.assoc, Category.assoc, Iso.inv_hom_id_app_assoc]
  exact congrArg (fun z => (homologyFunctorFactors E (-1)).hom.app (X⟦(1 : ℤ)⟧) ≫ z)
    (towerSingleShift_cochain M)

/-- Projection of a shifted morphism onto a degree-zero object reads as the corresponding map to the degree minus one single object. -/
theorem towerProjection_homology
    {I : DerivedCategory E} {X : CochainComplex E ℤ} {M : E}
    (d : I ⟶ (Q.obj X)⟦(1 : ℤ)⟧)
    (p : X ⟶ (CochainComplex.singleFunctor E 0).obj M) :
    (DerivedCategory.homologyFunctor E 0).shiftMap d (-1) 0 (by decide) ≫
      (homologyFunctorFactors E 0).hom.app X ≫ homologyMap p 0 ≫
        (singleObjHomologySelfIso (ComplexShape.up ℤ) 0 M).hom =
    (DerivedCategory.homologyFunctor E (-1)).map
      (d ≫ (QToSingle p)⟦(1 : ℤ)⟧' ≫
        ((DerivedCategory.singleFunctors E).shiftIso 1 (-1) 0 (by decide)).hom.app M) ≫
        (singleFunctorCompHomologyFunctorIso E (-1)).hom.app M := by
  erw [← homologyMap_QToSingle p, ← Category.assoc, ← Functor.shiftMap_comp (DerivedCategory.homologyFunctor E 0) d (QToSingle p) (-1) 0 (by decide)]
  rw [← Category.assoc, Functor.map_comp, Category.assoc, towerSingleShift_homology]
  simp only [Functor.shiftMap, Category.assoc]
  rfl

end HodgeAtoms.Stack
