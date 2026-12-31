module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.Algebra.Homology.Single
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.DerivedCategory.Basic

public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms

namespace NativeZariskiLiftAssembly

/-- Single-cochain cancellation in any category: if two monoidal units satisfy
`εF ≫ ηF = 1`, a degree-zero cochain relation holds, then the composite of the single
map, the single-Map comparison, and the map induced on the single complex by `ηF` is the
identity. -/
theorem cochainSingleCancel
    {A B : Type*} [Category A] [Category B]
    [HasZeroMorphisms A] [HasZeroMorphisms B]
    [HasZeroObject A] [HasZeroObject B]
    (F : A ⥤ B) [F.PreservesZeroMorphisms]
    (X_A : A) (X_B : B)
    (εF : X_B ⟶ F.obj X_A) (ηF : F.obj X_A ⟶ X_B)
    (hεη : εF ≫ ηF = 𝟙 X_B)
    (v : (HomologicalComplex.single B (ComplexShape.up ℤ) 0).obj X_B ⟶
      (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((HomologicalComplex.single A (ComplexShape.up ℤ) 0).obj X_A))
    (hv : (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (0 : ℤ) X_B).inv ≫
        v.f 0 =
      εF ≫ F.map (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (0 : ℤ) X_A).inv) :
    v ≫ (HomologicalComplex.singleMapHomologicalComplex F
        (ComplexShape.up ℤ) (0 : ℤ)).hom.app X_A ≫
      (HomologicalComplex.single B (ComplexShape.up ℤ) 0).map ηF = 𝟙 _ := by
  apply HomologicalComplex.from_single_hom_ext (j := (0 : ℤ))
  simp only [HomologicalComplex.comp_f, HomologicalComplex.id_f]
  rw [HomologicalComplex.singleMapHomologicalComplex_hom_app_self]
  have hmap : ((HomologicalComplex.single B (ComplexShape.up ℤ) 0).map ηF).f 0 =
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (0 : ℤ) (F.obj X_A)).hom ≫ ηF ≫
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (0 : ℤ) X_B).inv := by
    rw [HomologicalComplex.single_map_f_self]
  rw [hmap]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  apply (cancel_epi
    (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (0 : ℤ) X_B).inv).mp
  calc
    (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (0 : ℤ) X_B).inv ≫
        (v.f 0 ≫ F.map (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (0 : ℤ) X_A).hom ≫
          ηF ≫ (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (0 : ℤ) X_B).inv)
        = ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (0 : ℤ) X_B).inv ≫ v.f 0) ≫
            F.map (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (0 : ℤ) X_A).hom ≫
              ηF ≫ (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (0 : ℤ) X_B).inv := by
          simp only [Category.assoc]
    _ = (εF ≫ F.map
            (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (0 : ℤ) X_A).inv) ≫
          F.map (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (0 : ℤ) X_A).hom ≫
            ηF ≫ (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (0 : ℤ) X_B).inv := by
          rw [hv]
    _ = (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (0 : ℤ) X_B).inv := by
        have hcompZ : F.map
              (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (0 : ℤ) X_A).inv ≫
            F.map (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (0 : ℤ) X_A).hom =
              𝟙 _ := by
          rw [← Functor.map_comp,
            (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (0 : ℤ) X_A).inv_hom_id]
          exact F.map_id X_A
        calc
          (εF ≫ F.map
                (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (0 : ℤ) X_A).inv) ≫
              F.map (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (0 : ℤ) X_A).hom ≫
                ηF ≫ (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (0 : ℤ) X_B).inv
              = εF ≫ ((F.map
                    (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (0 : ℤ) X_A).inv ≫
                  F.map (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (0 : ℤ) X_A).hom) ≫
                    (ηF ≫ (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (0 : ℤ) X_B).inv)) := by
                simp only [Category.assoc]
          _ = εF ≫ (𝟙 _ ≫ (ηF ≫
                (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (0 : ℤ) X_B).inv)) := by
                rw [hcompZ]
          _ = (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (0 : ℤ) X_B).inv := by
                rw [Category.id_comp]
                rw [← Category.assoc]
                rw [hεη, Category.id_comp]
    _ = (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (0 : ℤ) X_B).inv ≫ 𝟙 _ := by
        rw [Category.comp_id]

/-- Transport of a cochain-level cancellation along the localization functor. -/
theorem derivedCancel_of_cochain
    {A D : Type*} [Category A] [Category D] [Abelian A] [HasDerivedCategory A]
    {X Y Z : HomologicalComplex A (ComplexShape.up ℤ)}
    (Q : HomologicalComplex A (ComplexShape.up ℤ) ⥤ D)
    (v : X ⟶ Y) (bB : Y ⟶ Z) (cEta : Z ⟶ X)
    (sEta : Q.obj Z ⟶ Q.obj X)
    (hs : sEta = Q.map cEta)
    (hv : v ≫ bB ≫ cEta = 𝟙 X) :
    Q.map v ≫ Q.map bB ≫ sEta = 𝟙 (Q.obj X) := by
  calc
    Q.map v ≫ Q.map bB ≫ sEta = Q.map v ≫ Q.map bB ≫ Q.map cEta := by rw [hs]
    _ = Q.map (v ≫ bB ≫ cEta) := by simp only [← Functor.map_comp]
    _ = 𝟙 _ := by
        rw [hv]
        exact Q.map_id X

/-- Composition calculation for the canonical unit normalization: combining a unit comparison
with a monoidal functor `H`, a pullback unit square, and naturality of the single-pullback
comparison. -/
theorem canonicalUnit_comp_calc
    {B C : Type*} [Category B] [Category C] (H : B ⥤ C)
    {b0 b1 b2 a3 a4 : B} {U X4 X5 V : C}
    (dInv : b0 ⟶ b1) (etaD : b1 ⟶ b2)
    (gF : b0 ⟶ a3) (SZm : a3 ⟶ a4) (tZinv : a4 ⟶ b2)
    (etaH : H.obj b2 ⟶ U) (tE : U ⟶ V)
    (rM : H.obj a4 ⟶ X4) (sEta : X4 ⟶ V)
    (rF : H.obj a3 ⟶ X5) (SEbu : X5 ⟶ X4)
    (target : H.obj b0 ⟶ V)
    (hDmap : H.map dInv ≫ H.map etaD = H.map gF ≫ H.map SZm ≫ H.map tZinv)
    (hH : H.map tZinv ≫ etaH ≫ tE = rM ≫ sEta)
    (hnat : H.map SZm ≫ rM = rF ≫ SEbu)
    (hStruct : target = H.map gF ≫ rF ≫ SEbu ≫ sEta) :
    H.map dInv ≫ (H.map etaD ≫ etaH) ≫ tE = target := by
  calc
    H.map dInv ≫ (H.map etaD ≫ etaH) ≫ tE
        = (H.map dInv ≫ H.map etaD) ≫ (etaH ≫ tE) := by
          simp only [Category.assoc]
    _ = (H.map gF ≫ H.map SZm ≫ H.map tZinv) ≫ (etaH ≫ tE) := by rw [hDmap]
    _ = H.map gF ≫ H.map SZm ≫ (H.map tZinv ≫ etaH ≫ tE) := by
          simp only [Category.assoc]
    _ = H.map gF ≫ H.map SZm ≫ (rM ≫ sEta) := by rw [hH]
    _ = H.map gF ≫ (H.map SZm ≫ rM) ≫ sEta := by
          simp only [Category.assoc]
    _ = H.map gF ≫ (rF ≫ SEbu) ≫ sEta := by rw [hnat]
    _ = H.map gF ≫ rF ≫ SEbu ≫ sEta := by
          simp only [Category.assoc]
    _ = target := hStruct.symm

end NativeZariskiLiftAssembly

end HodgeAtoms
