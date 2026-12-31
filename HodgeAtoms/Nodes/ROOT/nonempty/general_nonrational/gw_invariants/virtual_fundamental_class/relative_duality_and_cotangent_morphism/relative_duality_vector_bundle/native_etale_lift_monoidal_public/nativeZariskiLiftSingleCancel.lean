module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.nativeZariskiLiftUnitSquare

public noncomputable section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.SchemeEtaleZariski HodgeAtoms.Stack
open CategoryTheory.Sheaf MonoidalCategory MonoidalClosed HomologicalComplex
open scoped MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local instance] TauCeti.SheafOfModules.monoidalPreadditive
attribute [local instance] TauCeti.SheafOfModules.monoidalCategory
attribute [local instance] TauCeti.SheafOfModules.monoidalClosed

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace HodgeAtoms

namespace NativeZariskiLiftAssembly

variable (T : Scheme.{0})

/-- Degree-zero cancellation for the unit comparison of the descended monoidal structure:
`ε₀` composed with the degree-zero single map and the canonical single-functor comparison of
the sheafification unit is the identity. -/
theorem descendedMonoidal_singleCancelUnit
    (ε₀ : HomologicalComplex.tensorUnit
        (SheafOfModules.{1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{0, 1} T).1))
        (ComplexShape.up ℤ) ⟶
      ((nativeZariskiModuleLift T).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (HomologicalComplex.tensorUnit T.Modules (ComplexShape.up ℤ)))
    (h0 : (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (0 : ℤ)
          (𝟙_ (SheafOfModules.{1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{0, 1} T).1)))).inv ≫
        ε₀.f 0 =
      (TauCeti.SheafOfModules.sheafificationUnitIso (zariskiLiftedCommRingSheaf.{0, 1} T).1).inv ≫
        (nativeZariskiModuleLift T).map
          (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (0 : ℤ) (𝟙_ T.Modules)).inv) :
    ε₀ ≫ (HomologicalComplex.singleMapHomologicalComplex (nativeZariskiModuleLift T)
          (ComplexShape.up ℤ) (0 : ℤ)).hom.app (𝟙_ T.Modules) ≫
        (CochainComplex.singleFunctor
          (SheafOfModules.{1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{0, 1} T).1))
          (0 : ℤ)).map
          (TauCeti.SheafOfModules.sheafificationUnitIso (zariskiLiftedCommRingSheaf.{0, 1} T).1).hom =
      𝟙 _ := by
  classical
  let R := (zariskiLiftedCommRingSheaf.{0, 1} T).1
  let A := T.Modules
  let Mz := SheafOfModules.{1} (ringCatSheaf R)
  let F := nativeZariskiModuleLift T
  let sT := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (0 : ℤ) (𝟙_ A)
  let sZ := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (0 : ℤ) (𝟙_ Mz)
  let bF := (HomologicalComplex.singleMapHomologicalComplex F
    (ComplexShape.up ℤ) (0 : ℤ)).hom.app (𝟙_ A)
  let u : F.obj (𝟙_ A) ≅ 𝟙_ Mz := TauCeti.SheafOfModules.sheafificationUnitIso R
  apply HomologicalComplex.from_single_hom_ext (j := (0 : ℤ))
  simp only [HomologicalComplex.comp_f, HomologicalComplex.id_f]
  rw [HomologicalComplex.singleMapHomologicalComplex_hom_app_self]
  have hmap : ((CochainComplex.singleFunctor Mz (0 : ℤ)).map u.hom).f 0 =
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (0 : ℤ)
        (F.obj (𝟙_ A))).hom ≫ u.hom ≫ sZ.inv := by
    change ((HomologicalComplex.single Mz (ComplexShape.up ℤ) (0 : ℤ)).map u.hom).f 0 =
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (0 : ℤ)
        (F.obj (𝟙_ A))).hom ≫ u.hom ≫ sZ.inv
    rw [HomologicalComplex.single_map_f_self]
  rw [hmap]
  simp only [Category.assoc]
  apply (cancel_epi sZ.inv).mp
  calc
    sZ.inv ≫ (ε₀.f 0 ≫ F.map sT.hom ≫ u.hom ≫ sZ.inv)
        = (sZ.inv ≫ ε₀.f 0) ≫ F.map sT.hom ≫ u.hom ≫ sZ.inv := by
            simp only [Category.assoc]
    _ = (u.inv ≫ F.map sT.inv) ≫ F.map sT.hom ≫ u.hom ≫ sZ.inv := by rw [h0]
    _ = sZ.inv := by
            have hcompT : F.map sT.inv ≫ F.map sT.hom = 𝟙 _ := by
              rw [← CategoryTheory.Functor.map_comp, sT.inv_hom_id,
                CategoryTheory.Functor.map_id]
            have hstep : F.map sT.inv ≫
                (F.map sT.hom ≫ (u.hom ≫ sZ.inv)) =
                (F.map sT.inv ≫ F.map sT.hom) ≫ (u.hom ≫ sZ.inv) :=
              (Category.assoc (F.map sT.inv) (F.map sT.hom)
                (u.hom ≫ sZ.inv)).symm
            calc
              (u.inv ≫ F.map sT.inv) ≫ F.map sT.hom ≫ u.hom ≫ sZ.inv
                  = u.inv ≫ (F.map sT.inv ≫
                      (F.map sT.hom ≫ (u.hom ≫ sZ.inv))) := by
                      simp only [Category.assoc]
              _ = u.inv ≫
                    ((F.map sT.inv ≫ F.map sT.hom) ≫ (u.hom ≫ sZ.inv)) := by
                    rw [hstep]
              _ = sZ.inv := by
                    rw [hcompT, Category.id_comp, ← Category.assoc,
                      u.inv_hom_id, Category.id_comp]
    _ = sZ.inv ≫ 𝟙 _ := by rw [Category.comp_id]

end NativeZariskiLiftAssembly

end HodgeAtoms
