module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.IsCanonicalNativeZariskiLiftMonoidal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.nativeZariskiLiftUnitSquare
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.nativeZariskiLiftSingleCancel
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.nativeZariskiLiftCanonicalApi.api
import TauCeti.Algebra.Homology.HomotopyCategory.Functor
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor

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
attribute [local instance] HodgeAtoms.SchemeEtaleZariski.zariskiHasDerivedCategory

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace HodgeAtoms

namespace NativeZariskiLiftAssembly

variable (T : Scheme.{0})

/-- The derived unit square for the descended monoidal structure: the inverse of the
scheme derived tensor unit isomorphism, followed by the oplax unit of the descended monoidal
structure and the degree-zero quotient comparison, equals the canonical single-functor
comparison of the sheafification unit. -/
theorem descendedMonoidal_derivedUnit :
    (nativeZariskiDerivedLift T).map (schemeDerivedTensorUnitIso T).inv ≫
      @Functor.OplaxMonoidal.η (DerivedCategory T.Modules) inferInstance (schemeDerivedMonoidal T)
        (DerivedCategory
          (SheafOfModules.{1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{0, 1} T).1)))
        inferInstance (derived_monoidal_structure (zariskiLiftedCommRingSheaf.{0, 1} T).1)
        (nativeZariskiDerivedLift T)
        (descendedMonoidal T).toOplaxMonoidal ≫
      (DerivedCategory.quotientCompQhIso
          (SheafOfModules.{1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{0, 1} T).1))).hom.app
        (HomologicalComplex.tensorUnit
          (SheafOfModules.{1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{0, 1} T).1))
          (ComplexShape.up ℤ)) =
    ((nativeZariskiModuleLift T).mapDerivedCategorySingleFunctor (0 : ℤ)).hom.app (𝟙_ (T.Modules)) ≫
      (DerivedCategory.singleFunctor
          (SheafOfModules.{1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{0, 1} T).1))
          (0 : ℤ)).map
        (TauCeti.SheafOfModules.sheafificationUnitIso
          (zariskiLiftedCommRingSheaf.{0, 1} T).1).hom := by
  classical
  let R := (zariskiLiftedCommRingSheaf.{0, 1} T).1
  let A := T.Modules
  let Mz := SheafOfModules.{1} (ringCatSheaf R)
  let F := nativeZariskiModuleLift T
  let D := nativeZariskiDerivedLift T
  let UA := HomologicalComplex.tensorUnit A (ComplexShape.up ℤ)
  let UZ := HomologicalComplex.tensorUnit Mz (ComplexShape.up ℤ)
  let _ : HasDerivedCategory.{1} Mz := zariskiHasDerivedCategory T
  let _ : MonoidalCategory (DerivedCategory A) := schemeDerivedMonoidal T
  let _ : MonoidalCategory (DerivedCategory Mz) := derived_monoidal_structure R
  let _ : D.Monoidal := descendedMonoidal T
  have hExact : F.Additive ∧ Limits.PreservesFiniteLimits F ∧
      Limits.PreservesFiniteColimits F := by
    simpa only [F] using nativeZariskiModuleLift_exact T
  let _ : F.Additive := hExact.1
  let _ : Limits.PreservesFiniteLimits F := hExact.2.1
  let _ : Limits.PreservesFiniteColimits F := hExact.2.2
  let u : F.obj (𝟙_ A) ≅ 𝟙_ Mz := TauCeti.SheafOfModules.sheafificationUnitIso R
  let sT := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (0 : ℤ) (𝟙_ A)
  let sZ := HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (0 : ℤ) (𝟙_ Mz)
  let bF := (HomologicalComplex.singleMapHomologicalComplex F
    (ComplexShape.up ℤ) (0 : ℤ)).hom.app (𝟙_ A)
  let tT := schemeDerivedTensorUnitIso T
  let tZ := (DerivedCategory.quotientCompQhIso Mz).app UZ
  let gF := (F.mapDerivedCategorySingleFunctor (0 : ℤ)).hom.app (𝟙_ A)
  obtain ⟨ε₀, h0, hderiv⟩ := descendedMonoidal_ε₀ T
  have h0' : sZ.inv ≫ ε₀.f 0 = u.inv ≫ F.map sT.inv := h0
  -- Degree-zero cancellation: ε₀ is inverse to the canonical single-map unit.
  have hsingle : ε₀ ≫ bF ≫ (CochainComplex.singleFunctor Mz (0 : ℤ)).map u.hom = 𝟙 _ :=
    HodgeAtoms.NativeZariskiLiftAssembly.descendedMonoidal_singleCancelUnit T ε₀ h0'
  -- Expand the single-functor comparison into the factorization comparison and the single map.
  have hgF : gF = F.mapDerivedCategoryFactors.hom.app UA ≫ DerivedCategory.Q.map bF := by
    dsimp only [gF]
    rw [CategoryTheory.Functor.mapDerivedCategorySingleFunctor_hom_app]
    simp only [DerivedCategory.singleFunctorIsoCompQ_hom_app,
      DerivedCategory.singleFunctorIsoCompQ_inv_app, CategoryTheory.Functor.map_id,
      Category.id_comp, Category.comp_id, bF, UA, A]
  have hSmap : (DerivedCategory.singleFunctor Mz (0 : ℤ)).map u.hom =
      DerivedCategory.Q.map ((CochainComplex.singleFunctor Mz (0 : ℤ)).map u.hom) := rfl
  have hderiv' : (Functor.LaxMonoidal.ε D ≫ D.map tT.hom) ≫
      F.mapDerivedCategoryFactors.hom.app UA = tZ.hom ≫ DerivedCategory.Q.map ε₀ := by
    dsimp only [D, F, tT, UA, UZ, tZ, A, R, Mz]
    simpa only [Category.assoc, CategoryTheory.Iso.app_hom] using hderiv
  -- Derived unit square reduced to the module-level single-cancellation above.
  have hD : D.map tT.inv ≫ Functor.OplaxMonoidal.η D ≫ tZ.hom =
      gF ≫ (DerivedCategory.singleFunctor Mz (0 : ℤ)).map u.hom := by
    let P0 := Functor.LaxMonoidal.ε D ≫ D.map tT.hom
    have hL : P0 ≫ (D.map tT.inv ≫ Functor.OplaxMonoidal.η D ≫ tZ.hom) = tZ.hom := by
      have hmapD : D.map tT.hom ≫ D.map tT.inv = 𝟙 _ := by
        rw [← CategoryTheory.Functor.map_comp, tT.hom_inv_id,
          CategoryTheory.Functor.map_id]
      calc
        P0 ≫ (D.map tT.inv ≫ Functor.OplaxMonoidal.η D ≫ tZ.hom)
            = Functor.LaxMonoidal.ε D ≫
                (D.map tT.hom ≫ (D.map tT.inv ≫
                  (Functor.OplaxMonoidal.η D ≫ tZ.hom))) := by
                simp only [P0, Category.assoc]
        _ = Functor.LaxMonoidal.ε D ≫
              ((D.map tT.hom ≫ D.map tT.inv) ≫
                (Functor.OplaxMonoidal.η D ≫ tZ.hom)) := by
              rw [(Category.assoc (D.map tT.hom) (D.map tT.inv)
                (Functor.OplaxMonoidal.η D ≫ tZ.hom)).symm]
        _ = Functor.LaxMonoidal.ε D ≫
              (𝟙 _ ≫ (Functor.OplaxMonoidal.η D ≫ tZ.hom)) := by rw [hmapD]
        _ = tZ.hom := by
              rw [Category.id_comp]
              exact Functor.Monoidal.ε_η_assoc D tZ.hom
    have hR : P0 ≫ (gF ≫ (DerivedCategory.singleFunctor Mz (0 : ℤ)).map u.hom) = tZ.hom := by
      calc
        P0 ≫ (gF ≫ (DerivedCategory.singleFunctor Mz (0 : ℤ)).map u.hom)
            = ((Functor.LaxMonoidal.ε D ≫ D.map tT.hom) ≫
                F.mapDerivedCategoryFactors.hom.app UA) ≫
                (DerivedCategory.Q.map bF ≫
                  (DerivedCategory.singleFunctor Mz (0 : ℤ)).map u.hom) := by
                rw [hgF]
                simp only [P0, Category.assoc]
        _ = (tZ.hom ≫ DerivedCategory.Q.map ε₀) ≫
              (DerivedCategory.Q.map bF ≫
                (DerivedCategory.singleFunctor Mz (0 : ℤ)).map u.hom) := by
                rw [hderiv']
        _ = tZ.hom ≫ DerivedCategory.Q.map
              (ε₀ ≫ bF ≫ (CochainComplex.singleFunctor Mz (0 : ℤ)).map u.hom) := by
                rw [hSmap]
                simp only [Category.assoc, ← Functor.map_comp]
        _ = tZ.hom := by
                rw [hsingle, CategoryTheory.Functor.map_id, Category.comp_id]
    let _ : IsIso P0 := by
      dsimp only [P0]
      infer_instance
    exact (cancel_epi P0).mp (hL.trans hR.symm)
  exact hD

end NativeZariskiLiftAssembly

end HodgeAtoms
