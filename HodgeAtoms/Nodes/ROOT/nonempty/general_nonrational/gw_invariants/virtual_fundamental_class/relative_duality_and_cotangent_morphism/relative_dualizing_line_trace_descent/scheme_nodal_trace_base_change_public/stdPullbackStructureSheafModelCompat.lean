module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.pullbackModelComparison
public import HodgeAtoms.Nodes.«def».SchemeDerivedStructureSheafUnit
public import StacksFrontier.AlgebraicGeometry.Duality.CompactGeneration.StructureSheafCompactObject
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.schemeDerivedPullbackIsoRingedSpace_fac.api
import HodgeAtoms.Nodes.«def».SchemeDerivedStructureSheafUnit.api.derivedPullbackStructureSheafIso_hom
import StacksFrontier.Homology.DerivedCategory.ModelComparisonQuotient
import StacksFrontier.Homology.DerivedCategory.ModelComparisonBaseChange
import StacksFrontier.Topology.Sheaves.Cohomology.DerivedPullback.Unconditional
import StacksFrontier.AlgebraicGeometry.DeRham.RelativePoincareDuality.DeRhamTrace.GradedTopPiece

public section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

attribute [local instance] HasDerivedCategory.standard

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

universe u

namespace HodgeAtoms

set_option quotPrecheck false in
local notation "G[" X "]" =>
  (Stacks.StacksDraft.DerivedModel.schemeModulesComparison X).functor

/-- The model comparison `stdPullbackModelIso g` intertwines the standard-model derived pullback
identification of the structure sheaf `derivedPullbackStructureSheafIso g` with the locally small
model identification `Stacks.Duality.derivedPullbackUnitIsoScheme g`. -/
@[blueprint "HodgeAtoms.stdPullbackModelIso_comp_derivedPullbackUnitIsoScheme"]
theorem stdPullbackModelIso_comp_derivedPullbackUnitIsoScheme
    {Y' Y : Scheme.{u}} (g : Y' ⟶ Y) :
    (stdPullbackModelIso g).hom.app (Scheme.Modules.derivedStructureSheaf Y) ≫
        (Stacks.Duality.derivedPullbackUnitIsoScheme g).hom =
      G[Y'].map (Scheme.Modules.derivedPullbackStructureSheafIso g).hom := by
  let φ := g.toLRSHom.toShHom
  let OY : Y.Modules := SheafOfModules.unit Y.ringCatSheaf
  let K : CochainComplex Y.Modules ℤ := (CochainComplex.singleFunctor Y.Modules 0).obj OY
  let Kh : HomotopyCategory Y.Modules (ComplexShape.up ℤ) :=
    (HomotopyCategory.quotient Y.Modules (ComplexShape.up ℤ)).obj K
  let K' : CochainComplex Y'.Modules ℤ :=
    ((Scheme.Modules.pullback g).mapHomologicalComplex (ComplexShape.up ℤ)).obj K
  let Bstd := Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback φ
  let Bloc := Stacks.Duality.derivedPullback g
  let QstdY := @DerivedCategory.Q Y.Modules _ _ (HasDerivedCategory.standard Y.Modules)
  let QlsY' := @DerivedCategory.Q Y'.Modules _ _
    (Stacks.AlgebraicGeometry.Scheme.Modules.hasDerivedCategory Y')
  let QhstdY := @DerivedCategory.Qh Y.Modules _ _ (HasDerivedCategory.standard Y.Modules)
  let QhstdY' := @DerivedCategory.Qh Y'.Modules _ _ (HasDerivedCategory.standard Y'.Modules)
  let QhlsY' := @DerivedCategory.Qh Y'.Modules _ _
    (Stacks.AlgebraicGeometry.Scheme.Modules.hasDerivedCategory Y')
  let qYstd := @DerivedCategory.quotientCompQhIso Y.Modules _ _ (HasDerivedCategory.standard _)
  let qY'std := @DerivedCategory.quotientCompQhIso Y'.Modules _ _ (HasDerivedCategory.standard _)
  let qYls := @DerivedCategory.quotientCompQhIso Y.Modules _ _
    (Stacks.AlgebraicGeometry.Scheme.Modules.hasDerivedCategory Y)
  let qY'ls := @DerivedCategory.quotientCompQhIso Y'.Modules _ _
    (Stacks.AlgebraicGeometry.Scheme.Modules.hasDerivedCategory Y')
  let sY := Stacks.StacksDraft.DerivedModel.shrinkComparisonQhIso Y.Modules
  let sY' := Stacks.StacksDraft.DerivedModel.shrinkComparisonQhIso Y'.Modules
  let compStd := (@Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullbackComparison
    _ _ φ (HasDerivedCategory.standard _) (HasDerivedCategory.standard _) inferInstance).app Kh
  let compLoc := (@Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullbackComparison
    _ _ φ (Stacks.Injectives.hasDerivedCategory_of_isGrothendieckAbelian.{u} _)
    (Stacks.Injectives.hasDerivedCategory_of_isGrothendieckAbelian.{u} _) inferInstance).app Kh
  let fac : ((Stacks.RingedSpaceModuleAdjunction.modulePullback φ).mapHomotopyCategory
        (ComplexShape.up ℤ)).obj Kh ⟶
      (HomotopyCategory.quotient Y'.Modules (ComplexShape.up ℤ)).obj K' :=
    ((Stacks.RingedSpaceModuleAdjunction.modulePullback φ).mapHomotopyCategoryFactors
      (ComplexShape.up ℤ)).hom.app K
  let singleMap : K' ⟶
      (CochainComplex.singleFunctor Y'.Modules 0).obj ((Scheme.Modules.pullback g).obj OY) :=
    ((HomologicalComplex.singleMapHomologicalComplex (Scheme.Modules.pullback g)
      (ComplexShape.up ℤ) 0).app OY).hom
  let unitMap : (CochainComplex.singleFunctor Y'.Modules 0).obj ((Scheme.Modules.pullback g).obj OY) ⟶
      (CochainComplex.singleFunctor Y'.Modules 0).obj (SheafOfModules.unit Y'.ringCatSheaf) :=
    (CochainComplex.singleFunctor Y'.Modules 0).map (Scheme.Modules.pullbackObjUnitIso g).hom
  -- Express the right-hand side via `schemeDerivedPullbackIsoRingedSpace_hom_app_comp`.
  have hRHS :
      G[Y'].map (Scheme.Modules.derivedPullbackStructureSheafIso g).hom =
        G[Y'].map ((schemeDerivedPullbackIsoRingedSpace g).hom.app (QstdY.obj K)) ≫
          G[Y'].map (Bstd.map (qYstd.inv.app K)) ≫
          G[Y'].map compStd ≫
          G[Y'].map (QhstdY'.map fac) ≫
          G[Y'].map (qY'std.hom.app K') ≫
          QlsY'.map singleMap ≫
          QlsY'.map unitMap := by
    rw [Scheme.Modules.derivedPullbackStructureSheafIso_hom g,
      ← schemeDerivedPullbackIsoRingedSpace_hom_app_comp g K]
    simp only [Stacks.AlgebraicGeometry.StandardModel.derivedPullbackComplexComparison,
      NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
      Functor.associator_hom_app, Functor.associator_inv_app, Category.id_comp,
      Functor.map_comp, Category.assoc]
    rfl
  -- Expand `(stdPullbackModelIso g).hom` and `(Stacks.Duality.derivedPullbackUnitIsoScheme g).hom`.
  have hstd :
      (stdPullbackModelIso g).hom.app (Scheme.Modules.derivedStructureSheaf Y) =
        G[Y'].map ((schemeDerivedPullbackIsoRingedSpace g).hom.app (QstdY.obj K)) ≫
          (Stacks.StacksDraft.DerivedModel.derivedPullbackModelIso φ).hom.app (QstdY.obj K) :=
    stdPullbackModelIso_hom_app g (Scheme.Modules.derivedStructureSheaf Y)
  have hunit :
      (Stacks.Duality.derivedPullbackUnitIsoScheme g).hom =
        Bloc.map (qYls.inv.app K) ≫
          compLoc ≫
          QhlsY'.map fac ≫
          qY'ls.hom.app K' ≫
          QlsY'.map singleMap ≫
          QlsY'.map unitMap := by
    change (@Stacks.Cohomology.DerivedPullbackUnit.derivedPullbackUnitIsoAtModel _ _ φ _ _
      (Stacks.Injectives.hasDerivedCategory_of_isGrothendieckAbelian.{u} _)
      (Stacks.Injectives.hasDerivedCategory_of_isGrothendieckAbelian.{u} _)).hom = _
    rw [@Stacks.Cohomology.DerivedPullbackUnit.derivedPullbackUnitIsoAtModel_hom _ _ φ _ _
      (Stacks.Injectives.hasDerivedCategory_of_isGrothendieckAbelian.{u} _)
      (Stacks.Injectives.hasDerivedCategory_of_isGrothendieckAbelian.{u} _)]
    simp only [Stacks.Cohomology.DerivedPullbackUnit.derivedPullbackSingleUnitIsoAtModel,
      Stacks.Cohomology.FlatSingleDerivedPullback.derivedPullbackSingleIsoAtModel,
      Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, asIso_hom, Iso.app_hom, Iso.app_inv,
      DerivedCategory.singleFunctorIsoCompQ_inv_app, Category.assoc]
    rw [@Stacks.DerivedCategory.singleFunctorIsoCompQh_hom_app
      (SheafOfModules.{u} (Stacks.structureSheafRing Y.toSheafedSpace)) _ _
      (Stacks.Injectives.hasDerivedCategory_of_isGrothendieckAbelian.{u} _) 0
      (SheafOfModules.unit (Stacks.structureSheafRing Y.toSheafedSpace))]
    have hid :
        𝟙 ((@DerivedCategory.singleFunctor
            (SheafOfModules.{u} (Stacks.structureSheafRing Y'.toSheafedSpace)) _ _
            (Stacks.Injectives.hasDerivedCategory_of_isGrothendieckAbelian.{u} _) 0).obj
          ((Stacks.RingedSpaceModuleAdjunction.modulePullback φ).obj
            (SheafOfModules.unit (Stacks.structureSheafRing Y.toSheafedSpace)))) ≫
          (@DerivedCategory.singleFunctor
            (SheafOfModules.{u} (Stacks.structureSheafRing Y'.toSheafedSpace)) _ _
            (Stacks.Injectives.hasDerivedCategory_of_isGrothendieckAbelian.{u} _) 0).map
            (Stacks.RingedSpaceModuleAdjunction.modulePullbackObjUnitIso φ).hom =
        (@DerivedCategory.singleFunctor
            (SheafOfModules.{u} (Stacks.structureSheafRing Y'.toSheafedSpace)) _ _
            (Stacks.Injectives.hasDerivedCategory_of_isGrothendieckAbelian.{u} _) 0).map
            (Stacks.RingedSpaceModuleAdjunction.modulePullbackObjUnitIso φ).hom :=
      Category.id_comp _
    have hunitHom :
        (Stacks.RingedSpaceModuleAdjunction.modulePullbackObjUnitIso φ).hom =
          (Scheme.Modules.pullbackObjUnitIso g).hom := by
      rw [Scheme.Modules.pullbackObjUnitIso_hom g]
      rfl
    have hsingleMap :
        (@DerivedCategory.singleFunctor
            (SheafOfModules.{u} (Stacks.structureSheafRing Y'.toSheafedSpace)) _ _
            (Stacks.Injectives.hasDerivedCategory_of_isGrothendieckAbelian.{u} _) 0).map
          (Stacks.RingedSpaceModuleAdjunction.modulePullbackObjUnitIso φ).hom =
        QlsY'.map unitMap := by
      have hnat := (@DerivedCategory.singleFunctorIsoCompQ Y'.Modules _ _
        (Stacks.AlgebraicGeometry.Scheme.Modules.hasDerivedCategory Y') 0).hom.naturality
        (Scheme.Modules.pullbackObjUnitIso g).hom
      rw [DerivedCategory.singleFunctorIsoCompQ_hom_app,
        DerivedCategory.singleFunctorIsoCompQ_hom_app] at hnat
      have h1 :
          (@DerivedCategory.singleFunctor Y'.Modules _ _
              (Stacks.AlgebraicGeometry.Scheme.Modules.hasDerivedCategory Y') 0).map
            (Scheme.Modules.pullbackObjUnitIso g).hom =
          QlsY'.map unitMap :=
        (@Category.comp_id (@DerivedCategory Y'.Modules _ _
            (Stacks.AlgebraicGeometry.Scheme.Modules.hasDerivedCategory Y')) _ _ _ _).symm.trans
          (hnat.trans (@Category.id_comp (@DerivedCategory Y'.Modules _ _
            (Stacks.AlgebraicGeometry.Scheme.Modules.hasDerivedCategory Y')) _ _ _ _))
      rw [hunitHom]
      exact h1
    rw [hid, hsingleMap]
    rfl
  -- Combine the middle comparison steps via `derivedPullbackModelIso_hom_app_comp` and
  -- `shrinkComparisonQhIso`.
  have hmid :
      (Stacks.StacksDraft.DerivedModel.derivedPullbackModelIso φ).hom.app (QstdY.obj K) ≫
          Bloc.map (qYls.inv.app K) ≫
          compLoc ≫
          QhlsY'.map fac ≫
          qY'ls.hom.app K' =
        G[Y'].map (Bstd.map (qYstd.inv.app K)) ≫
          G[Y'].map compStd ≫
          G[Y'].map (QhstdY'.map fac) ≫
          G[Y'].map (qY'std.hom.app K') := by
    have hqY : qYls.inv.app K = G[Y].map (qYstd.inv.app K) ≫ sY.inv.app Kh :=
      (Stacks.StacksDraft.DerivedModel.map_quotientCompQhIso_inv_app_comp_shrinkComparisonQhIso_inv_app
        Y.Modules K).symm
    have hnat1 :
        (Stacks.StacksDraft.DerivedModel.derivedPullbackModelIso φ).hom.app (QstdY.obj K) ≫
            Bloc.map (G[Y].map (qYstd.inv.app K)) =
          G[Y'].map (Bstd.map (qYstd.inv.app K)) ≫
            (Stacks.StacksDraft.DerivedModel.derivedPullbackModelIso φ).hom.app (QhstdY.obj Kh) :=
      ((Stacks.StacksDraft.DerivedModel.derivedPullbackModelIso φ).hom.naturality
        (qYstd.inv.app K)).symm
    have hcomp :
        (Stacks.StacksDraft.DerivedModel.derivedPullbackModelIso φ).hom.app (QhstdY.obj Kh) ≫
            Bloc.map (sY.inv.app Kh) ≫ compLoc =
          G[Y'].map compStd ≫
            sY'.inv.app (((Stacks.RingedSpaceModuleAdjunction.modulePullback φ).mapHomotopyCategory
              (ComplexShape.up ℤ)).obj Kh) :=
      Stacks.StacksDraft.DerivedModel.derivedPullbackModelIso_hom_app_comp φ Kh
    have hnat2 :
        sY'.inv.app (((Stacks.RingedSpaceModuleAdjunction.modulePullback φ).mapHomotopyCategory
              (ComplexShape.up ℤ)).obj Kh) ≫
            QhlsY'.map fac =
          G[Y'].map (QhstdY'.map fac) ≫
            sY'.inv.app ((HomotopyCategory.quotient Y'.Modules (ComplexShape.up ℤ)).obj K') :=
      (sY'.inv.naturality fac).symm
    have hqY' :
        sY'.inv.app ((HomotopyCategory.quotient Y'.Modules (ComplexShape.up ℤ)).obj K') ≫
            qY'ls.hom.app K' =
          G[Y'].map (qY'std.hom.app K') :=
      Stacks.StacksDraft.DerivedModel.shrinkComparisonQhIso_inv_app_quotient_comp Y'.Modules K'
    rw [hqY, Functor.map_comp]
    calc
      (Stacks.StacksDraft.DerivedModel.derivedPullbackModelIso φ).hom.app (QstdY.obj K) ≫
          (Bloc.map (G[Y].map (qYstd.inv.app K)) ≫ Bloc.map (sY.inv.app Kh)) ≫
          compLoc ≫ QhlsY'.map fac ≫ qY'ls.hom.app K'
          = ((Stacks.StacksDraft.DerivedModel.derivedPullbackModelIso φ).hom.app (QstdY.obj K) ≫
              Bloc.map (G[Y].map (qYstd.inv.app K))) ≫
            (Bloc.map (sY.inv.app Kh) ≫ compLoc) ≫
            QhlsY'.map fac ≫ qY'ls.hom.app K' := by
          simp only [Category.assoc]
      _ = G[Y'].map (Bstd.map (qYstd.inv.app K)) ≫
            ((Stacks.StacksDraft.DerivedModel.derivedPullbackModelIso φ).hom.app (QhstdY.obj Kh) ≫
              Bloc.map (sY.inv.app Kh) ≫ compLoc) ≫
            QhlsY'.map fac ≫ qY'ls.hom.app K' := by
          rw [hnat1]; simp only [Category.assoc]
      _ = G[Y'].map (Bstd.map (qYstd.inv.app K)) ≫
            G[Y'].map compStd ≫
            (sY'.inv.app (((Stacks.RingedSpaceModuleAdjunction.modulePullback φ).mapHomotopyCategory
                (ComplexShape.up ℤ)).obj Kh) ≫ QhlsY'.map fac) ≫
            qY'ls.hom.app K' := by
          rw [hcomp]; simp only [Category.assoc]
      _ = G[Y'].map (Bstd.map (qYstd.inv.app K)) ≫
            G[Y'].map compStd ≫
            G[Y'].map (QhstdY'.map fac) ≫
            (sY'.inv.app ((HomotopyCategory.quotient Y'.Modules (ComplexShape.up ℤ)).obj K') ≫
              qY'ls.hom.app K') := by
          rw [hnat2]; simp only [Category.assoc]
      _ = G[Y'].map (Bstd.map (qYstd.inv.app K)) ≫
            G[Y'].map compStd ≫
            G[Y'].map (QhstdY'.map fac) ≫
            G[Y'].map (qY'std.hom.app K') := by
          rw [hqY']
  rw [hstd, hunit, hRHS]
  calc
    (G[Y'].map ((schemeDerivedPullbackIsoRingedSpace g).hom.app (QstdY.obj K)) ≫
        (Stacks.StacksDraft.DerivedModel.derivedPullbackModelIso φ).hom.app (QstdY.obj K)) ≫
      (Bloc.map (qYls.inv.app K) ≫ compLoc ≫
        QhlsY'.map fac ≫ qY'ls.hom.app K' ≫ QlsY'.map singleMap ≫ QlsY'.map unitMap)
        = G[Y'].map ((schemeDerivedPullbackIsoRingedSpace g).hom.app (QstdY.obj K)) ≫
          ((Stacks.StacksDraft.DerivedModel.derivedPullbackModelIso φ).hom.app (QstdY.obj K) ≫
            Bloc.map (qYls.inv.app K) ≫ compLoc ≫
            QhlsY'.map fac ≫ qY'ls.hom.app K') ≫
          QlsY'.map singleMap ≫ QlsY'.map unitMap := by
        simp only [Category.assoc]
    _ = G[Y'].map ((schemeDerivedPullbackIsoRingedSpace g).hom.app (QstdY.obj K)) ≫
          (G[Y'].map (Bstd.map (qYstd.inv.app K)) ≫
            G[Y'].map compStd ≫
            G[Y'].map (QhstdY'.map fac) ≫
            G[Y'].map (qY'std.hom.app K')) ≫
          QlsY'.map singleMap ≫ QlsY'.map unitMap := by
        rw [hmid]
    _ = _ := by
        simp only [Category.assoc]

end HodgeAtoms
