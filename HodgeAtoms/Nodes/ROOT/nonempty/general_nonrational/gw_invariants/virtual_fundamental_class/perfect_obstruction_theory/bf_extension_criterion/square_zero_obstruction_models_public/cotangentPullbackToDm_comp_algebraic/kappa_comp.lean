module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.homotopy_augmentation_paste_helpers
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.ringed_topos_chart_cell_base_ring_paste
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.ringed_topos_cotangent_base_change_of_ring_paste

public noncomputable section

namespace HodgeAtoms.Stack

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local instance] _root_.Child1

universe u

local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)

set_option backward.isDefEq.respectTransparency false in
/-- For a pasted diagram of ringed-topos morphisms, the cotangent base-change
map for the composite square equals the pullback of the first base-change map
followed by the second. -/
theorem cotangentKappaComp
    {A B D S T U : SemiSimplexCategoryᵒᵖ ⥤ TauCeti.AlgebraicGeometry.Spaces.AlgSpace.{u}}
    (dA : A ⟶ S) (dB : B ⟶ T) (dC : D ⟶ U)
    (p : B ⟶ A) (p' : D ⟶ B) (pPa : D ⟶ A)
    (q : T ⟶ S) (q' : U ⟶ T) (qPa : U ⟶ S)
    (hp : pPa = p' ≫ p) (hq : qPa = q' ≫ q)
    (wP : p ≫ dA = dB ≫ q) (wP' : p' ≫ dB = dC ≫ q') (wPa : pPa ≫ dA = dC ≫ qPa)
    (δ : Sheaf.RingedToposMorphism.Iso ((Ringed dA).comp (Ringed pPa))
      ((Ringed qPa).comp (Ringed dC)))
    (δ₁ : Sheaf.RingedToposMorphism.Iso ((Ringed dA).comp (Ringed p))
      ((Ringed q).comp (Ringed dB)))
    (δ₂ : Sheaf.RingedToposMorphism.Iso ((Ringed dB).comp (Ringed p'))
      ((Ringed q').comp (Ringed dC)))
    (σP : Sheaf.RingedToposMorphism.Iso (Ringed pPa) ((Ringed p).comp (Ringed p')))
    (σQ : Sheaf.RingedToposMorphism.Iso (Ringed qPa) ((Ringed q).comp (Ringed q')))
    (hδ : δ.toGeometricIso.beta =
      @Functor.sheafPushforwardContinuousComp' _ _ _ _ _ _ _ _ _
        (SimplicialSpaceEtaleSite.pullbackFunctorCompIso dA pPa) (Type (u + 1)) _
        (SimplicialSpaceEtaleSite.topology S) (SimplicialSpaceEtaleSite.topology A)
        (SimplicialSpaceEtaleSite.topology D)
        (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism dA).1
        (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism pPa).1
        (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism (pPa ≫ dA)).1 ≪≫
        eqToIso (congrArg (fun m => (Ringed m).geometric.R) wPa) ≪≫
        (@Functor.sheafPushforwardContinuousComp' _ _ _ _ _ _ _ _ _
          (SimplicialSpaceEtaleSite.pullbackFunctorCompIso qPa dC) (Type (u + 1)) _
          (SimplicialSpaceEtaleSite.topology S) (SimplicialSpaceEtaleSite.topology U)
          (SimplicialSpaceEtaleSite.topology D)
          (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism qPa).1
          (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism dC).1
          (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism (dC ≫ qPa)).1).symm)
    (hδ₁ : δ₁.toGeometricIso.beta =
      @Functor.sheafPushforwardContinuousComp' _ _ _ _ _ _ _ _ _
        (SimplicialSpaceEtaleSite.pullbackFunctorCompIso dA p) (Type (u + 1)) _
        (SimplicialSpaceEtaleSite.topology S) (SimplicialSpaceEtaleSite.topology A)
        (SimplicialSpaceEtaleSite.topology B)
        (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism dA).1
        (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism p).1
        (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism (p ≫ dA)).1 ≪≫
        eqToIso (congrArg (fun m => (Ringed m).geometric.R) wP) ≪≫
        (@Functor.sheafPushforwardContinuousComp' _ _ _ _ _ _ _ _ _
          (SimplicialSpaceEtaleSite.pullbackFunctorCompIso q dB) (Type (u + 1)) _
          (SimplicialSpaceEtaleSite.topology S) (SimplicialSpaceEtaleSite.topology T)
          (SimplicialSpaceEtaleSite.topology B)
          (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism q).1
          (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism dB).1
          (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism (dB ≫ q)).1).symm)
    (hδ₂ : δ₂.toGeometricIso.beta =
      @Functor.sheafPushforwardContinuousComp' _ _ _ _ _ _ _ _ _
        (SimplicialSpaceEtaleSite.pullbackFunctorCompIso dB p') (Type (u + 1)) _
        (SimplicialSpaceEtaleSite.topology T) (SimplicialSpaceEtaleSite.topology B)
        (SimplicialSpaceEtaleSite.topology D)
        (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism dB).1
        (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism p').1
        (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism (p' ≫ dB)).1 ≪≫
        eqToIso (congrArg (fun m => (Ringed m).geometric.R) wP') ≪≫
        (@Functor.sheafPushforwardContinuousComp' _ _ _ _ _ _ _ _ _
          (SimplicialSpaceEtaleSite.pullbackFunctorCompIso q' dC) (Type (u + 1)) _
          (SimplicialSpaceEtaleSite.topology T) (SimplicialSpaceEtaleSite.topology U)
          (SimplicialSpaceEtaleSite.topology D)
          (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism q').1
          (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism dC).1
          (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism (dC ≫ q')).1).symm)
    (hσP : σP.toGeometricIso.beta =
      eqToIso (congrArg (fun m => (Ringed m).geometric.R) hp) ≪≫
        (@Functor.sheafPushforwardContinuousComp' _ _ _ _ _ _ _ _ _
          (SimplicialSpaceEtaleSite.pullbackFunctorCompIso p p') (Type (u + 1)) _
          (SimplicialSpaceEtaleSite.topology A) (SimplicialSpaceEtaleSite.topology B)
          (SimplicialSpaceEtaleSite.topology D)
          (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism p).1
          (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism p').1
          (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism (p' ≫ p)).1).symm)
    (hσQ : σQ.toGeometricIso.beta =
      eqToIso (congrArg (fun m => (Ringed m).geometric.R) hq) ≪≫
        (@Functor.sheafPushforwardContinuousComp' _ _ _ _ _ _ _ _ _
          (SimplicialSpaceEtaleSite.pullbackFunctorCompIso q q') (Type (u + 1)) _
          (SimplicialSpaceEtaleSite.topology S) (SimplicialSpaceEtaleSite.topology T)
          (SimplicialSpaceEtaleSite.topology U)
          (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism q).1
          (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism q').1
          (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism (q' ≫ q)).1).symm)
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf A)))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf B)))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf D)))] :
    (ringedToposPastedPullbackComp (Ringed p) (Ringed p') (Ringed pPa) σP).hom.app
        (ringedToposCotangentComplex.{u + 1} (Ringed dA)) ≫
      ringedToposCotangentBaseChange.{u + 1} (Ringed dA) (Ringed dC) (Ringed qPa) (Ringed pPa) δ =
    (CategoryTheory.Sheaf.ringedToposTotalLeftPullback _ _ (Ringed p')).map
        (ringedToposCotangentBaseChange.{u + 1} (Ringed dA) (Ringed dB) (Ringed q) (Ringed p) δ₁) ≫
      ringedToposCotangentBaseChange.{u + 1} (Ringed dB) (Ringed dC) (Ringed q') (Ringed p') δ₂ := by
  have hcell := RelativeDmCotangentPresentationMap.homotopyPasteChartCell dA dB dC p p' pPa
    q q' qPa hp hq wP wP' wPa δ δ₁ δ₂ σP σQ hδ hδ₁ hδ₂ hσP hσQ
  have hpaste := ringedToposCotangentBaseChange_of_ring_paste
    (ringedToposChartCellPastes_baseRingMap hcell)
  rw [hpaste, ← Category.assoc, Iso.hom_inv_id_app, Category.id_comp]

end HodgeAtoms.Stack
