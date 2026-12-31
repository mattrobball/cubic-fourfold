module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback_tensor_product.tensor_factor
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.tensor_section
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback_public.rationalSectionPullback
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_map_iso
public import StacksFrontier.AlgebraicGeometry.Duality.KoszulRegularNormalExteriorPushforward
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child3
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.tensor_section.api
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_map_iso.api
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback.api.pullback_domain
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback_public.pullback.section_api.api
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback_tensor_power.module_pullback_type_unit
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback_tensor_power.rep_helpers
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback_tensor_power.nfold_congr_iso

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite

namespace HodgeAtoms.Stack

universe u

/-- The tensor comparison on representative sections at a fixed étale object. -/
theorem tensor_hrep_compare
    {X Y : StackInGroupoids.{u}} (φ : StackInGroupoids.Hom X Y)
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (A B : SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf
      (structureSheafCommRing Y.toSchPseudofunctor)))
    (fPts : dmFiniteTypeProperStacks.points X → dmFiniteTypeProperStacks.points Y)
    (hfPts : @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology X)
      (dmFiniteTypeProperStacks.pointsTopology Y) fPts)
    (hfPtsEq : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) X) (x : T),
      fPts (dmFiniteTypeProperStacks.pointOfScheme X T t x) =
        dmFiniteTypeProperStacks.pointOfScheme Y T (Pseudofunctor.StrongTrans.vcomp t φ) x)
    (hPullDense : ∀ D : Set (dmFiniteTypeProperStacks.points Y),
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology Y) D →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology Y) D →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology X) (fPts ⁻¹' D))
    (r : rationalSectionRepresentative Y
      ((SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison Y).inv).obj A))
    (q : rationalSectionRepresentative Y
      ((SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison Y).inv).obj B)) :
    let R := structureSheafCommRing Y.toSchPseudofunctor
    let S := structureSheafCommRing X.toSchPseudofunctor
    let ρ := inducedEtaleRingedToposMorphism φ hY hX
    let F := CategoryTheory.Sheaf.modulePullback R S ρ
    let fromY := SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison Y).inv
    let fromX := SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison X).inv
    let toX := SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison X).hom
    let toY := SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison Y).hom
    let A' := toY.obj (fromY.obj A)
    let B' := toY.obj (fromY.obj B)
    let RA := rationalSectionPullbackTarget φ hX hY (fromY.obj A)
    let RB := rationalSectionPullbackTarget φ hX hY (fromY.obj B)
    let AX := toX.obj RA
    let BX := toX.obj RB
    let P := TauCeti.SheafOfModules.tensorProduct R A B
    let PX := TauCeti.SheafOfModules.tensorProduct S AX BX
    let eYA := Stacks.SheafOfModules.restrictScalarsCompIsoOfCompEqId
      (structureSheafComparison Y).hom (structureSheafComparison Y).inv
      (structureSheafComparison Y).hom_inv_id A
    let eYB := Stacks.SheafOfModules.restrictScalarsCompIsoOfCompEqId
      (structureSheafComparison Y).hom (structureSheafComparison Y).inv
      (structureSheafComparison Y).hom_inv_id B
    let eYP := Stacks.SheafOfModules.restrictScalarsCompIsoOfCompEqId
      (structureSheafComparison Y).hom (structureSheafComparison Y).inv
      (structureSheafComparison Y).hom_inv_id P
    let eXA := Stacks.SheafOfModules.restrictScalarsCompIsoOfCompEqId
      (structureSheafComparison X).hom (structureSheafComparison X).inv
      (structureSheafComparison X).hom_inv_id (F.obj A')
    let eXB := Stacks.SheafOfModules.restrictScalarsCompIsoOfCompEqId
      (structureSheafComparison X).hom (structureSheafComparison X).inv
      (structureSheafComparison X).hom_inv_id (F.obj B')
    let eA := fromX.mapIso eXA.symm
    let eB := fromX.mapIso eXB.symm
    let τY (M N : SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf R)) :=
      (TauCeti.SheafOfModules.tensorProductIso R M N) ≪≫ (M.tensorUnderlyingIso N).symm
    let τX (M N : SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf S)) :=
      (TauCeti.SheafOfModules.tensorProductIso S M N) ≪≫ (M.tensorUnderlyingIso N).symm
    letI : F.Monoidal := CategoryTheory.Sheaf.modulePullbackMonoidal R S ρ
    let eP := fromX.mapIso
      (τX AX BX ≪≫
        ((eXA ≪≫ F.mapIso eYA) ⊗ᵢ (eXB ≪≫ F.mapIso eYB)) ≪≫
        Functor.Monoidal.μIso F A B ≪≫
        F.mapIso ((τY A B).symm ≪≫ eYP.symm))
    let mapRep {M N : SheafOfModules.{u + 1} (structureSheaf X.toSchPseudofunctor)}
        (ι : M ≅ N) (r : rationalSectionRepresentative X M) :
        rationalSectionRepresentative X N :=
      ⟨r.1,
        ⟨fun W => (ι.hom.val.app (op W.unop.1)).hom (r.2.1 (op W.unop)), by
          intro W W' g
          exact ((ConcreteCategory.congr_hom
            (ι.hom.val.naturality ((ObjectProperty.ι _).op.map g))
            (r.2.1 (op W.unop))).symm.trans
            (congrArg ((ι.hom.val.app (op W'.unop.1)).hom) (r.2.2 g)))⟩⟩
    let rP := tensorRepresentative hY A B r q
    let pP := rationalSectionRepresentative.pullback φ hX hY (fromY.obj P)
      fPts hfPts hfPtsEq hPullDense rP
    let pA := rationalSectionRepresentative.pullback φ hX hY (fromY.obj A)
      fPts hfPts hfPtsEq hPullDense r
    let pB := rationalSectionRepresentative.pullback φ hX hY (fromY.obj B)
      fPts hfPts hfPtsEq hPullDense q
    let rX := tensorRepresentative hX AX BX (mapRep eA pA) (mapRep eB pB)
    let hr : rX.1.1 ⊆ pA.1.1 ∩ pB.1.1 := by
      rw [tensorRepresentative_denseOpen hX AX BX (mapRep eA pA) (mapRep eB pB)]
    ∀ (W : (denseOpenEtaleSubcategory X rX.1)ᵒᵖ),
      let WA : (denseOpenEtaleSubcategory X pA.1)ᵒᵖ :=
        op ⟨W.unop.1, fun T fg x => (hr (W.unop.2 T fg x)).1⟩;
      let WB : (denseOpenEtaleSubcategory X pB.1)ᵒᵖ :=
        op ⟨W.unop.1, fun T fg x => (hr (W.unop.2 T fg x)).2⟩;
      let κ := ((eYA.hom ⊗ₘ eYB.hom) ≫ (τY A B).inv ≫ eYP.inv);
      let underS := SheafOfModules.toSheaf (TauCeti.SheafOfModules.ringCatSheaf S) ⋙
        sheafCompose (etaleTopology X.toSchPseudofunctor) (CategoryTheory.forget AddCommGrpCat.{u + 1});
      (eP.hom.val.app (op W.unop.1)).hom (rX.2.1 (op W.unop)) =
      (underS.map ((Functor.Monoidal.μIso F A' B').hom ≫ F.map κ)).hom.app (op W.unop.1)
        ((CategoryTheory.Sheaf.moduleTensorBilinearSheafMap S (F.obj A') (F.obj B')).hom.app
          (op W.unop.1) (pA.2.1 WA, pB.2.1 WB)) := by
  intro R S ρ F fromY fromX toX toY A' B' RA RB AX BX P PX eYA eYB eYP eXA eXB eA eB τY τX eP mapRep rP pP pA pB rX hr W WA WB κ underS
  have hWA : ∀ (T : Scheme.{u})
      (fg : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj T ⟶ (Opposite.unop W).1.V)
      (x : T),
      dmFiniteTypeProperStacks.pointOfScheme X T
        (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom fg.hom)
          (Opposite.unop W).1.v) x ∈ pA.1.1 := by
    intro T fg x
    exact (hr ((Opposite.unop W).2 T fg x)).1
  have hWB : ∀ (T : Scheme.{u})
      (fg : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj T ⟶ (Opposite.unop W).1.V)
      (x : T),
      dmFiniteTypeProperStacks.pointOfScheme X T
        (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom fg.hom)
          (Opposite.unop W).1.v) x ∈ pB.1.1 := by
    intro T fg x
    exact (hr ((Opposite.unop W).2 T fg x)).2
  let w := op (Opposite.unop W).1
  letI : F.Monoidal := CategoryTheory.Sheaf.modulePullbackMonoidal R S ρ
  have hrx := tensorRepresentative_sectionData_val_apply hX AX BX (mapRep eA pA)
    (mapRep eB pB) (Opposite.unop W).1 hWA hWB (Opposite.unop W).2
  refine (congrArg _ hrx).trans ?_
  change ((fromX.mapIso (τX AX BX ≪≫
          ((eXA ≪≫ F.mapIso eYA) ⊗ᵢ (eXB ≪≫ F.mapIso eYB)) ≪≫
          Functor.Monoidal.μIso F A B ≪≫
          F.mapIso ((τY A B).symm ≪≫ eYP.symm))).hom.val.app w).hom
          (tensorSectionValue S AX BX w ((eXA.inv.val.app w).hom (pA.2.1 WA))
            ((eXB.inv.val.app w).hom (pB.2.1 WB))) = _
  rw [restrictScalars_mapIso_comp3_hom_apply]
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
    Functor.Monoidal.μIso_hom, CategoryTheory.MonoidalCategory.tensorIso_hom]
  change (((τX AX BX).hom ≫ ((eXA.hom ≫ F.map eYA.hom) ⊗ₘ (eXB.hom ≫ F.map eYB.hom)) ≫
      Functor.LaxMonoidal.μ F A B ≫ F.map ((τY A B).inv ≫ eYP.inv)).val.app w).hom
      (tensorSectionValue S AX BX w ((eXA.inv.val.app w).hom (pA.2.1 WA))
        ((eXB.inv.val.app w).hom (pB.2.1 WB))) =
    (underS.map (Functor.LaxMonoidal.μ F A' B' ≫
      F.map ((eYA.hom ⊗ₘ eYB.hom) ≫ ((τY A B).inv ≫ eYP.inv)))).hom.app w
      ((CategoryTheory.Sheaf.moduleTensorBilinearSheafMap S (F.obj A') (F.obj B')).hom.app w
        (pA.2.1 WA, pB.2.1 WB))
  exact tensorSectionValue_compare S F eYA.hom eYB.hom ((τY A B).inv ≫ eYP.inv)
    eXA eXB w (pA.2.1 WA) (pB.2.1 WB)

end HodgeAtoms.Stack
