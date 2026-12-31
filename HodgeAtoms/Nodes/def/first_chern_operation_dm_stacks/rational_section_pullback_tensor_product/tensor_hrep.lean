module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback_tensor_product.tensor_hrep_pointwise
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

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite

namespace HodgeAtoms.Stack

universe u

/-- Pullback of a tensor of two rational section germs, computed on representatives. -/
theorem tensorRationalSection_pullback_of_rep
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
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology X) (fPts ⁻¹' D)) :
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
    ∀ (r : rationalSectionRepresentative Y (fromY.obj A))
      (q : rationalSectionRepresentative Y (fromY.obj B)),
      rationalSectionPullback φ hX hY (fromY.obj P) fPts hfPts hfPtsEq hPullDense
          (tensorRationalSection hY A B (rationalSection.mk r) (rationalSection.mk q)) =
        rationalSectionMapIso eP
          (tensorRationalSection hX AX BX
            (rationalSectionMapIso eA
              (rationalSectionPullback φ hX hY (fromY.obj A) fPts hfPts hfPtsEq hPullDense
                (rationalSection.mk r)))
            (rationalSectionMapIso eB
              (rationalSectionPullback φ hX hY (fromY.obj B) fPts hfPts hfPtsEq hPullDense
                (rationalSection.mk q)))) := by
  intro R S ρ F fromY fromX toX toY A' B' RA RB AX BX P PX eYA eYB eYP eXA eXB eA eB τY τX eP r q
  letI : F.Monoidal := CategoryTheory.Sheaf.modulePullbackMonoidal R S ρ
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
  have hpbMk {N : SheafOfModules.{u + 1} (structureSheaf Y.toSchPseudofunctor)}
      (r : rationalSectionRepresentative Y N) :
      rationalSectionPullback φ hX hY N fPts hfPts hfPtsEq hPullDense
          (rationalSection.mk r) =
        rationalSection.mk
          (rationalSectionRepresentative.pullback φ hX hY N fPts hfPts hfPtsEq hPullDense r) := by
    rw [rationalSectionPullback.eq_def]
    exact rationalSection.lift_mk _ _ r
  let rP := tensorRepresentative hY A B r q
  let pP := rationalSectionRepresentative.pullback φ hX hY (fromY.obj P)
    fPts hfPts hfPtsEq hPullDense rP
  let pA := rationalSectionRepresentative.pullback φ hX hY (fromY.obj A)
    fPts hfPts hfPtsEq hPullDense r
  let pB := rationalSectionRepresentative.pullback φ hX hY (fromY.obj B)
    fPts hfPts hfPtsEq hPullDense q
  let rX := tensorRepresentative hX AX BX (mapRep eA pA) (mapRep eB pB)
  have hP := hpbMk rP
  have hA := hpbMk r
  have hB := hpbMk q
  rw [tensorRationalSection_mk hY A B r q, hP, hA, hB,
    rationalSectionMapIso_mk eA pA, rationalSectionMapIso_mk eB pB,
    tensorRationalSection_mk hX AX BX (mapRep eA pA) (mapRep eB pB),
    rationalSectionMapIso_mk eP rX]
  have hdom : pP.1.1 = rX.1.1 := by
    rw [rationalSectionRepresentative.pullback_domain φ hX hY (fromY.obj P)
        fPts hfPts hfPtsEq hPullDense rP,
      tensorRepresentative_denseOpen hX AX BX (mapRep eA pA) (mapRep eB pB),
      rationalSectionRepresentative.pullback_domain φ hX hY (fromY.obj A)
        fPts hfPts hfPtsEq hPullDense r,
      rationalSectionRepresentative.pullback_domain φ hX hY (fromY.obj B)
        fPts hfPts hfPtsEq hPullDense q,
      tensorRepresentative_denseOpen hY A B r q]
    exact Set.preimage_inter (f := fPts) (s := r.1.1) (t := q.1.1)
  apply rationalSection.sound
  refine ⟨rX.1, ?_, ?_⟩
  · intro x hx
    exact ⟨hdom.symm ▸ hx, hx⟩
  · intro W
    show pP.2.1 (op ⟨W.unop.1, fun T fg x => hdom.symm ▸ W.unop.2 T fg x⟩) = (mapRep eP rX).2.1 W
    convert tensor_hrep_pointwise φ hX hY A B fPts hfPts hfPtsEq hPullDense r q W using 1
    rfl

end HodgeAtoms.Stack
