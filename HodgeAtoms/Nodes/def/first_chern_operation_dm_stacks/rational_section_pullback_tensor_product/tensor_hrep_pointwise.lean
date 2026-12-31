module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback_tensor_product.tensor_hrep_mapped_app
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback_tensor_product.tensor_hrep_compare
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback_tensor_product.tensor_hrep_mappedW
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

/-- The pointwise germ equation in the sound step for tensor pullback on representatives. -/
theorem tensor_hrep_pointwise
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
    let incl : ∀ {D E : Set (dmFiniteTypeProperStacks.points Y)}, D ⊆ E →
        (denseOpenSubterminal Y D ⟶ denseOpenSubterminal Y E) := fun hDE =>
      { app := fun V => TypeCat.ofHom fun z => ⟨⟨fun T g x => hDE (z.down.down T g x)⟩⟩
        naturality := fun _ _ _ => rfl }
    let inclR := incl (D := rP.1.1) (E := r.1.1)
      (by rw [tensorRepresentative_denseOpen hY A B r q]; exact Set.inter_subset_left)
    let inclQ := incl (D := rP.1.1) (E := q.1.1)
      (by rw [tensorRepresentative_denseOpen hY A B r q]; exact Set.inter_subset_right)
    let presheafSheaf := presheafToSheaf (etaleTopology Y.toSchPseudofunctor) (Type (u + 1))
    let g := presheafSheaf.map inclR ≫
      rationalSectionRepresentative.toSheafHom hY (fromY.obj A) r
    let k := presheafSheaf.map inclQ ≫
      rationalSectionRepresentative.toSheafHom hY (fromY.obj B) q
    let κ := ((eYA.hom ⊗ₘ eYB.hom) ≫ (τY A B).inv ≫ eYP.inv)
    let underS := SheafOfModules.toSheaf (TauCeti.SheafOfModules.ringCatSheaf S) ⋙
      sheafCompose (etaleTopology X.toSchPseudofunctor) (CategoryTheory.forget AddCommGrpCat.{u + 1})
    let hdom : pP.1.1 = rX.1.1 := by
      rw [rationalSectionRepresentative.pullback_domain φ hX hY (fromY.obj P)
          fPts hfPts hfPtsEq hPullDense rP,
        tensorRepresentative_denseOpen hX AX BX (mapRep eA pA) (mapRep eB pB),
        rationalSectionRepresentative.pullback_domain φ hX hY (fromY.obj A)
          fPts hfPts hfPtsEq hPullDense r,
        rationalSectionRepresentative.pullback_domain φ hX hY (fromY.obj B)
          fPts hfPts hfPtsEq hPullDense q,
        tensorRepresentative_denseOpen hY A B r q]
      exact Set.preimage_inter (f := fPts) (s := r.1.1) (t := q.1.1)
    ∀ (W : (denseOpenEtaleSubcategory X rX.1)ᵒᵖ),
      let WP : (denseOpenEtaleSubcategory X pP.1)ᵒᵖ :=
        op ⟨W.unop.1, fun T fg x => hdom.symm ▸ W.unop.2 T fg x⟩;
      pP.2.1 WP = (mapRep eP rX).2.1 W := by
  intro R S ρ F fromY fromX toX toY A' B' RA RB AX BX P PX eYA eYB eYP eXA eXB eA eB τY τX eP mapRep rP pP pA pB rX incl inclR inclQ presheafSheaf g k κ underS hdom W WP
  have hr : rX.1.1 ⊆ pA.1.1 ∩ pB.1.1 := by
    rw [tensorRepresentative_denseOpen hX AX BX (mapRep eA pA) (mapRep eB pB)]
  have hWA : ∀ (T : Scheme.{u})
      (fg : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj T ⟶ W.unop.1.V)
      (x : T),
      dmFiniteTypeProperStacks.pointOfScheme X T
        (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom fg.hom)
          W.unop.1.v) x ∈ pA.1.1 := by
    intro T fg x
    exact (hr (W.unop.2 T fg x)).1
  have hWB : ∀ (T : Scheme.{u})
      (fg : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj T ⟶ W.unop.1.V)
      (x : T),
      dmFiniteTypeProperStacks.pointOfScheme X T
        (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom fg.hom)
          W.unop.1.v) x ∈ pB.1.1 := by
    intro T fg x
    exact (hr (W.unop.2 T fg x)).2
  let w := op W.unop.1
  let WA : (denseOpenEtaleSubcategory X pA.1)ᵒᵖ := op ⟨W.unop.1, hWA⟩
  let WB : (denseOpenEtaleSubcategory X pB.1)ᵒᵖ := op ⟨W.unop.1, hWB⟩
  let hPdom : ∀ (T : Scheme.{u})
      (fg : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj T ⟶ W.unop.1.V)
      (x : T),
      dmFiniteTypeProperStacks.pointOfScheme X T
        (Pseudofunctor.StrongTrans.vcomp (HodgeAtoms.Stack.ofPresheafHom fg.hom)
          W.unop.1.v) x ∈ pP.1.1 := by
    intro T fg x
    rw [hdom]
    exact W.unop.2 T fg x
  let WP : (denseOpenEtaleSubcategory X pP.1)ᵒᵖ := op ⟨W.unop.1, hPdom⟩
  let zP := (Classical.choice (inverseImage_denseOpenSubterminal_unique φ hX hY
    fPts hfPtsEq rP.1.1 rP.1.2.1 W.unop.1 WP.unop.2)).default
  let zA := (ρ.geometric.L.map (presheafSheaf.map inclR)).hom.app w zP
  let zB := (ρ.geometric.L.map (presheafSheaf.map inclQ)).hom.app w zP
  have hLeft : pP.2.1 WP =
      (ρ.geometric.L.map
        (rationalSectionRepresentative.toSheafHom hY (fromY.obj P) rP) ≫
          CategoryTheory.Sheaf.modulePullbackUnitUnderlyingMap ρ (toY.obj (fromY.obj P))).hom.app w zP := by
    exact rationalSectionRepresentative_pullback_apply φ hX hY (fromY.obj P)
      fPts hfPts hfPtsEq hPullDense rP WP zP
  have hMappedW := tensor_hrep_mappedW φ hX hY A B fPts hfPts hfPtsEq hPullDense r q W
  have hCompare := tensor_hrep_compare φ hX hY A B fPts hfPts hfPtsEq hPullDense r q W
  convert hLeft.trans (hMappedW.trans hCompare.symm) using 1

end HodgeAtoms.Stack
