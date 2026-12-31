module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback_tensor_product.tensor_hrep_mapped_app
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback_tensor_product.tensor_hrep_compare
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
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ToposPullback.RingTransport
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback_tensor_product.tensor_hrep_lift_app
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback_tensor_power.rep_helpers

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite

namespace HodgeAtoms.Stack

universe u

/-- The two component equations of the mapped pairing at a fixed étale object. -/
theorem tensor_hrep_mappedW_comp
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
    let hr : rX.1.1 ⊆ pA.1.1 ∩ pB.1.1 := by
      rw [tensorRepresentative_denseOpen hX AX BX (mapRep eA pA) (mapRep eB pB)]
    ∀ (W : (denseOpenEtaleSubcategory X rX.1)ᵒᵖ),
      let WA : (denseOpenEtaleSubcategory X pA.1)ᵒᵖ := op ⟨W.unop.1, fun T fg x => (hr (W.unop.2 T fg x)).1⟩;
      let WB : (denseOpenEtaleSubcategory X pB.1)ᵒᵖ := op ⟨W.unop.1, fun T fg x => (hr (W.unop.2 T fg x)).2⟩;
      let WP : (denseOpenEtaleSubcategory X pP.1)ᵒᵖ :=
        op ⟨W.unop.1, fun T fg x => hdom.symm ▸ W.unop.2 T fg x⟩;
      let w := op W.unop.1;
      let zP := (Classical.choice (inverseImage_denseOpenSubterminal_unique φ hX hY
        fPts hfPtsEq rP.1.1 rP.1.2.1 W.unop.1 WP.unop.2)).default;
      let zA := (ρ.geometric.L.map (presheafSheaf.map inclR)).hom.app w zP;
      let zB := (ρ.geometric.L.map (presheafSheaf.map inclQ)).hom.app w zP;
      (ρ.geometric.L.map g ≫ CategoryTheory.Sheaf.modulePullbackUnitUnderlyingMap ρ A').hom.app w zP =
        pA.2.1 WA ∧
      (ρ.geometric.L.map k ≫ CategoryTheory.Sheaf.modulePullbackUnitUnderlyingMap ρ B').hom.app w zP =
        pB.2.1 WB := by
  intro R S ρ F fromY fromX toX toY A' B' RA RB AX BX P PX eYA eYB eYP eXA eXB eA eB τY τX eP mapRep rP pP pA pB rX incl inclR inclQ presheafSheaf g k underS hdom hr W WA WB WP w zP zA zB
  letI : F.Monoidal := CategoryTheory.Sheaf.modulePullbackMonoidal R S ρ
  have hA : pA.2.1 WA =
      (CategoryTheory.Sheaf.modulePullbackUnitUnderlyingMap ρ A').hom.app w
        ((ρ.geometric.L.map
          (rationalSectionRepresentative.toSheafHom hY (fromY.obj A) r)).hom.app w zA) := by
    exact rationalSectionRepresentative_pullback_apply φ hX hY (fromY.obj A)
      fPts hfPts hfPtsEq hPullDense r WA zA
  have hB : pB.2.1 WB =
      (CategoryTheory.Sheaf.modulePullbackUnitUnderlyingMap ρ B').hom.app w
        ((ρ.geometric.L.map
          (rationalSectionRepresentative.toSheafHom hY (fromY.obj B) q)).hom.app w zB) := by
    exact rationalSectionRepresentative_pullback_apply φ hX hY (fromY.obj B)
      fPts hfPts hfPtsEq hPullDense q WB zB
  have hcompA : (ρ.geometric.L.map g ≫ CategoryTheory.Sheaf.modulePullbackUnitUnderlyingMap ρ A').hom.app w zP =
      pA.2.1 WA := by
    rw [hA]
    show (CategoryTheory.Sheaf.modulePullbackUnitUnderlyingMap ρ A').hom.app w
        ((ρ.geometric.L.map (presheafSheaf.map inclR ≫
          rationalSectionRepresentative.toSheafHom hY (fromY.obj A) r)).hom.app w zP) =
      (CategoryTheory.Sheaf.modulePullbackUnitUnderlyingMap ρ A').hom.app w
        ((ρ.geometric.L.map
          (rationalSectionRepresentative.toSheafHom hY (fromY.obj A) r)).hom.app w zA)
    rw [Functor.map_comp]
    rfl
  have hcompB : (ρ.geometric.L.map k ≫ CategoryTheory.Sheaf.modulePullbackUnitUnderlyingMap ρ B').hom.app w zP =
      pB.2.1 WB := by
    rw [hB]
    show (CategoryTheory.Sheaf.modulePullbackUnitUnderlyingMap ρ B').hom.app w
        ((ρ.geometric.L.map (presheafSheaf.map inclQ ≫
          rationalSectionRepresentative.toSheafHom hY (fromY.obj B) q)).hom.app w zP) =
      (CategoryTheory.Sheaf.modulePullbackUnitUnderlyingMap ρ B').hom.app w
        ((ρ.geometric.L.map
          (rationalSectionRepresentative.toSheafHom hY (fromY.obj B) q)).hom.app w zB)
    rw [Functor.map_comp]
    rfl
  exact ⟨hcompA, hcompB⟩

end HodgeAtoms.Stack
