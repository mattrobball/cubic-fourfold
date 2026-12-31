module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Pullback

public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_public.stackProjectiveBundleProj
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_public.stackProjectiveBundleSections
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_chart_yoneda_rep
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.api
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.map_comp_cartesianLift

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open CategoryTheory.Bicategory
open HodgeAtoms.SchemeEtaleZariski
open TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

attribute [local instance] CategoryTheory.uliftCategory

namespace HodgeAtoms.Stack

universe u

variable {S : Scheme.{u}} (Y : StackOver S) (hY : IsDeligneMumford Y.X)
  (F : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor))
  {r : ℕ} (hF : EtaleModuleHasRank F r)

set_option backward.isDefEq.respectTransparency.types false in
/-- Restriction along the scheme morphism `u.unop : b.unop ⟶ b'.unop`
(the Lean arrow `u : b' ⟶ b` lies in `Schemeᵒᵖ`): the `b'`-point `p`
restricts to the `b`-point `pt' = u.unop ≫ pt`, and the associating test
arrow at `b` is the composite of the comparison arrow `a` over `b` with
the associating test arrow at `b'`. -/
@[blueprint "stack_projective_bundle_yoneda_nat_arrow_eq"]
theorem stackProjectiveBundleYonedaNatArrowEq {T : Scheme.{u}}
    (x : StackInGroupoids.Hom (schemeStack T) Y.X) :
    let X := Y.X.toSchPseudofunctor
    let E := CategoryTheory.Pseudofunctor.yonedaEquiv.{u + 1} X T
    let xObj := E.functor.obj x
    let tObj : X.CoGrothendieck := ⟨T, xObj⟩
    letI : (projectiveBundleTestDual hY F hF tObj).obj.IsQuasicoherent :=
      projectiveBundleTestDual_quasiCoherent hY F hF tObj
    ∀ {b b' : Scheme.{u}ᵒᵖ} (u : b' ⟶ b)
    (p : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1}
      (yoneda.obj (projectiveBundleTestDual hY F hF tObj).obj.projectiveBundle)).obj ⟨b'⟩),
    let pt : b'.unop ⟶ (projectiveBundleTestDual hY F hF tObj).obj.projectiveBundle :=
      CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv
        (P := yoneda.obj (projectiveBundleTestDual hY F hF tObj).obj.projectiveBundle) b' p
    let sndObj : (schemeStack T).toSchPseudofunctor.obj ⟨b'⟩ :=
      (CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) b').symm
        (pt ≫ (projectiveBundleTestDual hY F hF tObj).obj.projectiveBundleπ)
    let xb : X.obj ⟨b'⟩ := (x.app ⟨b'⟩).toFunctor.obj sndObj
    let ap : (⟨b'.unop, xb⟩ : X.CoGrothendieck) ⟶ tObj :=
      { base := pt ≫ (projectiveBundleTestDual hY F hF tObj).obj.projectiveBundleπ
        fiber := ((E.unitIso.hom.app x).as.app ⟨b'⟩).toNatTrans.app sndObj }
    let pt' : b.unop ⟶ (projectiveBundleTestDual hY F hF tObj).obj.projectiveBundle :=
      CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv
        (P := yoneda.obj (projectiveBundleTestDual hY F hF tObj).obj.projectiveBundle) b
        (((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1}
          (yoneda.obj (projectiveBundleTestDual hY F hF tObj).obj.projectiveBundle)).map
            u.toLoc).toFunctor.obj p)
    let sndObj' : (schemeStack T).toSchPseudofunctor.obj ⟨b⟩ :=
      (CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) b).symm
        (pt' ≫ (projectiveBundleTestDual hY F hF tObj).obj.projectiveBundleπ)
    let xb' : X.obj ⟨b⟩ := (x.app ⟨b⟩).toFunctor.obj sndObj'
    let ap' : (⟨b.unop, xb'⟩ : X.CoGrothendieck) ⟶ tObj :=
      { base := pt' ≫ (projectiveBundleTestDual hY F hF tObj).obj.projectiveBundleπ
        fiber := ((E.unitIso.hom.app x).as.app ⟨b⟩).toNatTrans.app sndObj' }
    let hsnd : sndObj' = ((schemeStack T).toSchPseudofunctor.map u.toLoc).toFunctor.obj sndObj := by
      have hpt' : pt' = u.unop ≫ pt := by
        show CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv
            (P := yoneda.obj (projectiveBundleTestDual hY F hF tObj).obj.projectiveBundle) b
            (((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1}
              (yoneda.obj (projectiveBundleTestDual hY F hF tObj).obj.projectiveBundle)).map
                u.toLoc).toFunctor.obj p) =
          u.unop ≫ CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv
            (P := yoneda.obj (projectiveBundleTestDual hY F hF tObj).obj.projectiveBundle) b' p
        rw [CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv_map_toFunctor_obj]
        rfl
      apply (CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) b).injective
      show pt' ≫ (projectiveBundleTestDual hY F hF tObj).obj.projectiveBundleπ =
        u.unop ≫ (pt ≫ (projectiveBundleTestDual hY F hF tObj).obj.projectiveBundleπ)
      rw [hpt', Category.assoc]
    let xbRes : X.obj ⟨b⟩ := (X.map u.toLoc).toFunctor.obj xb
    let βiso : xb' ≅ xbRes :=
      eqToIso (congrArg ((x.app ⟨b⟩).toFunctor.obj) hsnd) ≪≫
        (Cat.Hom.toNatIso (x.naturality u.toLoc)).app sndObj
    let a : (⟨b.unop, xb'⟩ : X.CoGrothendieck) ⟶ ⟨b'.unop, xb⟩ :=
      (Pseudofunctor.CoGrothendieck.ι X b.unop).map βiso.hom ≫
        Pseudofunctor.CoGrothendieck.cartesianLift xb u.unop
    a ≫ ap = ap' := by
  intro X E xObj tObj b b' u p pt sndObj xb ap pt' sndObj' xb' ap' hsnd xbRes βiso a
  have hpt' : pt' = u.unop ≫ pt := by
    show CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv
        (P := yoneda.obj (projectiveBundleTestDual hY F hF tObj).obj.projectiveBundle) b
        (((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1}
          (yoneda.obj (projectiveBundleTestDual hY F hF tObj).obj.projectiveBundle)).map
            u.toLoc).toFunctor.obj p) =
      u.unop ≫ CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv
        (P := yoneda.obj (projectiveBundleTestDual hY F hF tObj).obj.projectiveBundle) b' p
    rw [CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv_map_toFunctor_obj]
    rfl
  have hΔnat := ((E.unitIso.hom.app x).as.app ⟨b⟩).toNatTrans.naturality (eqToHom hsnd)
  have ha : a = Pseudofunctor.CoGrothendieck.Hom.mk u.unop βiso.hom :=
    ι_map_comp_cartesianLift u.unop βiso.hom
  rw [ha]
  have hbase : (Pseudofunctor.CoGrothendieck.Hom.mk u.unop βiso.hom ≫ ap).base =
      ap'.base := by
    show u.unop ≫ (pt ≫ (projectiveBundleTestDual hY F hF tObj).obj.projectiveBundleπ) =
      pt' ≫ (projectiveBundleTestDual hY F hF tObj).obj.projectiveBundleπ
    rw [hpt', Category.assoc]
  refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ hbase ?_
  simp only [ap, ap', βiso, xbRes,
    Pseudofunctor.CoGrothendieck.categoryStruct_comp_fiber,
    Iso.trans_hom, eqToIso.hom, Iso.app_hom, Cat.Hom.toNatIso_hom, Category.assoc,
    Opposite.op_unop, Quiver.Hom.op_unop]
  have hmoda := Pseudofunctor.StrongTrans.app_comp_naturalityObjIso_hom_assoc
    (E.unitIso.hom.app x) u.toLoc sndObj
    ((X.mapComp (pt ≫ (projectiveBundleTestDual hY F hF tObj).obj.projectiveBundleπ).op.toLoc
      u.toLoc).inv.toNatTrans.app tObj.fiber)
  simp only [Pseudofunctor.StrongTrans.naturalityObjIso_hom, Functor.id_obj] at hmoda
  erw [← hmoda]
  have hfg : ((u.unop ≫ (pt ≫ (projectiveBundleTestDual hY F hF tObj).obj.projectiveBundleπ)).op).toLoc =
      (pt ≫ (projectiveBundleTestDual hY F hF tObj).obj.projectiveBundleπ).op.toLoc ≫
        u.toLoc := by
    simp [Quiver.Hom.comp_toLoc]
  have hθhom : (((E.functor ⋙ E.inverse).obj x).naturality u.toLoc).hom.toNatTrans.app
        sndObj =
      (X.mapComp' (pt ≫ (projectiveBundleTestDual hY F hF tObj).obj.projectiveBundleπ).op.toLoc
        u.toLoc
        ((u.unop ≫ (pt ≫ (projectiveBundleTestDual hY F hF tObj).obj.projectiveBundleπ)).op).toLoc
        hfg.symm).hom.toNatTrans.app xObj := by
    show ((Pseudofunctor.yonedaPullbackObj X T xObj).naturality u.toLoc).hom.toNatTrans.app
        sndObj = _
    rw [Pseudofunctor.yonedaPullbackObj_naturality,
      Pseudofunctor.yonedaPullbackNaturality_hom_toNatTrans_app]
    congr 2
  have hθinv : (((E.functor ⋙ E.inverse).obj x).naturality u.toLoc).hom.toNatTrans.app
        sndObj ≫
        (X.mapComp (pt ≫ (projectiveBundleTestDual hY F hF tObj).obj.projectiveBundleπ).op.toLoc
          u.toLoc).inv.toNatTrans.app xObj =
      eqToHom (congrArg (fun s => (X.map s).toFunctor.obj xObj) hfg) := by
    rw [hθhom,
      Pseudofunctor.mapComp'_hom_toNatTrans_app_of_eq X _ u.toLoc _ _ hfg.symm hfg xObj]
    erw [Pseudofunctor.mapComp'_eq_mapComp]
    erw [Category.assoc, Cat.Hom.hom_inv_id_toNatTrans_app, Category.comp_id]
  erw [hθinv]
  have hΔnat2 : (x.app ⟨b⟩).toFunctor.map (eqToHom hsnd) ≫
        ((E.unitIso.hom.app x).as.app ⟨b⟩).toNatTrans.app
          (((Pseudofunctor.ofPresheaf (yoneda.obj T)).map u.toLoc).toFunctor.obj sndObj) =
      ((E.unitIso.hom.app x).as.app ⟨b⟩).toNatTrans.app sndObj' ≫
        (((E.functor ⋙ E.inverse).obj x).app ⟨b⟩).toFunctor.map (eqToHom hsnd) := hΔnat
  erw [← eqToHom_map ((x.app ⟨b⟩).toFunctor) hsnd]
  erw [← Category.assoc ((x.app ⟨b⟩).toFunctor.map (eqToHom hsnd))
    (((E.unitIso.hom.app x).as.app ⟨b⟩).toNatTrans.app
      (((Pseudofunctor.ofPresheaf (yoneda.obj T)).map u.toLoc).toFunctor.obj sndObj))]
  erw [hΔnat2, Category.assoc]
  congr 1
  simp only [eqToHom_map, Quiver.Hom.comp_toLoc, op_comp] ; erw [eqToHom_trans] ; rfl

end HodgeAtoms.Stack

