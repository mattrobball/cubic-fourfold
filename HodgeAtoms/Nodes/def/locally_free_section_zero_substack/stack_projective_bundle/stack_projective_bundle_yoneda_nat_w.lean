module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Pullback

public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_public.stackProjectiveBundleProj
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_public.stackProjectiveBundleSections
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_chart_yoneda_rep
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_yoneda_unit_formula
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_yoneda_nat_arrow_eq
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_yoneda_nat_hsec
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_morphism_restriction_laws.api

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

@[blueprint "stack_projective_bundle_yoneda_nat_w"]
theorem stackProjectiveBundleYonedaNatW {T : Scheme.{u}}
    (x : StackInGroupoids.Hom (schemeStack T) Y.X) :
    let X := Y.X.toSchPseudofunctor
    let E := CategoryTheory.Pseudofunctor.yonedaEquiv.{u + 1} X T
    let xObj := E.functor.obj x
    let tObj : X.CoGrothendieck := ⟨T, xObj⟩
    letI : (projectiveBundleTestDual hY F hF tObj).obj.IsQuasicoherent :=
      projectiveBundleTestDual_quasiCoherent hY F hF tObj
    ∀ {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b')
    (p : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1}
      (yoneda.obj (projectiveBundleTestDual hY F hF tObj).obj.projectiveBundle)).obj ⟨b⟩),
    let pt : b.unop ⟶ (projectiveBundleTestDual hY F hF tObj).obj.projectiveBundle :=
      CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv
        (P := yoneda.obj (projectiveBundleTestDual hY F hF tObj).obj.projectiveBundle) b p
    let sndObj : (schemeStack T).toSchPseudofunctor.obj ⟨b⟩ :=
      (CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) b).symm
        (pt ≫ (projectiveBundleTestDual hY F hF tObj).obj.projectiveBundleπ)
    let xb : X.obj ⟨b⟩ := (x.app ⟨b⟩).toFunctor.obj sndObj
    let ap : (⟨b.unop, xb⟩ : X.CoGrothendieck) ⟶ tObj :=
      { base := pt ≫ (projectiveBundleTestDual hY F hF tObj).obj.projectiveBundleπ
        fiber := ((E.unitIso.hom.app x).as.app ⟨b⟩).toNatTrans.app sndObj }
    let sp : (stackProjectiveBundleSections hY F hF).obj (op ⟨b.unop, xb⟩) :=
      ⟨(projectiveBundleTestMap_isPullback hY F hF ap).lift pt (𝟙 b.unop)
          (Category.id_comp _).symm,
        (projectiveBundleTestMap_isPullback hY F hF ap).lift_snd pt (𝟙 b.unop) _⟩
    let pt' : b'.unop ⟶ (projectiveBundleTestDual hY F hF tObj).obj.projectiveBundle :=
      CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv
        (P := yoneda.obj (projectiveBundleTestDual hY F hF tObj).obj.projectiveBundle) b'
        (((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1}
          (yoneda.obj (projectiveBundleTestDual hY F hF tObj).obj.projectiveBundle)).map
            u.toLoc).toFunctor.obj p)
    let sndObj' : (schemeStack T).toSchPseudofunctor.obj ⟨b'⟩ :=
      (CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) b').symm
        (pt' ≫ (projectiveBundleTestDual hY F hF tObj).obj.projectiveBundleπ)
    let xb' : X.obj ⟨b'⟩ := (x.app ⟨b'⟩).toFunctor.obj sndObj'
    let ap' : (⟨b'.unop, xb'⟩ : X.CoGrothendieck) ⟶ tObj :=
      { base := pt' ≫ (projectiveBundleTestDual hY F hF tObj).obj.projectiveBundleπ
        fiber := ((E.unitIso.hom.app x).as.app ⟨b'⟩).toNatTrans.app sndObj' }
    let sp' : (stackProjectiveBundleSections hY F hF).obj (op ⟨b'.unop, xb'⟩) :=
      ⟨(projectiveBundleTestMap_isPullback hY F hF ap').lift pt' (𝟙 b'.unop)
          (Category.id_comp _).symm,
        (projectiveBundleTestMap_isPullback hY F hF ap').lift_snd pt' (𝟙 b'.unop) _⟩
    let hsnd : sndObj' = ((schemeStack T).toSchPseudofunctor.map u.toLoc).toFunctor.obj sndObj := by
      have hpt' : pt' = u.unop ≫ pt := by
        show CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv
            (P := yoneda.obj (projectiveBundleTestDual hY F hF tObj).obj.projectiveBundle) b'
            (((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1}
              (yoneda.obj (projectiveBundleTestDual hY F hF tObj).obj.projectiveBundle)).map
                u.toLoc).toFunctor.obj p) =
          u.unop ≫ CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv
            (P := yoneda.obj (projectiveBundleTestDual hY F hF tObj).obj.projectiveBundle) b p
        rw [CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv_map_toFunctor_obj]
        rfl
      apply (CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) b').injective
      show pt' ≫ (projectiveBundleTestDual hY F hF tObj).obj.projectiveBundleπ =
        u.unop ≫ (pt ≫ (projectiveBundleTestDual hY F hF tObj).obj.projectiveBundleπ)
      rw [hpt', Category.assoc]
    let xbRes : X.obj ⟨b'⟩ := (X.map u.toLoc).toFunctor.obj xb
    let βiso : xb' ≅ xbRes :=
      eqToIso (congrArg ((x.app ⟨b'⟩).toFunctor.obj) hsnd) ≪≫
        (Cat.Hom.toNatIso (x.naturality u.toLoc)).app sndObj
    let spRes : (stackProjectiveBundleSections hY F hF).obj (op ⟨b'.unop, xbRes⟩) :=
      (stackProjectiveBundleSections hY F hF).map
        (Pseudofunctor.CoGrothendieck.cartesianLift xb u.unop).op sp
    ∀ (fstHom : (⟨xb', ULift.up (Discrete.mk sp')⟩ :
        (stackProjectiveBundleStack Y hY F hF).X.toSchPseudofunctor.obj ⟨b'⟩) ⟶
      (⟨xbRes, ULift.up (Discrete.mk spRes)⟩ :
        (stackProjectiveBundleStack Y hY F hF).X.toSchPseudofunctor.obj ⟨b'⟩))
      (hbase : fstHom.base = βiso.hom),
    ((stackProjectiveBundleProj Y hY F hF).left.app ⟨b'⟩).toFunctor.map fstHom ≫
        (TauCeti.Stack.twoFiberProduct.mapIso.{u + 1, u}
          (stackProjectiveBundleProj Y hY F hF).left x u
        ⟨⟨xb, ULift.up (Discrete.mk sp)⟩, sndObj, Iso.refl _⟩).hom =
      (𝟙 (((stackProjectiveBundleProj Y hY F hF).left.app ⟨b'⟩).toFunctor.obj
        ⟨xb', ULift.up (Discrete.mk sp')⟩)) ≫ (x.app ⟨b'⟩).toFunctor.map (eqToIso hsnd : sndObj' ≅ ((schemeStack T).toSchPseudofunctor.map u.toLoc).toFunctor.obj sndObj).hom := by
  intro X E xObj tObj b b' u p pt sndObj xb ap sp pt' sndObj' xb' ap' sp' hsnd xbRes βiso spRes fstHom hbase
  have hprojmap : ((stackProjectiveBundleProj Y hY F hF).left.app ⟨b'⟩).toFunctor.map fstHom =
      fstHom.base := by
    show ((totalStackProj _).app ⟨b'⟩).toFunctor.map fstHom = fstHom.base
    exact totalStackProj_app_map _ _
  have hnatproj : ((stackProjectiveBundleProj Y hY F hF).left.naturality u.toLoc).hom.toNatTrans.app
        ⟨xb, ULift.up (Discrete.mk sp)⟩ = 𝟙 xbRes := by
    rfl
  have hβ : βiso.hom = (x.app ⟨b'⟩).toFunctor.map (eqToIso hsnd).hom ≫
      (x.naturality u.toLoc).hom.toNatTrans.app sndObj := by
    show (eqToIso (congrArg ((x.app ⟨b'⟩).toFunctor.obj) hsnd) ≪≫
        (Cat.Hom.toNatIso (x.naturality u.toLoc)).app sndObj).hom = _
    simp only [Iso.trans_hom, CategoryTheory.eqToIso.hom, Cat.Hom.toNatIso_hom, Iso.app_hom]
    congr 1
    exact (eqToHom_map _ _).symm
  have hmapiso : (TauCeti.Stack.twoFiberProduct.mapIso.{u + 1, u}
        (stackProjectiveBundleProj Y hY F hF).left x u
        ⟨⟨xb, ULift.up (Discrete.mk sp)⟩, sndObj, Iso.refl _⟩).hom =
      ((stackProjectiveBundleProj Y hY F hF).left.naturality u.toLoc).hom.toNatTrans.app
          ⟨xb, ULift.up (Discrete.mk sp)⟩ ≫
        (Y.X.toSchPseudofunctor.map u.toLoc).toFunctor.map (𝟙 xb) ≫
          (x.naturality u.toLoc).inv.toNatTrans.app sndObj :=
    TauCeti.Stack.twoFiberProduct.mapIso_hom _ _ _ _
  rw [hprojmap, hbase, hβ, hmapiso, hnatproj]
  show ((x.app ⟨b'⟩).toFunctor.map (eqToIso hsnd).hom ≫
        (x.naturality u.toLoc).hom.toNatTrans.app sndObj) ≫
      𝟙 ((Y.X.toSchPseudofunctor.map u.toLoc).toFunctor.obj
          ((x.app ⟨b⟩).toFunctor.obj sndObj)) ≫
        (Y.X.toSchPseudofunctor.map u.toLoc).toFunctor.map
          (𝟙 ((x.app ⟨b⟩).toFunctor.obj sndObj)) ≫
          (x.naturality u.toLoc).inv.toNatTrans.app sndObj =
    𝟙 xb' ≫ (x.app ⟨b'⟩).toFunctor.map (eqToIso hsnd).hom
  simp [Category.assoc, Cat.Hom.hom_inv_id_toNatTrans_app]

end HodgeAtoms.Stack
