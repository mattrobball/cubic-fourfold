module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Pullback

public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_public.stackProjectiveBundleProj
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_public.stackProjectiveBundleSections
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_chart_yoneda_rep
import TauCeti.CategoryTheory.Discrete.Basic
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_yoneda_unit_formula
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_yoneda_nat_arrow_eq
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_yoneda_nat_hsec

import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_yoneda_nat_fst_iso.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_yoneda_nat_w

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

def stackProjectiveBundleYonedaNatIso {T : Scheme.{u}}
    (x : StackInGroupoids.Hom (schemeStack T) Y.X) :
    let X := Y.X.toSchPseudofunctor
    let E := CategoryTheory.Pseudofunctor.yonedaEquiv.{u + 1} X T
    let xObj := E.functor.obj x
    let tObj : X.CoGrothendieck := ⟨T, xObj⟩
    letI : (projectiveBundleTestDual hY F hF tObj).obj.IsQuasicoherent :=
      projectiveBundleTestDual_quasiCoherent hY F hF tObj
    ∀ (equiv : ∀ b : Scheme.{u}ᵒᵖ,
        letI : CategoryTheory.Category (Limits.CategoricalPullback
            ((stackProjectiveBundleProj Y hY F hF).left.app ⟨b⟩).toFunctor
            (x.app ⟨b⟩).toFunctor) := Limits.CategoricalPullback.instCategory
        (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1}
          (yoneda.obj (projectiveBundleTestDual hY F hF tObj).obj.projectiveBundle)).obj ⟨b⟩ ⥤
          Limits.CategoricalPullback
            ((stackProjectiveBundleProj Y hY F hF).left.app ⟨b⟩).toFunctor
            (x.app ⟨b⟩).toFunctor),
      (hFormula : ∀ (b : Scheme.{u}ᵒᵖ)
        (p : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1}
          (yoneda.obj (projectiveBundleTestDual hY F hF tObj).obj.projectiveBundle)).obj ⟨b⟩),
        let pt : b.unop ⟶ (projectiveBundleTestDual hY F hF tObj).obj.projectiveBundle :=
          CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv
            (P := yoneda.obj (projectiveBundleTestDual hY F hF tObj).obj.projectiveBundle) b p
        let sndObj : (schemeStack T).toSchPseudofunctor.obj ⟨b⟩ :=
          (CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) b).symm
            (pt ≫ (projectiveBundleTestDual hY F hF tObj).obj.projectiveBundleπ)
        let xb : Y.X.toSchPseudofunctor.obj ⟨b⟩ := (x.app ⟨b⟩).toFunctor.obj sndObj
        let ap : (⟨b.unop, xb⟩ : Y.X.toSchPseudofunctor.CoGrothendieck) ⟶ tObj :=
          { base := pt ≫ (projectiveBundleTestDual hY F hF tObj).obj.projectiveBundleπ
            fiber := ((E.unitIso.hom.app x).as.app ⟨b⟩).toNatTrans.app sndObj }
        let sp : (stackProjectiveBundleSections hY F hF).obj (op ⟨b.unop, xb⟩) :=
          ⟨(projectiveBundleTestMap_isPullback hY F hF ap).lift pt (𝟙 b.unop)
              (Category.id_comp _).symm,
            (projectiveBundleTestMap_isPullback hY F hF ap).lift_snd pt (𝟙 b.unop) _⟩
        letI : CategoryTheory.Category (Limits.CategoricalPullback
            ((stackProjectiveBundleProj Y hY F hF).left.app ⟨b⟩).toFunctor
            (x.app ⟨b⟩).toFunctor) := Limits.CategoricalPullback.instCategory
        (equiv b).obj p =
          ⟨⟨xb, ULift.up (Discrete.mk sp)⟩, sndObj, Iso.refl _⟩) →
    ∀ {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b'),
      letI : CategoryTheory.Category (Limits.CategoricalPullback
          ((stackProjectiveBundleProj Y hY F hF).left.app ⟨b⟩).toFunctor
          (x.app ⟨b⟩).toFunctor) := Limits.CategoricalPullback.instCategory
      letI : CategoryTheory.Category (Limits.CategoricalPullback
          ((stackProjectiveBundleProj Y hY F hF).left.app ⟨b'⟩).toFunctor
          (x.app ⟨b'⟩).toFunctor) := Limits.CategoricalPullback.instCategory
      ((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1}
          (yoneda.obj (projectiveBundleTestDual hY F hF tObj).obj.projectiveBundle)).map
            u.toLoc).toFunctor ⋙ equiv b' ≅
        equiv b ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u}
          (stackProjectiveBundleProj Y hY F hF).left x u := by
  intro X E xObj tObj equiv hFormula b b' u
  letI (c : Scheme.{u}ᵒᵖ) : Category (CategoricalPullback
      ((stackProjectiveBundleProj Y hY F hF).left.app ⟨c⟩).toFunctor
      (x.app ⟨c⟩).toFunctor) := CategoricalPullback.instCategory
  refine IsDiscrete.natIso (fun p => ?_)
  dsimp only [Functor.comp_obj]
  let restrict := TauCeti.Stack.twoFiberProduct.map.{u + 1, u}
    (stackProjectiveBundleProj Y hY F hF).left x u
  refine eqToIso (hFormula b' _) ≪≫ ?_ ≪≫ (restrict.mapIso (eqToIso (hFormula b p))).symm
  refine CategoricalPullback.mkIso (stackProjectiveBundleYonedaNatFstIso Y hY F hF x u p)
    (eqToIso ?_) ?_
  · apply ULift.ext
    apply Discrete.ext
    exact Category.assoc _ _ _
  · exact stackProjectiveBundleYonedaNatW Y hY F hF x u p _
      (stackProjectiveBundleYonedaNatFstIsoHomBase Y hY F hF x u p)

end HodgeAtoms.Stack
