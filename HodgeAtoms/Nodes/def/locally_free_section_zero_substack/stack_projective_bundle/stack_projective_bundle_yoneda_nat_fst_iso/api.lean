module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_yoneda_nat_fst_iso
import all HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_yoneda_nat_fst_iso
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.api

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

/-- The forward map of `stackProjectiveBundleYonedaNatFstIso` has base component
the forward map of the canonical comparison isomorphism `βiso` of x-objects. -/
@[blueprint "stack_projective_bundle_yoneda_nat_fst_iso_hom_base"]
theorem stackProjectiveBundleYonedaNatFstIsoHomBase {T : Scheme.{u}}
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
    have hsnd : sndObj' = ((schemeStack T).toSchPseudofunctor.map u.toLoc).toFunctor.obj sndObj := by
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
    let a : (⟨b'.unop, xb'⟩ : X.CoGrothendieck) ⟶ ⟨b.unop, xb⟩ :=
      (Pseudofunctor.CoGrothendieck.ι X b'.unop).map βiso.hom ≫
        Pseudofunctor.CoGrothendieck.cartesianLift xb u.unop
    (stackProjectiveBundleYonedaNatFstIso Y hY F hF x u p).hom.base = βiso.hom := by
  intro X E xObj tObj b b' u p pt sndObj xb ap sp pt' sndObj' xb' ap' sp' hpt' hsnd xbRes βiso spRes a
  rfl

end HodgeAtoms.Stack
