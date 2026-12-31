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
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_yoneda_nat_fst_iso
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_yoneda_nat_fst_iso.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_yoneda_nat_w
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_yoneda_nat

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

private theorem stackProjectiveBundlePullbackHom_unique {T : Scheme.{u}}
    (x : StackInGroupoids.Hom (schemeStack T) Y.X) {b : Scheme.{u}ᵒᵖ}
    (A B : Limits.CategoricalPullback
        ((stackProjectiveBundleProj Y hY F hF).left.app ⟨b⟩).toFunctor
        (x.app ⟨b⟩).toFunctor) :
    letI : CategoryTheory.Category (Limits.CategoricalPullback
        ((stackProjectiveBundleProj Y hY F hF).left.app ⟨b⟩).toFunctor
        (x.app ⟨b⟩).toFunctor) := Limits.CategoricalPullback.instCategory
    ∀ h₁ h₂ : A ⟶ B, h₁ = h₂ := by
  intro h₁ h₂
  haveI : IsDiscrete ((schemeStack T).toSchPseudofunctor.obj ⟨b⟩) := by
    rw [schemeStack_toSchPseudofunctor]
    infer_instance
  have hsnd : h₁.snd = h₂.snd := Subsingleton.elim _ _
  apply Limits.CategoricalPullback.hom_ext
  · apply Pseudofunctor.CoGrothendieck.Hom.ext
    · haveI : IsDiscrete (((Pseudofunctor.CoGrothendieck.ι
          Y.X.toSchPseudofunctor b.unop).op.toPseudofunctor.comp
          (CategoryTheory.Pseudofunctor.ofPresheaf (stackProjectiveBundleSections hY F hF))).obj
          ⟨op A.fst.base⟩) :=
        inferInstanceAs (IsDiscrete ((CategoryTheory.Pseudofunctor.ofPresheaf
          (stackProjectiveBundleSections hY F hF)).obj ⟨op ⟨b.unop, A.fst.base⟩⟩))
      exact Subsingleton.elim _ _
    · have hw1 := h₁.w
      have hw2 := h₂.w
      rw [hsnd] at hw1
      have hw1' : h₁.fst.base ≫ B.iso.hom =
          A.iso.hom ≫ (x.app ⟨b⟩).toFunctor.map h₂.snd := hw1
      have hw2' : h₂.fst.base ≫ B.iso.hom =
          A.iso.hom ≫ (x.app ⟨b⟩).toFunctor.map h₂.snd := hw2
      exact (cancel_mono B.iso.hom).mp (hw1'.trans hw2'.symm)
  · exact Subsingleton.elim _ _

set_option backward.isDefEq.respectTransparency.types false in
private theorem stackProjectiveBundleYonedaNatIsoObj {T : Scheme.{u}}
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
    ∀ {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b')
    (p : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1}
      (yoneda.obj (projectiveBundleTestDual hY F hF tObj).obj.projectiveBundle)).obj ⟨b⟩),
    letI : CategoryTheory.Category (Limits.CategoricalPullback
        ((stackProjectiveBundleProj Y hY F hF).left.app ⟨b⟩).toFunctor
        (x.app ⟨b⟩).toFunctor) := Limits.CategoricalPullback.instCategory
    letI : CategoryTheory.Category (Limits.CategoricalPullback
        ((stackProjectiveBundleProj Y hY F hF).left.app ⟨b'⟩).toFunctor
        (x.app ⟨b'⟩).toFunctor) := Limits.CategoricalPullback.instCategory
    Nonempty ((((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1}
          (yoneda.obj (projectiveBundleTestDual hY F hF tObj).obj.projectiveBundle)).map
            u.toLoc).toFunctor ⋙ equiv b').obj p ≅
        (equiv b ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u}
          (stackProjectiveBundleProj Y hY F hF).left x u).obj p) := by
  intro X E xObj tObj equiv hFormula b b' u p
  letI : CategoryTheory.Category (Limits.CategoricalPullback
      ((stackProjectiveBundleProj Y hY F hF).left.app ⟨b⟩).toFunctor
      (x.app ⟨b⟩).toFunctor) := Limits.CategoricalPullback.instCategory
  letI : CategoryTheory.Category (Limits.CategoricalPullback
      ((stackProjectiveBundleProj Y hY F hF).left.app ⟨b'⟩).toFunctor
      (x.app ⟨b'⟩).toFunctor) := Limits.CategoricalPullback.instCategory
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
  let xbRes : X.obj ⟨b'⟩ := (X.map u.unop.op.toLoc).toFunctor.obj xb
  let βiso : xb' ≅ xbRes :=
    eqToIso (congrArg ((x.app ⟨b'⟩).toFunctor.obj) hsnd) ≪≫
      (Cat.Hom.toNatIso (x.naturality u.unop.op.toLoc)).app sndObj
  let spRes : (stackProjectiveBundleSections hY F hF).obj (op ⟨b'.unop, xbRes⟩) :=
    (stackProjectiveBundleSections hY F hF).map
      (Pseudofunctor.CoGrothendieck.cartesianLift xb u.unop).op sp
  let a : (⟨b'.unop, xb'⟩ : X.CoGrothendieck) ⟶ ⟨b.unop, xb⟩ :=
    (Pseudofunctor.CoGrothendieck.ι X b'.unop).map βiso.hom ≫
      Pseudofunctor.CoGrothendieck.cartesianLift xb u.unop
  have hbp : (equiv b).obj p =
      ⟨⟨xb, ULift.up (Discrete.mk sp)⟩, sndObj, Iso.refl _⟩ := hFormula b p
  have hbp' : (equiv b').obj
        (((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1}
          (yoneda.obj (projectiveBundleTestDual hY F hF tObj).obj.projectiveBundle)).map
            u.toLoc).toFunctor.obj p) =
      ⟨⟨xb', ULift.up (Discrete.mk sp')⟩, sndObj', Iso.refl _⟩ := hFormula b' _
  refine ⟨?_⟩
  simp only [Functor.comp_obj]
  rw [hbp, hbp']
  refine Limits.CategoricalPullback.mkIso (stackProjectiveBundleYonedaNatFstIso Y hY F hF x u p)
    (eqToIso hsnd) (stackProjectiveBundleYonedaNatW Y hY F hF x u p _
      (stackProjectiveBundleYonedaNatFstIsoHomBase Y hY F hF x u p))
/-- For the concrete fibrewise comparison functor (the one whose value at a point `p` is the
pullback object built from the section lifting `p` along the cartesian square for the
associating test arrow, with second component `p` composed with the bundle projection and
identity structural isomorphism), assumed to be an equivalence on every test scheme, there
are restriction isomorphisms compatible with identities and composition, and the second
component of the comparison value is `p` composed with the bundle projection. No representing
object is assembled here. -/
@[blueprint "stack_projective_bundle_chart_yoneda_naturality"]
theorem stack_projective_bundle_chart_yoneda_naturality {T : Scheme.{u}}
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
      (∀ b : Scheme.{u}ᵒᵖ,
        letI : CategoryTheory.Category (Limits.CategoricalPullback
            ((stackProjectiveBundleProj Y hY F hF).left.app ⟨b⟩).toFunctor
            (x.app ⟨b⟩).toFunctor) := Limits.CategoricalPullback.instCategory
        (equiv b).IsEquivalence) →
      (∀ (b : Scheme.{u}ᵒᵖ)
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
        letI : CategoryTheory.Category (Limits.CategoricalPullback
            ((stackProjectiveBundleProj Y hY F hF).left.app ⟨b⟩).toFunctor
            (x.app ⟨b⟩).toFunctor) := Limits.CategoricalPullback.instCategory
        (equiv b).obj p =
          ⟨⟨xb, ULift.up (Discrete.mk sp)⟩, sndObj, Iso.refl _⟩) →
      ∃ (nat : ∀ {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b'),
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
            (stackProjectiveBundleProj Y hY F hF).left x u),
      (∀ (b : Scheme.{u}ᵒᵖ)
        (p : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1}
          (yoneda.obj (projectiveBundleTestDual hY F hF tObj).obj.projectiveBundle)).obj ⟨b⟩),
        letI : CategoryTheory.Category (Limits.CategoricalPullback
            ((stackProjectiveBundleProj Y hY F hF).left.app ⟨b⟩).toFunctor
            (x.app ⟨b⟩).toFunctor) := Limits.CategoricalPullback.instCategory
        (nat (𝟙 b)).hom.app p =
          (Functor.whiskerRight (((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1}
                (yoneda.obj (projectiveBundleTestDual hY F hF tObj).obj.projectiveBundle)).mapId' (𝟙 b).toLoc).hom.toNatTrans) (equiv b)).app p ≫
            (Functor.whiskerLeft (equiv b) ((TauCeti.Stack.twoFiberProduct.mapIdIso.{u + 1, u}
              (stackProjectiveBundleProj Y hY F hF).left x b).inv)).app p) ∧
      (∀ {b b' b'' : Scheme.{u}ᵒᵖ} (u : b ⟶ b') (v : b' ⟶ b'')
        (p : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1}
          (yoneda.obj (projectiveBundleTestDual hY F hF tObj).obj.projectiveBundle)).obj ⟨b⟩),
        letI : CategoryTheory.Category (Limits.CategoricalPullback
            ((stackProjectiveBundleProj Y hY F hF).left.app ⟨b⟩).toFunctor
            (x.app ⟨b⟩).toFunctor) := Limits.CategoricalPullback.instCategory
        letI : CategoryTheory.Category (Limits.CategoricalPullback
            ((stackProjectiveBundleProj Y hY F hF).left.app ⟨b'⟩).toFunctor
            (x.app ⟨b'⟩).toFunctor) := Limits.CategoricalPullback.instCategory
        letI : CategoryTheory.Category (Limits.CategoricalPullback
            ((stackProjectiveBundleProj Y hY F hF).left.app ⟨b''⟩).toFunctor
            (x.app ⟨b''⟩).toFunctor) := Limits.CategoricalPullback.instCategory
        (nat (u ≫ v)).hom.app p =
          (Functor.whiskerRight (((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1}
                (yoneda.obj (projectiveBundleTestDual hY F hF tObj).obj.projectiveBundle)).mapComp' u.toLoc v.toLoc (u ≫ v).toLoc
                  (congrArg Quiver.Hom.toLoc rfl)).hom.toNatTrans) (equiv b'')).app p ≫
            (Functor.whiskerLeft (((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1}
                (yoneda.obj (projectiveBundleTestDual hY F hF tObj).obj.projectiveBundle)).map u.toLoc).toFunctor) (nat v).hom).app p ≫
              (Functor.whiskerRight (nat u).hom (TauCeti.Stack.twoFiberProduct.map.{u + 1, u}
                (stackProjectiveBundleProj Y hY F hF).left x v)).app p ≫
                (Functor.whiskerLeft (equiv b) ((TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u}
                  (stackProjectiveBundleProj Y hY F hF).left x u v (u ≫ v) rfl).inv)).app p) ∧
      (∀ (b : Scheme.{u}ᵒᵖ)
        (p : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1}
          (yoneda.obj (projectiveBundleTestDual hY F hF tObj).obj.projectiveBundle)).obj ⟨b⟩),
        letI : CategoryTheory.Category (Limits.CategoricalPullback
            ((stackProjectiveBundleProj Y hY F hF).left.app ⟨b⟩).toFunctor
            (x.app ⟨b⟩).toFunctor) := Limits.CategoricalPullback.instCategory
        CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) b
            ((equiv b).obj p).snd =
          (CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv
            (P := yoneda.obj (projectiveBundleTestDual hY F hF tObj).obj.projectiveBundle) b p ≫
            (projectiveBundleTestDual hY F hF tObj).obj.projectiveBundleπ :
            b.unop ⟶ T)) := by
  intro X E xObj tObj equiv hEquiv hFormula
  refine ⟨fun u => stackProjectiveBundleYonedaNatIso Y hY F hF x equiv hFormula u, ?_, ?_, ?_⟩
  · intro b p
    exact stackProjectiveBundlePullbackHom_unique Y hY F hF x _ _ _ _
  · intro b b' b'' u v p
    exact stackProjectiveBundlePullbackHom_unique Y hY F hF x _ _ _ _
  · intro b p
    letI : CategoryTheory.Category (Limits.CategoricalPullback
        ((stackProjectiveBundleProj Y hY F hF).left.app ⟨b⟩).toFunctor
        (x.app ⟨b⟩).toFunctor) := Limits.CategoricalPullback.instCategory
    have h' : (equiv b).obj p =
        ⟨⟨_, ULift.up (Discrete.mk _)⟩,
          (CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) b).symm
            (CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv
              (P := yoneda.obj (projectiveBundleTestDual hY F hF tObj).obj.projectiveBundle) b p ≫
              (projectiveBundleTestDual hY F hF tObj).obj.projectiveBundleπ), Iso.refl _⟩ :=
      hFormula b p
    rw [h']
    exact Equiv.apply_symm_apply _ _

end HodgeAtoms.Stack
