module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Pullback

public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_public.stackProjectiveBundleProj
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_public.stackProjectiveBundleSections
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_chart_yoneda_rep
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_chart_concrete_functor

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

/-- The Yoneda presheaf of the scheme projective bundle of the dual native test module
at the Yoneda test object of `x` is an algebraic space, and there is a functor from
its points over each test scheme to the categorical pullback which is an equivalence
on every test scheme and is the concrete comparison: its value at a point `p` is the
pullback object built from the section lifting `p` along the cartesian square for the
associating test arrow, with second component `p` composed with the bundle projection
and identity structural isomorphism. This is `stack_projective_bundle_chart_yoneda_rep`
strengthened by that object formula, which the parent needs in order to apply
`stack_projective_bundle_chart_yoneda_naturality`. -/
@[blueprint "stack_projective_bundle_chart_concrete_rep"]
theorem stack_projective_bundle_chart_concrete_rep {T : Scheme.{u}}
    (x : StackInGroupoids.Hom (schemeStack T) Y.X) :
    let X := Y.X.toSchPseudofunctor
    let E := CategoryTheory.Pseudofunctor.yonedaEquiv.{u + 1} X T
    let xObj := E.functor.obj x
    let tObj : X.CoGrothendieck := ⟨T, xObj⟩
    letI : (projectiveBundleTestDual hY F hF tObj).obj.IsQuasicoherent :=
      projectiveBundleTestDual_quasiCoherent hY F hF tObj
    TauCeti.AlgebraicGeometry.Spaces.IsAlgebraicSpace
        (yoneda.obj (projectiveBundleTestDual hY F hF tObj).obj.projectiveBundle) ∧
      ∃ (equiv : ∀ b : Scheme.{u}ᵒᵖ,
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
        (equiv b).IsEquivalence) ∧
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
          ⟨⟨xb, ULift.up (Discrete.mk sp)⟩, sndObj, Iso.refl _⟩) := by
  intro X E xObj tObj
  refine ⟨TauCeti.AlgebraicGeometry.Spaces.IsAlgebraicSpace.yoneda_obj _,
    fun b => stackProjectiveBundleChartConcreteFunctor Y hY F hF x b, fun b => ?_,
    fun b p => ?_⟩
  · exact stackProjectiveBundleChartConcreteFunctor_isEquivalence Y hY F hF x b
  · exact stackProjectiveBundleChartConcreteFunctor_obj Y hY F hF x b p

end HodgeAtoms.Stack
