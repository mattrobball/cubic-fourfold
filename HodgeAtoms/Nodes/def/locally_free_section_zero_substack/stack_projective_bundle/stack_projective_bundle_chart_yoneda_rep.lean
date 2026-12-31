module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Pullback

public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_public.stackProjectiveBundleProj
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import Mathlib.CategoryTheory.Triangulated.Adjunction
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_chart_yoneda_rep_equiv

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
on every test scheme. -/
@[blueprint "stack_projective_bundle_chart_yoneda_rep"]
theorem stack_projective_bundle_chart_yoneda_rep {T : Scheme.{u}}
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
      ∀ b : Scheme.{u}ᵒᵖ,
        letI : CategoryTheory.Category (Limits.CategoricalPullback
            ((stackProjectiveBundleProj Y hY F hF).left.app ⟨b⟩).toFunctor
            (x.app ⟨b⟩).toFunctor) := Limits.CategoricalPullback.instCategory
        (equiv b).IsEquivalence := by
  intro X E xObj tObj
  obtain ⟨equiv, hEquiv⟩ := stack_projective_bundle_chart_yoneda_rep_equiv Y hY F hF x
  exact ⟨TauCeti.AlgebraicGeometry.Spaces.IsAlgebraicSpace.yoneda_obj _, equiv, hEquiv⟩

end HodgeAtoms.Stack
