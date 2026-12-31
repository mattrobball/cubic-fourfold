module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Pullback

public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_public.stackProjectiveBundleProj
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import Mathlib.CategoryTheory.Triangulated.Adjunction
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_public.stackProjectiveBundleSection
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_chart_test_arrow

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open CategoryTheory.Bicategory
open HodgeAtoms.SchemeEtaleZariski
open Pseudofunctor.CoGrothendieck
open scoped Pseudofunctor.StrongTrans

attribute [local instance] CategoryTheory.uliftCategory

namespace HodgeAtoms.Stack

universe u

/-- For an object `z` of the categorical pullback of the stack projective-bundle projection and a
morphism `x : schemeStack T ⟶ Y.X` over a test scheme `b`, its chart point in the scheme projective
bundle of the dual native test module at the test object of `x` over `T`, obtained by composing the
section carried by `z.fst` with the projective-bundle test map along
`stackProjectiveBundleChartTestArrow`. -/
@[blueprint "stack_projective_bundle_chart_point"]
def stackProjectiveBundleChartPoint {S : Scheme.{u}} (Y : StackOver S)
    (hY : IsDeligneMumford Y.X)
    (F : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor))
    {r : ℕ} (hF : EtaleModuleHasRank F r)
    {T : Scheme.{u}} (x : StackInGroupoids.Hom (schemeStack T) Y.X)
    {b : Scheme.{u}ᵒᵖ}
    (z : CategoricalPullback ((stackProjectiveBundleProj Y hY F hF).left.app ⟨b⟩).toFunctor
      (x.app ⟨b⟩).toFunctor) :
    b.unop ⟶ (projectiveBundleTestDual hY F hF
      (⟨T, (x.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩⟩ :
        Y.X.toSchPseudofunctor.CoGrothendieck)).obj.projectiveBundle :=
  (stackProjectiveBundleSection Y hY F hF ⟨b.unop, z.fst⟩).1 ≫
    projectiveBundleTestMap hY F hF (stackProjectiveBundleChartTestArrow Y hY F hF x z)

end HodgeAtoms.Stack
