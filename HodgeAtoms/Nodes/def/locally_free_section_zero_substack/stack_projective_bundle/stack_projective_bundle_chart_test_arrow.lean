module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Pullback

public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_public.stackProjectiveBundleProj
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import Mathlib.CategoryTheory.Triangulated.Adjunction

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
morphism `x : schemeStack T ⟶ Y.X` over a test scheme `b`, the test arrow in the CoGrothendieck
category of `Y.X` from the projected first component of `z` to the test object of `x` over `T`,
assembled from the structural isomorphism `z.iso` and the second component morphism `z.snd`. -/
@[blueprint "stack_projective_bundle_chart_test_arrow"]
def stackProjectiveBundleChartTestArrow {S : Scheme.{u}} (Y : StackOver S)
    (hY : IsDeligneMumford Y.X)
    (F : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor))
    {r : ℕ} (hF : EtaleModuleHasRank F r)
    {T : Scheme.{u}} (x : StackInGroupoids.Hom (schemeStack T) Y.X)
    {b : Scheme.{u}ᵒᵖ}
    (z : CategoricalPullback ((stackProjectiveBundleProj Y hY F hF).left.app ⟨b⟩).toFunctor
      (x.app ⟨b⟩).toFunctor) :
    (Pseudofunctor.CoGrothendieck.map (stackProjectiveBundleProj Y hY F hF).left).obj
        ⟨b.unop, z.fst⟩ ⟶
      (⟨T, (x.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩⟩ : Y.X.toSchPseudofunctor.CoGrothendieck) :=
  (ι Y.X.toSchPseudofunctor b.unop).map z.iso.hom ≫
    (Pseudofunctor.CoGrothendieck.map x).map
      (⟨z.snd.down.as, eqToHom (ULift.ext (Discrete.ext (Category.comp_id z.snd.down.as).symm))⟩ :
        (⟨b.unop, z.snd⟩ : ∫ᶜ (schemeStack T).toSchPseudofunctor) ⟶ ⟨T, ⟨⟨𝟙 T⟩⟩⟩)

end HodgeAtoms.Stack
