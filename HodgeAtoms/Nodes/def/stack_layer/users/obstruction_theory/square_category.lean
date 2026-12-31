module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.chart_etale_object_data
public import Mathlib.CategoryTheory.Comma.Basic

/-!
# The square category indexing `f`-maps between étale sites of algebraic spaces

New-layer restatement (over all schemes of a universe `u`, no base) of the old node
`…etale_site_cohomology.inverse_image_exact.square_category` (stated there for algebraic spaces
over `Spec ℂ` at universe 0; nothing in it uses the complex numbers). An algebraic space is
TauCeti's `AlgSpace`, regarded as a stack through `ofAlgSpace`.
-/

@[expose] public section

open CategoryTheory TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- For a morphism `c : X₁ ⟶ X₂` of algebraic spaces, the square category `Sq(c)` with its two
projections to the étale sites of scheme objects of `X₁` and `X₂`: objects are triples
`(U₁, U₂, s)` with `s : U₁ ⟶ U₂` a morphism of algebraic spaces such that `v₂ ∘ s = c ∘ v₁`
pointwise, morphisms are pairs of étale-site morphisms commuting with the `s`'s (the full
subcategory of the comma category of the two underlying-space functors). -/
@[blueprint "def.stack_layer.users.obstruction_theory.square_category"]
noncomputable def inverseImageSquareCategory (X₁ X₂ : AlgSpace.{u}) (c : X₁ ⟶ X₂) :
    let Site := fun (X : AlgSpace.{u}) =>
      InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
        (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object)
    Σ (Sq : Cat.{u + 1, u + 1}), (Sq ⥤ Site X₁) × (Sq ⥤ Site X₂) := by
  let C₁ := InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X₁).toSchPseudofunctor)
    (fun A : SchemeChartEtaleObjectData (ofAlgSpace X₁).toSchPseudofunctor => A.object)
  let C₂ := InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X₂).toSchPseudofunctor)
    (fun A : SchemeChartEtaleObjectData (ofAlgSpace X₂).toSchPseudofunctor => A.object)
  let F₁ : C₁ ⥤ AlgSpace.{u} :=
    { obj := fun U => U.object.V
      map := fun f => EtaleSiteHom.φ f.hom
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  let F₂ : C₂ ⥤ AlgSpace.{u} :=
    { obj := fun U => U.object.V
      map := fun f => EtaleSiteHom.φ f.hom
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  let valid : ObjectProperty (Comma F₁ F₂) := fun S =>
    ∀ (T : AlgebraicGeometry.Scheme.{u}ᵒᵖ) (x : (F₁.obj S.left).obj.obj T),
      ((S.right.object.v.app ⟨T⟩).toFunctor.obj
        (ULift.up (Discrete.mk (S.hom.hom.app T x)))).down.as =
      c.hom.app T (((S.left.object.v.app ⟨T⟩).toFunctor.obj
        (ULift.up (Discrete.mk x))).down.as)
  exact ⟨Cat.of valid.FullSubcategory, valid.ι ⋙ Comma.fst F₁ F₂, valid.ι ⋙ Comma.snd F₁ F₂⟩

end HodgeAtoms.Stack
