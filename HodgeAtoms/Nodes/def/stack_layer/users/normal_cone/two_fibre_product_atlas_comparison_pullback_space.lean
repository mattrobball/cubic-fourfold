module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
import HodgeAtoms.Nodes.«def».stack_layer.alg_space_pullback

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Limits TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The pullback over a scheme of the representing spaces of two test fibres is an algebraic
space, and its two projections form the pullback square. -/
@[blueprint "def.stack_layer.users.normal_cone.two_fibre_product_atlas_comparison_pullback_space"]
theorem twoFibreProduct_atlasComparison_pullbackSpace
    {F₁ G₁ F₂ G₂ : SchPseudofunctor.{u}}
    {f₁ : F₁ ⟶ G₁} {f₂ : F₂ ⟶ G₂}
    {T : Scheme.{u}}
    {t₁ : (schemeStack T).toSchPseudofunctor ⟶ G₁}
    {t₂ : (schemeStack T).toSchPseudofunctor ⟶ G₂}
    (R₁ : SpaceRep f₁ t₁) (R₂ : SpaceRep f₂ t₂) :
    ∃ (S : SchemePresheaf.{u}) (p₁ : S ⟶ R₁.space) (p₂ : S ⟶ R₂.space),
      IsAlgebraicSpace S ∧ IsPullback p₁ p₂ R₁.toBase R₂.toBase := by
  let S : SchemePresheaf.{u} := pullback R₁.toBase R₂.toBase
  refine ⟨S, pullback.fst R₁.toBase R₂.toBase, pullback.snd R₁.toBase R₂.toBase, ?_, ?_⟩
  · exact isAlgebraicSpace_pullback R₁.toBase R₂.toBase R₁.isAlgebraicSpace
      R₂.isAlgebraicSpace (IsAlgebraicSpace.yoneda_obj T)
  · exact IsPullback.of_isLimit (pullback.isLimit R₁.toBase R₂.toBase)

end HodgeAtoms.Stack
