module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_fibre_product_atlas_comparison_map_data
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.two_fibre_product_atlas_comparison_fibre_product_representation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection

/-! # The comparison map of an atlas of a 2-fibre product, and its fibres -/

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Let `R` represent `h_U ×_Y h_V` (for `a : h_U ⟶ X`, `b : h_V ⟶ Z` over `Y`). There is a map
`c : R ⟶ X ×_Y Z` with the two projection isomorphisms such that for every `t : h_T ⟶ X ×_Y Z`
and representations `R₁` of `h_U ×_X h_T`, `R₂` of `h_V ×_Z h_T`, the 2-fibre product
`R ×_(X ×_Y Z) h_T` is represented by the fibre product `R₁ ×_(h_T) R₂`, over `h_T`. -/
@[blueprint "dm_fibre_product_atlas_comparison_rep"]
theorem twoFibreProduct_atlasComparison_rep
    {X Y Z : StackInGroupoids.{u}} (f : StackInGroupoids.Hom X Y) (g : StackInGroupoids.Hom Z Y)
    {U V : Scheme.{u}} (a : StackInGroupoids.Hom (schemeStack U) X)
    (b : StackInGroupoids.Hom (schemeStack V) Z)
    (R : SpaceRep (a.vcomp f) (b.vcomp g)) :
    ∃ c : CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} f g,
      Nonempty (c ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g ≅
        R.bicategoricalEquivalence.hom ≫
          TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (a.vcomp f) (b.vcomp g) ≫ a) ∧
      Nonempty (c ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g ≅
        R.bicategoricalEquivalence.hom ≫
          TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (a.vcomp f) (b.vcomp g) ≫ b) ∧
      ∀ (T : Scheme.{u}) (t : (schemeStack T).toSchPseudofunctor ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} f g)
        (R₁ : SpaceRep a (t ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g))
        (R₂ : SpaceRep b (t ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g)),
        ∃ (S : SpaceRep c t) (p₁ : S.space ⟶ R₁.space) (p₂ : S.space ⟶ R₂.space),
          IsPullback p₁ p₂ R₁.toBase R₂.toBase ∧ S.toBase = p₁ ≫ R₁.toBase := by
  obtain ⟨c, e₁, e₂, hCoherence⟩ := twoFibreProduct_atlasComparison_mapData f g a b R
  refine ⟨c, ⟨e₁⟩, ⟨e₂⟩, fun T t R₁ R₂ => ?_⟩
  exact twoFibreProduct_atlasComparison_fibreProductRepresentation
    f g a b R c e₁ e₂ hCoherence t R₁ R₂

end HodgeAtoms.Stack
