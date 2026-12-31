module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.two_fibre_product_stack
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.two_fibre_product_atlas_comparison_pullback_space
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.two_fibre_product_atlas_comparison_coherent_fibre_representation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The test fibre of a coherent atlas comparison is represented by the product of the two atlas
test fibres. -/
@[blueprint "def.stack_layer.users.normal_cone.two_fibre_product_atlas_comparison_fibre_product_representation"]
theorem twoFibreProduct_atlasComparison_fibreProductRepresentation
    {X Y Z : StackInGroupoids.{u}} (f : StackInGroupoids.Hom X Y)
    (g : StackInGroupoids.Hom Z Y)
    {U V : Scheme.{u}} (a : StackInGroupoids.Hom (schemeStack U) X)
    (b : StackInGroupoids.Hom (schemeStack V) Z)
    (R : SpaceRep (a.vcomp f) (b.vcomp g))
    (c : CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space ⟶ (twoFibreProductStack f g).toSchPseudofunctor)
    (e₁ : c ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g ≅
      R.bicategoricalEquivalence.hom ≫
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (a.vcomp f) (b.vcomp g) ≫ a))
    (e₂ : c ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g ≅
      R.bicategoricalEquivalence.hom ≫
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (a.vcomp f) (b.vcomp g) ≫ b))
    (hCoherence :
      let θ := (α_ R.bicategoricalEquivalence.hom
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (a.vcomp f) (b.vcomp g) ≫ a) f) ≪≫
        Bicategory.whiskerLeftIso R.bicategoricalEquivalence.hom
          ((α_ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (a.vcomp f) (b.vcomp g)) a f) ≪≫
            twoFibreProductComm.{u, u + 1} (a.vcomp f) (b.vcomp g) ≪≫
              (α_ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (a.vcomp f) (b.vcomp g)) b g).symm) ≪≫
        (α_ R.bicategoricalEquivalence.hom
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (a.vcomp f) (b.vcomp g) ≫ b) g).symm
      e₁.hom ▷ f ≫ θ.hom =
        (α_ c (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g) f).hom ≫
          c ◁ (twoFibreProductComm.{u, u + 1} f g).hom ≫
            (α_ c (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g) g).inv ≫ e₂.hom ▷ g)
    {T : Scheme.{u}}
    (t : (schemeStack T).toSchPseudofunctor ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} f g)
    (R₁ : SpaceRep a (t ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g))
    (R₂ : SpaceRep b (t ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g)) :
    ∃ (S : SpaceRep c t) (p₁ : S.space ⟶ R₁.space) (p₂ : S.space ⟶ R₂.space),
      IsPullback p₁ p₂ R₁.toBase R₂.toBase ∧ S.toBase = p₁ ≫ R₁.toBase := by
  obtain ⟨S, p₁, p₂, hS, hPullback⟩ :=
    twoFibreProduct_atlasComparison_pullbackSpace R₁ R₂
  obtain ⟨Q, hQ, hBase⟩ :=
    twoFibreProduct_atlasComparison_coherentFibreRepresentation
      f g a b R c e₁ e₂ hCoherence (T := T) t R₁ R₂ S hS p₁ p₂ hPullback
  subst S
  refine ⟨Q, p₁, p₂, hPullback, ?_⟩
  exact eq_of_heq hBase

end HodgeAtoms.Stack
