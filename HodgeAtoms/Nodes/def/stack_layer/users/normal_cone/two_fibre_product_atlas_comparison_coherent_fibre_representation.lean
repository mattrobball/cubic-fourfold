module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.two_fibre_product_stack
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.coherent_fibre_pullback_equivalence
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.coherent_fibre_reassociation_equivalence
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.coherent_fibre_representation_package
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Limits TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A coherent atlas comparison identifies the test fibre of `c` with the pullback of the two
separate test representations, once that pullback space and its projections are fixed. -/
@[blueprint "def.stack_layer.users.normal_cone.two_fibre_product_atlas_comparison_coherent_fibre_representation"]
theorem twoFibreProduct_atlasComparison_coherentFibreRepresentation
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
    (R₂ : SpaceRep b (t ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g))
    (S : SchemePresheaf.{u}) (hS : IsAlgebraicSpace S)
    (p₁ : S ⟶ R₁.space) (p₂ : S ⟶ R₂.space)
    (hPullback : IsPullback p₁ p₂ R₁.toBase R₂.toBase) :
    ∃ Q : SpaceRep c t, Q.space = S ∧ HEq Q.toBase (p₁ ≫ R₁.toBase) := by
  let t₁ := t ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g
  let t₂ := t ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g
  let q₁ := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} a t₁
  let q₂ := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} b t₂
  let M := TauCeti.Stack.twoFiberProduct.{u + 1, u} q₁ q₂
  let π := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q₁ q₂ ≫ q₁
  obtain ⟨E₁, h₁⟩ := coherentFibrePullbackEquivalence
    a b t₁ t₂ R₁ R₂ S p₁ p₂ hPullback
  obtain ⟨E₂, h₂⟩ := coherentFibreReassociationEquivalence
    f g a b R c e₁ e₂ hCoherence (T := T) t
  exact coherentFibreRepresentationPackage c t hS M π E₁ E₂
    (p₁ ≫ R₁.toBase) (Classical.choice h₁) (Classical.choice h₂)

end HodgeAtoms.Stack
