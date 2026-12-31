module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.instSubsingletonHom_CategoryObjLocallyDiscreteOppositeCatPre

/-!
# Fibres of the 2-fibre product of the atlas chart lift are thin groupoids

The categorical pullback of the lift `L : h_Y ⟶ X ×_S h_T` and a test map
`t' : h_{T'} ⟶ X ×_S h_T` has groupoid fibres with at most one morphism
between any two objects: a morphism there is a pair of morphisms in the
discrete fibres of `h_Y` and `h_{T'}`, and those are unique.
-/

public section

open CategoryTheory Bicategory AlgebraicGeometry Limits TauCeti.AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- The fibre categories of the 2-fibre product of the lift with a test map from a
scheme stack are groupoids, and have at most one morphism between any two objects. -/
@[blueprint "def.stack_layer.users.relative_duality.atlas_chart_lift_fibre_data_thin"]
theorem atlas_chart_lift_fibre_data_thin
    {X S : StackInGroupoids.{u}} (p : StackInGroupoids.Hom X S)
    (V : SmoothAtlas S.toSchPseudofunctor)
    {T Y : Scheme.{u}} (t : StackInGroupoids.Hom (schemeStack T) S)
    (f : (schemeStack Y).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (g : (schemeStack Y).toSchPseudofunctor ⟶
      (schemeStack T).toSchPseudofunctor)
    (θ : (f ≫ p) ≅ (g ≫ t))
    (hf : IsRepresentableWith (fun _ _ _ => True) f)
    (T' : Scheme.{u})
    (t' : (schemeStack T').toSchPseudofunctor ⟶
      (twoFibreProductStack p t).toSchPseudofunctor)
    (L : (schemeStack Y).toSchPseudofunctor ⟶
      (twoFibreProductStack p t).toSchPseudofunctor)
    (hL : L = twoFibreProductLift p t f g θ) :
    (∀ b : Scheme.{u}ᵒᵖ, IsGroupoid (CategoricalPullback
      (L.app ⟨b⟩).toFunctor (t'.app ⟨b⟩).toFunctor)) ∧
    (∀ (b : Scheme.{u}ᵒᵖ)
      (c d : CategoricalPullback (L.app ⟨b⟩).toFunctor
        (t'.app ⟨b⟩).toFunctor), Subsingleton (c ⟶ d)) := by
  constructor
  · intro b
    infer_instance
  · intro b c d
    constructor
    intro φ ψ
    apply CategoricalPullback.hom_ext
    · exact Discrete.hom_eq
    · exact Discrete.hom_eq

end HodgeAtoms.Stack
