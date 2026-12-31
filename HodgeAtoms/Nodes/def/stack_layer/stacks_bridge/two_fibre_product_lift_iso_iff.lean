module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift.api

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.StacksBridge

universe u

/-- For a stack `X` over the stack of a scheme `S`, a morphism `h_T ⟶ h_S` and a cone
`(A : h_W ⟶ X, B : h_W ⟶ h_T, θ)`, the images of two objects `k₁ k₂` of `h_W` over `L` under the
lift `h_W ⟶ X ×_{h_S} h_T` are isomorphic exactly when `A(k₁) ≅ A(k₂)` in the fibre of `X` over
`L` and `B(k₁) = B(k₂)`: the fibres of `h_T` and `h_S` are discrete. -/
@[blueprint "def.stack_layer.stacks_bridge.two_fibre_product_lift_iso_iff"]
theorem twoFibreProductLift_obj_iso_iff {S T W : Scheme.{u}} {X : StackInGroupoids.{u}}
    (f : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor)
    (g : (schemeStack T).toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor)
    (A : (schemeStack W).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (Bm : (schemeStack W).toSchPseudofunctor ⟶ (schemeStack T).toSchPseudofunctor)
    (θ : A ≫ f ≅ Bm ≫ g) (L : Scheme.{u})
    (k₁ k₂ : (schemeStack W).toSchPseudofunctor.obj (.mk (op L))) :
    Nonempty (((twoFibreProductLift.{u, u + 1} f g A Bm θ).app (.mk (op L))).toFunctor.obj k₁ ≅
        ((twoFibreProductLift.{u, u + 1} f g A Bm θ).app (.mk (op L))).toFunctor.obj k₂) ↔
      Nonempty ((A.app (.mk (op L))).toFunctor.obj k₁ ≅ (A.app (.mk (op L))).toFunctor.obj k₂) ∧
        (Bm.app (.mk (op L))).toFunctor.obj k₁ = (Bm.app (.mk (op L))).toFunctor.obj k₂ := by
  have hobj : ∀ {Z T' : Scheme.{u}} {M N : (schemeStack Z).toSchPseudofunctor.obj ⟨Opposite.op T'⟩},
      (M ⟶ N) → M = N := by
    intro Z T' M N φ
    rcases M with ⟨⟨m⟩⟩
    rcases N with ⟨⟨n⟩⟩
    have h : m = n := CategoryTheory.Pseudofunctor.ofPresheaf.eq_of_hom φ
    subst h
    rfl
  have hsubS : ∀ {Z T' : Scheme.{u}} {M N : (schemeStack Z).toSchPseudofunctor.obj ⟨Opposite.op T'⟩}
      (φ ψ : M ⟶ N), φ = ψ := by
    intro Z T' M N φ ψ
    exact Subsingleton.elim (α := M.down ⟶ N.down) φ ψ
  constructor
  · rintro ⟨e⟩
    refine ⟨⟨(eqToIso (twoFibreProductLift_app_obj_fst.{u, u + 1} f g A Bm θ (.mk (op L)) k₁)).symm ≪≫
      asIso e.hom.fst ≪≫
      eqToIso (twoFibreProductLift_app_obj_fst.{u, u + 1} f g A Bm θ (.mk (op L)) k₂)⟩, ?_⟩
    rw [← twoFibreProductLift_app_obj_snd.{u, u + 1} f g A Bm θ (.mk (op L)) k₁,
      ← twoFibreProductLift_app_obj_snd.{u, u + 1} f g A Bm θ (.mk (op L)) k₂]
    exact hobj e.hom.snd
  · rintro ⟨⟨α⟩, hB⟩
    refine ⟨Limits.CategoricalPullback.mkIso ?_ ?_ ?_⟩
    · exact eqToIso (twoFibreProductLift_app_obj_fst.{u, u + 1} f g A Bm θ (.mk (op L)) k₁) ≪≫ α ≪≫
        (eqToIso (twoFibreProductLift_app_obj_fst.{u, u + 1} f g A Bm θ (.mk (op L)) k₂)).symm
    · exact eqToIso (twoFibreProductLift_app_obj_snd.{u, u + 1} f g A Bm θ (.mk (op L)) k₁) ≪≫
        eqToIso hB ≪≫
        (eqToIso (twoFibreProductLift_app_obj_snd.{u, u + 1} f g A Bm θ (.mk (op L)) k₂)).symm
    · exact hsubS _ _

end HodgeAtoms.Stack.StacksBridge
