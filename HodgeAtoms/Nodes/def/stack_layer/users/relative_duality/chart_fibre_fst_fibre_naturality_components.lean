module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_fst_fibre

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

variable {X : SchPseudofunctor.{u}} {P : ∀ ⦃A B : Scheme.{u}⦄, (A ⟶ B) → Prop}
  (U₁ U₂ : AlgebraicSpaceEtaleObject X P)
  (hW : IsAlgebraicSpace (chartFibrePresheaf U₁ U₂)) (T : Scheme.{u})
  (t : (schemeStack T).toSchPseudofunctor.StrongTrans (ofAlgSpace U₁.V).toSchPseudofunctor)

/-- Objectwise comparison isomorphisms are natural. -/
@[blueprint "chart_fibre_fst_fibre_naturality_components"]
theorem chartFibreFstFibreNatComponents {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b')
    (c : ∀ x : CategoricalPullback (U₂.v.app ⟨b⟩).toFunctor
        ((t.vcomp U₁.v).app ⟨b⟩).toFunctor,
      (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (U₂.v) (t.vcomp U₁.v) u ⋙
          chartFibreFstFibre U₁ U₂ hW T t b').obj x ≅
        (chartFibreFstFibre U₁ U₂ hW T t b ⋙
          TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (chartFibreFstSpaceHom U₁ U₂ hW) t u).obj x) :
    ∀ {x y} (f : x ⟶ y),
      ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (U₂.v) (t.vcomp U₁.v) u ⋙
          chartFibreFstFibre U₁ U₂ hW T t b').map f) ≫ (c y).hom =
        (c x).hom ≫
          ((chartFibreFstFibre U₁ U₂ hW T t b ⋙
            TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (chartFibreFstSpaceHom U₁ U₂ hW) t u).map f) := by
  intro x y f
  apply CategoricalPullback.hom_ext
  · exact Discrete.hom_eq
  · exact Discrete.hom_eq

end HodgeAtoms.Stack
