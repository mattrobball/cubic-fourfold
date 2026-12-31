module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_fst_fibre
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_fst_fibre_naturality_objectwise
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_fst_fibre_naturality_components

/-! # Naturality of the fibre comparison -/

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

variable {X : SchPseudofunctor.{u}} {P : ∀ ⦃A B : Scheme.{u}⦄, (A ⟶ B) → Prop}
  (U₁ U₂ : AlgebraicSpaceEtaleObject X P)
  (hW : IsAlgebraicSpace (chartFibrePresheaf U₁ U₂)) (T : Scheme.{u})
  (t : (schemeStack T).toSchPseudofunctor.StrongTrans (ofAlgSpace U₁.V).toSchPseudofunctor)

/-- Naturality of the fibre comparison under scheme maps: for `u : b ⟶ b'`, restricting along `u`
in the 2-fibre product of `v₂` and `v₁ ∘ t` and then applying the fibre comparison at `b'` is
isomorphic to applying the fibre comparison at `b` and then restricting along `u` in the base change
of the chart projection `W → V₁` along `t`. -/
@[blueprint "def.stack_layer.users.relative_duality.chart_fibre_fst_fibre_naturality"]
theorem chartFibreFstFibreNat : ∀ {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b'),
    Nonempty (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (U₂.v) (t.vcomp U₁.v) u ⋙ chartFibreFstFibre U₁ U₂ hW T t b' ≅
      chartFibreFstFibre U₁ U₂ hW T t b ⋙
        TauCeti.Stack.twoFiberProduct.map.{u + 1, u} (chartFibreFstSpaceHom U₁ U₂ hW) t u) := by
  intro b b' u
  let c := fun x => Classical.choice (chartFibreFstFibreNatObj U₁ U₂ hW T t u x)
  refine ⟨NatIso.ofComponents c ?_⟩
  intro x y f
  exact chartFibreFstFibreNatComponents U₁ U₂ hW T t u c f
