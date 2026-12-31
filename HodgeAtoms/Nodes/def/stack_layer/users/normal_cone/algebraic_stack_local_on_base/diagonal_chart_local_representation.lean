module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete
public import Mathlib.CategoryTheory.Category.Cat
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import TauCeti.AlgebraicGeometry.Stack.TwoFiberProduct
public import TauCeti.CategoryTheory.Bicategory.Adjunction.Basic
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.algebraic_stack_local_on_base.chart_fiberwise_transport
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.algebraic_stack_local_on_base.chart_pasting_equiv
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.algebraic_stack_local_on_base.chart_lift_fiber_representation
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.instSubsingletonHom_CategoryObjLocallyDiscreteOppositeCatPre

public section

open CategoryTheory Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Once a scheme test of E' lies over a single chart of X, the diagonal of the algebraic
2-fibre product over that chart represents the corresponding pullback of any other scheme test. -/
@[blueprint "def.stack_layer.users.normal_cone.algebraic_stack_local_on_base.diagonal_chart_local_representation"]
theorem diagonal_local_chart_representation
    {X E' : StackInGroupoids.{u}} {I : Type u}
    (V : I → Scheme.{u})
    (v : ∀ i, StackInGroupoids.Hom (schemeStack (V i)) X)
    (π' : StackInGroupoids.Hom E' X)
    (i : I)
    (hv_etale : IsRepresentableWith (HoldsViaSome @Etale) (v i))
    (hfib : IsAlgebraicStack (StackInGroupoids.twoFiberProduct π' (v i)))
    (U : Scheme.{u}) (w : StackInGroupoids.Hom (schemeStack U) E')
    (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) E')
    (W : Scheme.{u})
    (q : StackInGroupoids.Hom (schemeStack W) (schemeStack T))
    (r : StackInGroupoids.Hom (schemeStack W) (schemeStack (V i)))
    (hfactor : Nonempty (@CategoryTheory.Iso
      (StackInGroupoids.Hom (schemeStack W) X)
      (Bicategory.homCategory (schemeStack W).toSchPseudofunctor X.toSchPseudofunctor)
      ((q.vcomp t).vcomp π') (r.vcomp (v i)))) :
    Nonempty (SpaceRep w (q.vcomp t)) := by
  obtain ⟨κ⟩ := hfactor
  obtain ⟨R₀⟩ := hv_etale.2.2 U (w.vcomp π')
  -- The pasting child provides the lift `σ` of `(second projection after w, first projection)`
  -- into the algebraic 2-fibre product, and a fibre-wise equivalence from the 2-fibre product
  -- of `σ` and the lift `a` of `(q.vcomp t, r, κ)` to the goal 2-fibre product.
  have hpasting :
      ∃ (σ : TauCeti.Stack.twoFiberProduct.{u + 1, u} (v i) (w.vcomp π') ⟶
          TauCeti.Stack.twoFiberProduct.{u + 1, u} π' (v i))
        (e : TauCeti.Stack.twoFiberProduct.{u + 1, u} σ
            (twoFibreProductLift π' (v i) (q.vcomp t) r κ) ⟶
          TauCeti.Stack.twoFiberProduct.{u + 1, u} w (q.vcomp t)),
        ∀ b : Scheme.{u}ᵒᵖ, (e.app ⟨b⟩).toFunctor.IsEquivalence :=
    chart_pasting_equiv π' (v i) w t q r κ
  obtain ⟨σ, e, he⟩ := hpasting
  -- The representation child represents the 2-fibre product of `σ` and `a` over the algebraic
  -- 2-fibre product, using the representability of the lift `a` itself (`hfib.diagonal` applied
  -- to `a`) and the representation `R₀` of `h_V ×_X h_U` supplied by the étale representability
  -- of the chart.
  have ha : IsRepresentableWith (fun _ _ _ => True)
      (twoFibreProductLift π' (v i) (q.vcomp t) r κ) := hfib.diagonal _ _
  have hthinK : ∀ (b : Scheme.{u}ᵒᵖ)
      (c d : (TauCeti.Stack.twoFiberProduct.{u + 1, u} (v i) (w.vcomp π')).obj ⟨b⟩),
      Subsingleton (c ⟶ d) := by
    intro b c d
    have hV : IsDiscrete ((schemeStack (V i)).toSchPseudofunctor.obj ⟨b⟩) :=
      TauCeti.AlgebraicGeometry.StackInGroupoids.isDiscrete_ofSheaf_obj _ _
    have hU : IsDiscrete ((schemeStack U).toSchPseudofunctor.obj ⟨b⟩) :=
      TauCeti.AlgebraicGeometry.StackInGroupoids.isDiscrete_ofSheaf_obj _ _
    refine ⟨fun m₁ m₂ => ?_⟩
    obtain ⟨f₁, s₁, w₁⟩ := m₁
    obtain ⟨f₂, s₂, w₂⟩ := m₂
    have hf : f₁ = f₂ := Subsingleton.elim _ _
    have hs : s₁ = s₂ := Subsingleton.elim _ _
    subst hf; subst hs
    rfl
  obtain ⟨R⟩ := chart_lift_fiber_representation (v i) (w.vcomp π')
    (a := twoFibreProductLift π' (v i) (q.vcomp t) r κ) σ R₀ ha hthinK
  obtain ⟨S, _, _⟩ := chart_fiberwise_transport R e he
  exact ⟨S⟩

end HodgeAtoms.Stack
