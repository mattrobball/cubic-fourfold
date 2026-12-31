module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift_public.lift_comp_inclusion

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Lift a `StackOver.Hom φ : G ⟶ X` into a closed substack `W.toStackOver X` when every object
in the image of `φ` satisfies `W.objects.prop`. -/
def ClosedSubstack.liftOverStack {B : Scheme.{u}} {G X : StackOver B}
    (W : ClosedSubstack X.X) (φ : StackOver.Hom G X)
    (h : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (w : G.X.toSchPseudofunctor.obj T),
      W.objects.prop T ((φ.left.app T).toFunctor.obj w)) :
    StackOver.Hom G (W.toStackOver X) :=
  Over.homMk (W.lift φ.left h) (by
    change Pseudofunctor.StrongTrans.vcomp (W.lift φ.left h)
      (Pseudofunctor.StrongTrans.vcomp (W.inclusionOver X).left X.toBase) = G.toBase
    have key : ∀ {a b c d : StackInGroupoids.{u}} (f : a ⟶ b) (g : b ⟶ c) (m : a ⟶ c)
        (t : c ⟶ d) (s : a ⟶ d), f ≫ g = m → m ≫ t = s → f ≫ g ≫ t = s := by
      intro a b c d f g m t s h1 h2
      rw [← Category.assoc, h1, h2]
    exact key (W.lift φ.left h) (W.inclusionOver X).left φ.left X.toBase G.toBase
      (W.lift_comp_inclusion φ.left h) (Over.w φ))

/-- The lift into a closed substack followed by the inclusion is the original morphism. -/
theorem ClosedSubstack.liftOverStack_comp {B : Scheme.{u}} {G X : StackOver B}
    (W : ClosedSubstack X.X) (φ : StackOver.Hom G X)
    (h : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (w : G.X.toSchPseudofunctor.obj T),
      W.objects.prop T ((φ.left.app T).toFunctor.obj w)) :
    (W.liftOverStack φ h).left ≫ (W.inclusionOver X).left = φ.left :=
  W.lift_comp_inclusion φ.left h

/-- Criterion for `W.lift φ h : G ⟶ W.toStack` to be a fiberwise equivalence: `φ` is fiberwise
full and faithful, and every object of `W` is isomorphic to an object in the image of `φ`. -/
theorem closedSubstack_lift_isFiberwiseEquiv {G X : StackInGroupoids.{u}}
    (W : ClosedSubstack X) (φ : StackInGroupoids.Hom G X)
    (h : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (w : G.toSchPseudofunctor.obj T),
      W.objects.prop T ((φ.app T).toFunctor.obj w))
    (hFull : ∀ T, (φ.app T).toFunctor.Full)
    (hFaith : ∀ T, (φ.app T).toFunctor.Faithful)
    (hEss : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : X.toSchPseudofunctor.obj T),
      W.objects.prop T x →
      ∃ w : G.toSchPseudofunctor.obj T, Nonempty ((φ.app T).toFunctor.obj w ≅ x)) :
    (W.lift φ h).IsFiberwiseEquiv := by
  refine (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mpr fun S => ?_
  let T : LocallyDiscrete Scheme.{u}ᵒᵖ := .mk (op S)
  change ((W.lift φ h).app T).toFunctor.IsEquivalence
  haveI : (φ.app T).toFunctor.Full := hFull T
  haveI : (φ.app T).toFunctor.Faithful := hFaith T
  let F := ((W.lift φ h).app T).toFunctor
  have hF_full : F.Full := ⟨fun {a b} f =>
    ⟨(φ.app T).toFunctor.preimage f.hom, by
      apply ObjectProperty.hom_ext
      exact (φ.app T).toFunctor.map_preimage f.hom⟩⟩
  have hF_faith : F.Faithful := ⟨fun {a b} f₁ f₂ hEq =>
    (φ.app T).toFunctor.map_injective (congrArg (·.hom) hEq)⟩
  have hF_ess : F.EssSurj := ⟨fun x => by
    obtain ⟨w, ⟨e⟩⟩ := hEss T x.obj x.property
    exact ⟨w, ⟨ObjectProperty.isoMk (W.objects.prop T) e⟩⟩⟩
  exact { }

end HodgeAtoms.Stack
