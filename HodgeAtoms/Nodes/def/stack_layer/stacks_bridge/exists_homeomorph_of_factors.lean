module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Topology.Maps.Basic

public section

namespace HodgeAtoms.Stack.StacksBridge

/-- Two continuous open surjections from a common topological space with the same fibres induce a
homeomorphism between the targets, compatible with the two maps. -/
@[blueprint "def.stack_layer.stacks_bridge.exists_homeomorph_of_factors"]
theorem exists_homeomorph_of_factors {X Y Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] {f : X → Y} {g : X → Z}
    (hf : Continuous f) (hfopen : IsOpenMap f) (hfsurj : Function.Surjective f)
    (hg : Continuous g) (hgopen : IsOpenMap g) (hgsurj : Function.Surjective g)
    (hker : ∀ x x', f x = f x' ↔ g x = g x') :
    ∃ e : Y ≃ₜ Z, ∀ x, e (f x) = g x := by
  classical
  refine ⟨{ toFun := fun y => g (hfsurj y).choose
            invFun := fun z => f (hgsurj z).choose
            left_inv := ?_
            right_inv := ?_
            continuous_toFun := ?_
            continuous_invFun := ?_ }, fun x => ?_⟩
  · intro y
    show f (hgsurj (g (hfsurj y).choose)).choose = y
    have h1 : f (hgsurj (g (hfsurj y).choose)).choose = f (hfsurj y).choose :=
      (hker _ _).2 (hgsurj (g (hfsurj y).choose)).choose_spec
    rw [h1, (hfsurj y).choose_spec]
  · intro z
    show g (hfsurj (f (hgsurj z).choose)).choose = z
    have h1 : g (hfsurj (f (hgsurj z).choose)).choose = g (hgsurj z).choose :=
      (hker _ _).1 (hfsurj (f (hgsurj z).choose)).choose_spec
    rw [h1, (hgsurj z).choose_spec]
  · apply ((hfopen.isQuotientMap hf hfsurj).continuous_iff).2
    have : (fun y => g (hfsurj y).choose) ∘ f = g := by
      funext x
      exact (hker _ _).1 (hfsurj (f x)).choose_spec
    rw [this]; exact hg
  · apply ((hgopen.isQuotientMap hg hgsurj).continuous_iff).2
    have : (fun z => f (hgsurj z).choose) ∘ g = f := by
      funext x
      exact (hker _ _).2 (hgsurj (g x)).choose_spec
    rw [this]; exact hf
  · exact (hker _ _).1 (hfsurj (f x)).choose_spec

end HodgeAtoms.Stack.StacksBridge
