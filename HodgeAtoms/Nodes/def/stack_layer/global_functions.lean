module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Scheme

/-!
# Global functions of a presheaf on schemes

For a presheaf of sets `V` on the category of all schemes, the ring `Γ(V, O_V)` of global
functions: the flat sections of the functor `(T, x) ↦ Γ(T, O_T)` on the category of elements
of `V`, i.e. families `s_{(T,x)} ∈ Γ(T, O_T)` for `x ∈ V(T)` with `u^* s_{(T,x)} = s_{(T', u^* x)}`
for every `u : T' ⟶ T`. Equivalently, morphisms of presheaves `V ⟶ O` to `O : T ↦ Γ(T, O_T)`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

universe w u

namespace HodgeAtoms.Stack

/-- The ring `Γ(V, O_V)` of global functions of a presheaf of sets `V` on schemes: the flat
sections of `(T, x) ↦ Γ(T, O_T)` over the category of elements of `V` (Mathlib's
`RingCat.sectionsSubring`), a subring of the product ring. -/
@[blueprint "def.stack_layer.global_functions"]
def globalFunctions (V : Scheme.{u}ᵒᵖ ⥤ Type w) :
    Subring (∀ j : V.Elements, (Functor.Elements.π V ⋙ Scheme.Γ).obj j) :=
  RingCat.sectionsSubring (Functor.Elements.π V ⋙ Scheme.Γ ⋙ forget₂ CommRingCat RingCat)


end HodgeAtoms.Stack
