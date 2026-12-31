module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.fullyFaithfulOnFibres
import all HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.fullyFaithfulOnFibres

public section

open CategoryTheory Bicategory

namespace HodgeAtoms.Stack

universe w₁ w₂ v₁ v₂ u₁ u₂ u₃ v₃

/-- Constructor for `IsFibrewiseFullyFaithful`: it holds when whiskering 2-cells on the right
by `w` is bijective on every pair of parallel 1-morphisms into the source of `w`. -/
theorem isFibrewiseFullyFaithful_of_forall {B : Type u₁} [Bicategory.{w₁, v₁} B] {a c : B}
    (w : a ⟶ c)
    (h : ∀ (x : B) (f g : x ⟶ a), Function.Bijective (fun (η : f ⟶ g) => η ▷ w)) :
    IsFibrewiseFullyFaithful w :=
  h

end HodgeAtoms.Stack
