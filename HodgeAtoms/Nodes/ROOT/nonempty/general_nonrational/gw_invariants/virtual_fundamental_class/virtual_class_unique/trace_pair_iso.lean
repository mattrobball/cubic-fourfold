module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.unique_iso_of_bijective_trace

public noncomputable section

open CategoryTheory

namespace HodgeAtoms.Stack

/-- Two trace systems on one functor `R` with property (i) have a unique trace-compatible
isomorphism: given `t₁ : R H₁ ⟶ K`, `t₂ : R H₂ ⟶ K` such that `f ↦ R f ≫ tᵢ` is bijective at every
object, there is exactly one isomorphism `b : H₁ ≅ H₂` with `R b ≫ t₂ = t₁`. -/
@[blueprint "HodgeAtoms.Stack.tracePairIso"]
theorem tracePairIso
    {C : Type*} [Category C] {D : Type*} [Category D] (R : C ⥤ D) {K : D}
    {H₁ H₂ : C} (t₁ : R.obj H₁ ⟶ K) (t₂ : R.obj H₂ ⟶ K)
    (h₁ : ∀ X : C, Function.Bijective (fun f : X ⟶ H₁ => R.map f ≫ t₁))
    (h₂ : ∀ X : C, Function.Bijective (fun f : X ⟶ H₂ => R.map f ≫ t₂)) :
    ∃! b : H₁ ≅ H₂, R.map b.hom ≫ t₂ = t₁ :=
  uniqueIsoOfBijectiveTrace R t₁ t₂ h₁ h₂

end HodgeAtoms.Stack
