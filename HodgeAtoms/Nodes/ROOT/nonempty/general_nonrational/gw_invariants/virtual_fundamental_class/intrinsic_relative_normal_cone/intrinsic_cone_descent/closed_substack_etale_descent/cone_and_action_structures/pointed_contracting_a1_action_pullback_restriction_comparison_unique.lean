module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.scalar_section_on_test

public noncomputable section

open CategoryTheory Limits Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack CategoricalPullback
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Cones

universe u

set_option quotPrecheck false
local notation "restriction(" F ", " f ")" => ((F).map (f).op.toLoc).toFunctor

/-- A scalar-section restriction comparison with identity on the stack coordinate is unique. -/
@[blueprint "pointed_contracting_a1_action_pullback_restriction_comparison_unique"]
theorem scalarSectionRestrictionComparisonHomUnique {S : Scheme.{u}}
    (Y W : StackInGroupoids.{u})
    (qY : W.toSchPseudofunctor ⟶ Y.toSchPseudofunctor)
    (pY : Y.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor)
    {T T' : Scheme.{u}} (f : T' ⟶ T) (s : Γ(T, ⊤))
    (c₁ c₂ : restriction(W.toSchPseudofunctor, f) ⋙
        scalarSectionOnTest (S := S) (X := Y) (Z := W) qY pY T' (f.appTop s) ≅
      scalarSectionOnTest (S := S) (X := Y) (Z := W) qY pY T s ⋙
        restriction(actionDomain Y W qY pY, f))
    (h₁ : ∀ w : (W.toSchPseudofunctor).obj ⟨op T⟩, (c₁.hom.app w).snd = 𝟙 _)
    (h₂ : ∀ w : (W.toSchPseudofunctor).obj ⟨op T⟩, (c₂.hom.app w).snd = 𝟙 _) :
    ∀ w : (W.toSchPseudofunctor).obj ⟨op T⟩, c₁.hom.app w = c₂.hom.app w := by
  intro w
  apply CategoricalPullback.hom_ext
  · apply CategoricalPullback.hom_ext
    · exact Discrete.hom_eq
    · have hw₁ := (c₁.hom.app w).w
      have hw₂ := (c₂.hom.app w).w
      simp only [h₁ w, h₂ w] at hw₁ hw₂
      have hx₁ := (Iso.comp_inv_eq (((scalarSectionOnTest qY pY T s ⋙
        ((actionDomain Y W qY pY).map f.op.toLoc).toFunctor).obj w).iso.symm)).mp hw₁
      have hx₂ := (Iso.comp_inv_eq (((scalarSectionOnTest qY pY T s ⋙
        ((actionDomain Y W qY pY).map f.op.toLoc).toFunctor).obj w).iso.symm)).mp hw₂
      exact hx₁.trans hx₂.symm
  · rw [h₁ w, h₂ w]

end HodgeAtoms.Cones
