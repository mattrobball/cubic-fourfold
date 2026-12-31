module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_chart_quotient

public section

open TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

/-- Two relative cone chart quotient presentations on the same chart with the same
smooth atlas are equal, because `IsChartCotangentDifferential` uniquely pins both
the tangent-dual sheaf and the conormal differential, and all remaining fields are
propositional. -/
@[blueprint "relative_cone_chart_quotient_presentation_unique"]
theorem relativeConeChartQuotientPresentation_unique
    {S X : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X S}
    {c : RelativeConeEmbeddingChart p}
    {P₁ P₂ : RelativeConeChartQuotientPresentation c}
    (hAtlas : P₁.smoothAtlas = P₂.smoothAtlas) :
    P₁ = P₂ := by
  cases P₁ with
  | mk hS₁ a₁ t₁ hc₁ d₁ hcot₁ ht₁ hcon₁ =>
    cases P₂ with
    | mk hS₂ a₂ t₂ hc₂ d₂ hcot₂ ht₂ hcon₂ =>
      dsimp only at hAtlas
      subst hAtlas
      have hhS : hS₁ = hS₂ := rfl
      subst hhS
      have hSig := Eq.trans hcot₁.eq_model hcot₂.eq_model.symm
      cases t₁ with
      | mk obj₁ prop₁ =>
        cases t₂ with
        | mk obj₂ prop₂ =>
          dsimp only at hSig
          cases hSig
          rfl

end HodgeAtoms.Stack
