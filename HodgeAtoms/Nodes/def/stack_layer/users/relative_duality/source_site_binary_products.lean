module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_is_algebraic_space
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_fst_etale
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryProducts
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composition_representable_etale
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_product
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api

/-!
# Binary products in the small étale site of a Deligne--Mumford stack

New-layer restatement (all schemes of a universe `u`, no base) of the old
`etaleSite_hasBinaryProducts` (stated there over `Spec ℂ` at universe 0).
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- For a Deligne--Mumford stack `X`, the category `X_et` has binary products. -/
@[blueprint "def.stack_layer.users.relative_duality.source_site_binary_products"]
theorem etaleSite_hasBinaryProducts (X : StackInGroupoids.{u}) (hX : IsDeligneMumford X) :
    Limits.HasBinaryProducts (AlgebraicSpaceEtaleObject X.toSchPseudofunctor) := by
  have key : ∀ U₁ U₂ : AlgebraicSpaceEtaleObject X.toSchPseudofunctor,
      ∃ (P : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (p₁ : P ⟶ U₁) (p₂ : P ⟶ U₂),
        Nonempty (Limits.IsLimit (Limits.BinaryFan.mk p₁ p₂)) := by
    intro U₁ U₂
    have hW := chartFibrePresheaf_isAlgebraicSpace X hX U₁ U₂
    have hv := compositionRepresentableEtale _ _ ((isEtaleSpaceHom_iff _).1 (chartFibreFst_isEtale U₁ U₂ hW)) U₁.isEtale
    exact ⟨chartFibreObject hW hv, chartFibreProj₁ hW hv, chartFibreProj₂ hW hv,
      ⟨chartFibreIsLimit hW hv⟩⟩
  have : ∀ {A B : AlgebraicSpaceEtaleObject X.toSchPseudofunctor},
      Limits.HasLimit (Limits.pair A B) := by
    intro A B
    obtain ⟨P, p₁, p₂, ⟨h⟩⟩ := key A B
    exact Limits.HasLimit.mk ⟨_, h⟩
  exact Limits.hasBinaryProducts_of_hasLimit_pair _

end HodgeAtoms.Stack
