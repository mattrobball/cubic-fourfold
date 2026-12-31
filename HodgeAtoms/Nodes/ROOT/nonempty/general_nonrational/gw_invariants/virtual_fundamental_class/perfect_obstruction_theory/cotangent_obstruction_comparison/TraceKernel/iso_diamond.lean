module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.module_pullback_square_mate
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.ringed_topos_chart_cell_pasting
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.ringed_topos_chart_cell_pasting.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_two_cell_whisker_comp_alpha
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_two_cell_whisker_second_comp_alpha
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso.api.etaleRingedToposTwoCellIso_trans
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso.api.etaleRingedToposTwoCellIso_symm_alpha
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_pullback_coherence.etale_ringed_topos_composition_pentagon
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.associator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.iso_api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_topos_iso_symm.api


public noncomputable section
open CategoryTheory TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
universe u

/-- Transport a commuting diamond along four changes of parenthesization. -/
theorem traceKernel_iso_diamond {T : Type*} [Category* T]
    {A₁ B₁ N₁ M₁ Z₁ Y₁ : T}
    (t₁ : A₁ ≅ B₁) (n₁ : B₁ ≅ N₁) (m₁ : A₁ ≅ M₁)
    (r₁ : N₁ ≅ Z₁) (a₁ : Z₁ ≅ Y₁) (s₁ : M₁ ≅ Y₁)
    (h₁ : t₁ ≪≫ n₁ ≪≫ r₁ ≪≫ a₁ = m₁ ≪≫ s₁)
    {A₂ B₂ N₂ M₂ Z₂ Y₂ : T}
    (t₂ : A₂ ≅ B₂) (n₂ : B₂ ≅ N₂) (m₂ : A₂ ≅ M₂)
    (r₂ : N₂ ≅ Z₂) (a₂ : Z₂ ≅ Y₂) (s₂ : M₂ ≅ Y₂)
    (h₂ : t₂ ≪≫ n₂ ≪≫ r₂ ≪≫ a₂ = m₂ ≪≫ s₂)
    {A₃ B₃ N₃ M₃ Z₃ Y₃ : T}
    (t₃ : A₃ ≅ B₃) (n₃ : B₃ ≅ N₃) (m₃ : A₃ ≅ M₃)
    (r₃ : N₃ ≅ Z₃) (a₃ : Z₃ ≅ Y₃) (s₃ : M₃ ≅ Y₃)
    (h₃ : t₃ ≪≫ n₃ ≪≫ r₃ ≪≫ a₃ = m₃ ≪≫ s₃)
    {A₄ B₄ N₄ M₄ Z₄ Y₄ : T}
    (t₄ : A₄ ≅ B₄) (n₄ : B₄ ≅ N₄) (m₄ : A₄ ≅ M₄)
    (r₄ : N₄ ≅ Z₄) (a₄ : Z₄ ≅ Y₄) (s₄ : M₄ ≅ Y₄)
    (h₄ : t₄ ≪≫ n₄ ≪≫ r₄ ≪≫ a₄ = m₄ ≪≫ s₄)

    (w₁ : B₁ ≅ B₂) (w₂ : A₂ ≅ A₃) (w₃ : A₁ ≅ A₄) (w₄ : B₄ ≅ B₃)
    (u₁ : N₁ ≅ N₂) (u₂ : M₂ ≅ M₃) (u₃ : M₁ ≅ M₄) (u₄ : N₄ ≅ N₃)
    (k₁ : n₁ ≪≫ u₁ = w₁ ≪≫ n₂) (k₂ : w₂ ≪≫ m₃ = m₂ ≪≫ u₂)
    (k₃ : w₃ ≪≫ m₄ = m₁ ≪≫ u₃) (k₄ : n₄ ≪≫ u₄ = w₄ ≪≫ n₃)
    (he : t₁ ≪≫ w₁ ≪≫ t₂.symm ≪≫ w₂ ≪≫ t₃ = w₃ ≪≫ t₄ ≪≫ w₄) :
    a₁.symm ≪≫ (r₁.symm ≪≫ u₁ ≪≫ r₂) ≪≫ a₂ ≪≫ (s₂.symm ≪≫ u₂ ≪≫ s₃) =
    (s₁.symm ≪≫ u₃ ≪≫ s₄) ≪≫ a₄.symm ≪≫ (r₄.symm ≪≫ u₄ ≪≫ r₃) ≪≫ a₃ := by
  have e₁ : t₁ = m₁ ≪≫ s₁ ≪≫ a₁.symm ≪≫ r₁.symm ≪≫ n₁.symm := by
    rw [← Iso.trans_assoc m₁, ← h₁]; ext; simp
  have e₂ : t₂ = m₂ ≪≫ s₂ ≪≫ a₂.symm ≪≫ r₂.symm ≪≫ n₂.symm := by
    rw [← Iso.trans_assoc m₂, ← h₂]; ext; simp
  have e₃ : t₃ = m₃ ≪≫ s₃ ≪≫ a₃.symm ≪≫ r₃.symm ≪≫ n₃.symm := by
    rw [← Iso.trans_assoc m₃, ← h₃]; ext; simp
  have e₄ : t₄ = m₄ ≪≫ s₄ ≪≫ a₄.symm ≪≫ r₄.symm ≪≫ n₄.symm := by
    rw [← Iso.trans_assoc m₄, ← h₄]; ext; simp
  have f₁ : w₁ = n₁ ≪≫ u₁ ≪≫ n₂.symm := by
    rw [← Iso.trans_assoc n₁, k₁]; ext; simp
  have f₂ : w₂ = m₂ ≪≫ u₂ ≪≫ m₃.symm := by
    rw [← Iso.trans_assoc m₂, ← k₂]; ext; simp
  have f₃ : w₃ = m₁ ≪≫ u₃ ≪≫ m₄.symm := by
    rw [← Iso.trans_assoc m₁, ← k₃]; ext; simp
  have f₄ : w₄ = n₄ ≪≫ u₄ ≪≫ n₃.symm := by
    rw [← Iso.trans_assoc n₄, k₄]; ext; simp
  rw [e₁, e₂, e₃, e₄, f₁, f₂, f₃, f₄] at he
  have hh := congrArg (fun z => s₁.inv ≫ m₁.inv ≫ z.hom ≫ n₃.hom ≫ r₃.hom ≫ a₃.hom) he
  apply Iso.ext
  simpa using hh

end HodgeAtoms.Stack
