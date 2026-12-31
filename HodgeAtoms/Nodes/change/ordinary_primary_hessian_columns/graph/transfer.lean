module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.marked_map_reindex_slice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization.api.reindex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.stable_map_relabeling_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.presentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.presentation.api
import HodgeAtoms.Nodes.change.ordinary_primary_hessian_columns.presentation_relabel
import HodgeAtoms.Nodes.change.ordinary_primary_hessian_columns.absolute_relabel
import HodgeAtoms.Nodes.change.ordinary_primary_hessian_columns.graph.groupoid
import HodgeAtoms.Nodes.change.ordinary_primary_hessian_columns.graph.comparison

public noncomputable section

open CategoryTheory Opposite Bicategory Limits
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option cleanup.letToHave false

/-- Transfer the relabelling of the tautological curve from the slice to
any marked cotangent presentation of the stable-map stack. -/
theorem StableMapMarkedCotangentPresentation.relabel_comparisons
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (τ : Equiv.Perm (Fin n)) {hM : IsDeligneMumford (stableMapDMRealization Y n β).X}
    (p : StableMapMarkedCotangentPresentation Y n β hM) :
    letI := degreeStableMapProperty_isClosed Y n β
    let r := markedMapReindexSlice Y.structureMap n (degreeStableMapProperty Y n β) τ
      (fun T η hη => degreeStableMapProperty_reindex Y n β (T := T) η τ hη)
    let _M := (stableMapDMRealization Y n β).X
    let R := stableMapRelabelingMorphism Y n β τ
    let U := tautologicalCurve Y n β
    ∀ ρ : U.1 ⟶ U.1, (∀ a, (ρ.app a).toFunctor.IsEquivalence) →
      Nonempty (ρ ≫ U.2 ≅ U.2 ≫ liftStrongTrans.{1} r) →
      (∀ i, Nonempty (universalSections Y n β (τ i) ≫ ρ ≅
        liftStrongTrans.{1} r ≫ universalSections Y n β i)) →
      let A₀ := sliceExtension (degreeStableMapProperty Y n β).fullsubcategory
      let proj : p.U.toSchPseudofunctor ⟶ A₀ := p.π
      let sec : Fin n → (A₀ ⟶ p.U.toSchPseudofunctor) := p.σ
      let R' : A₀ ⟶ A₀ := R.left
      ∃ φ : p.U.toSchPseudofunctor ⟶ p.U.toSchPseudofunctor,
        (∀ T : Scheme.{0}, (φ.app ⟨op T⟩).toFunctor.IsEquivalence) ∧
        Nonempty (φ ≫ proj ≅ proj ≫ R') ∧ ∀ i, Nonempty (sec (τ i) ≫ φ ≅ R' ≫ sec i) := by
  let := degreeStableMapProperty_isClosed Y n β
  intro r M R U ρ hρ hp hs A₀ proj sec R'
  have hu (a : LocallyDiscrete Scheme.{0}ᵒᵖ) :
      (p.eU.app a).toFunctor.IsEquivalence := p.eU_isEquivalence a.as.unop
  let eM := p.exists_jM_iso_liftStrongTrans.choose
  have cell := StableMapMarkedCotangentPresentation.relabel_cell Y n β τ p
  have hg := StableMapMarkedCotangentPresentation.curve_groupoid Y n β p
  exact @exists_relabel_of_slice_presentation (Spec (.of ℂ))
    (degreeStableMapProperty Y n β).fullsubcategory U.1 p.U.toSchPseudofunctor (Fin n)
    U.2 (universalSections Y n β) p.iM p.isSliceInclusion_iM p.iU p.isSliceInclusion_iU
    p.jM eM p.exists_jM_iso_liftStrongTrans.choose_spec p.eU hu proj sec
    p.projection_on_slice p.sections_on_slice hg τ r R' cell.some ρ hρ hp.some hs

end HodgeAtoms.Stack
