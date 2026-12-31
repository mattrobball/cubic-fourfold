module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.marked_map_reindex_slice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization.api.reindex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.stable_map_relabeling_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.presentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.stable_map_relabeling_morphism.left_eq.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.presentation.api
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.extension_along_inclusion

public noncomputable section

open CategoryTheory Opposite Bicategory Limits
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option cleanup.letToHave false

theorem StableMapMarkedCotangentPresentation.relabel_cell
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (τ : Equiv.Perm (Fin n)) {hM : IsDeligneMumford (stableMapDMRealization Y n β).X}
    (p : StableMapMarkedCotangentPresentation Y n β hM) :
    letI := degreeStableMapProperty_isClosed Y n β
    let r := markedMapReindexSlice Y.structureMap n (degreeStableMapProperty Y n β) τ
      (fun T η hη => degreeStableMapProperty_reindex Y n β (T := T) η τ hη)
    let _M := (stableMapDMRealization Y n β).X
    let R := stableMapRelabelingMorphism Y n β τ
    let A₀ := sliceExtension (degreeStableMapProperty Y n β).fullsubcategory
    let R' : A₀ ⟶ A₀ := R.left
    let A := (Over.forget (Spec (.of ℂ))).op.toPseudofunctor
    Nonempty (p.iM ≫ A.whiskerLeft R' ≅ r ≫ p.iM) := by
  let := degreeStableMapProperty_isClosed Y n β
  intro r M R A₀ R' A
  have hR := sliceInclusion_mapIso r p.isSliceInclusion_iM p.isSliceInclusion_iM
  have hr : R' = sliceExtensionMap r :=
    stableMapRelabelingMorphism_left_eq_sliceExtensionMap Y n β τ
  let cellProp (u : A₀ ⟶ A₀) := Nonempty (p.iM ≫ A.whiskerLeft u ≅ r ≫ p.iM)
  exact Eq.mpr (congrArg cellProp hr) hR

end HodgeAtoms.Stack
