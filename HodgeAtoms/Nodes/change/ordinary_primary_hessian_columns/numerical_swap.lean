module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.stable_map_relabeling_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.presentation
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_dm_separated_finite_type
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.stable_map_relabeling_morphism.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.marked_map_reindex_slice.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_map_realization_properties
import HodgeAtoms.Nodes.change.ordinary_primary_hessian_columns.correlator_swap
import HodgeAtoms.Nodes.change.ordinary_primary_hessian_columns.psi_relabel
import HodgeAtoms.Nodes.change.ordinary_primary_hessian_columns.cotangent_relabel
import Mathlib.Algebra.BigOperators.GroupWithZero.Action

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms
open Stack

local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

/-- Simultaneously exchange two neighbouring homogeneous insertions and their
psi powers in the numerical correlator, given a lift to the marked curve. -/
theorem descendantCorrelators_two_adjacent_swap_powers_of_curve_equiv
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (a b : Fin n) (h : b.val = a.val + 1)
    (d : Fin n → ℕ)
    (γ : ∀ i : Fin n, ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
      (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) (d i)))
    (D : effectiveNumericalCurveClasses Y.structureMap)
    (bs : Fin n → ℕ)
    (lift : ∀ β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over),
      let M := (stableMapDMRealization Y n β).X
      let p := chosenStableMapMarkedCotangentPresentation Y n β (stableMapDMRealization_dm Y n β).1
      let r := stableMapRelabelingMorphism Y n β (Equiv.swap a b)
      ∃ φ : StackInGroupoids.Hom p.U p.U, φ.IsFiberwiseEquiv ∧
        Nonempty (Cell(p.U, M; φ.vcomp p.π, p.π.vcomp r.left)) ∧
        ∀ i : Fin n, Nonempty (Cell(M, p.U; (p.σ (Equiv.swap a b i)).vcomp φ,
          Pseudofunctor.StrongTrans.vcomp r.left (p.σ i)))) :
    (descendantCorrelators Y n (bs ∘ Equiv.swap a b)).2 D
        (fun i => DirectSum.of _ (d (Equiv.swap a b i)) (γ (Equiv.swap a b i))) =
      (if Odd (d a : ℤ) ∧ Odd (d b : ℤ) then (-1 : ℚ) else 1) •
        (descendantCorrelators Y n bs).2 D (fun i => DirectSum.of _ (d i) (γ i)) := by
  classical
  rw [descendantNumericalCorrelator_eq_sum, descendantNumericalCorrelator_eq_sum,
    Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro β _
  let _ := degreeStableMapProperty_isClosed Y n β
  let σ := Equiv.swap a b
  let r := stableMapRelabelingMorphism Y n β σ
  have hr : StackInGroupoids.Hom.IsFiberwiseEquiv r.left :=
    (StackInGroupoids.Hom.isFiberwiseEquiv_iff r.left).mpr
      (stableMapRelabelingMorphism_isEquivalence Y n β σ)
  have hM := stableMapDMRealization_dm Y n β
  have hp := properDMStack_hom_isProper hM hM
    (stableMapDMRealization_properties.{0} Y n β).2.2.2.2.2 r
  obtain ⟨φ, hφ, ⟨eπ⟩, eσ⟩ := lift β
  have hpc := descendantPsiCapClass_relabel_of_iso Y n β σ r
    (stableMapRelabelingMorphism_obj Y n β σ) hp (fun i =>
      relabel_pullback_cotangent_iso_of_curve_equiv Y n β hM.1 r hr i (σ i)
        φ hφ eπ (eσ i).some) bs
  exact descendantCorrelators_one_adjacent_swap_powers Y n a b h d γ β bs
    (fun T η hη => degreeStableMapProperty_reindex Y n β (T := T) η σ hη)
    _ (markedMapReindexSlice_app Y.structureMap n (degreeStableMapProperty Y n β) σ _)
    r (stableMapRelabelingMorphism_isCoherentSliceComparison Y n β σ) hM hp hpc

end HodgeAtoms
