module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_curve_classes
public import Hironaka.Scheme.IdealSheaf.Order.Constructible
public import TauCeti.Topology.KrullDimension.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.effective_line_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_curve_classes.api.numericalCurveClassOfMap_mk
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.proper_cycle_pairing_push_basis_eq_image_cycle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid_public.effectiveNumericalCurveClasses

@[expose] public section

open AlgebraicGeometry CategoryTheory
open TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms.BlowupCoefficientRings

/-- The numerical class of a closed immersion of an integral one-dimensional Noetherian scheme
into a proper scheme over a field is effective. -/
@[blueprint "projective_line_closed_immersion_effective"]
theorem projectiveLineClosedImmersionEffective
    {K : Type} [Field K] {Y : Scheme}
    (w : Y ⟶ Spec (.of K)) [IsProper w]
    (C : Scheme) [IsIntegral C] [IsNoetherian C]
    (hC : topologicalKrullDim C = 1)
    (f : C ⟶ Y)
    (hf : IsClosedImmersion f) :
    HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numericalCurveClassOfMap
      w f ∈
        HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.effectiveNumericalCurveClasses
          w := by
  classical
  let : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace w
  have : IsClosedImmersion f := hf
  let : C.Over (Spec (.of K)) := ⟨f ≫ w⟩
  have : C.IsCurveOver K :=
    Scheme.isCurveOver_iff.mpr ⟨inferInstance, inferInstanceAs (IsProper (f ≫ w)), hC⟩
  let x : Y := f.base (genericPoint C)
  have hx : Order.height x = 1 := by
    have hclosure : closure ({x} : Set Y) = Set.range f := by
      simpa only [Set.image_singleton, genericPoint_closure, Set.image_univ] using
        f.isClosedEmbedding.closure_image_eq ({genericPoint C} : Set C)
    have hdim :=
      f.isClosedEmbedding.isEmbedding.toHomeomorph.isHomeomorph.topologicalKrullDim_eq
    have hheight := TauCeti.height_eq_topologicalKrullDim_closure_singleton x
    rw [hclosure, ← hdim, hC] at hheight
    exact_mod_cast hheight
  have hcycle :
      stable_map_image_cycle.imageCycle f =
        (cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group.curveEquivalence Y).symm
          (Finsupp.single ⟨x, hx⟩ 1) := by
    apply Subtype.ext
    have hpush := properCyclePairing_pushBasis_eq_imageCycle (k := K) (𝟙 Y) x hx C f rfl
    simpa only [AlgebraicCycle.map_id, Category.comp_id] using hpush.symm
  rw [numericalCurveClassOfMap_mk, hcycle]
  exact HodgeAtoms.curveCycle_mem_effectiveNumericalCurveClasses w x hx

end HodgeAtoms.BlowupCoefficientRings
