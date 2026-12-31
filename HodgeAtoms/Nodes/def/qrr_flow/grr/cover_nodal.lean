module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.scheme_cover
import HodgeAtoms.Nodes.«def».qrr_flow.grr.cover_prestable
public import StacksFrontier.AlgebraicGeometry.F6Rank136.AtWorstNodalRelativeDimensionOne
import HodgeAtoms.Nodes.«def».stack_layer.users.degree_substack.at_worst_nodal_spec_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.degree_substack.syntomic_relative_dimension_bridge
import StacksFrontier.AlgebraicGeometry.Curves.NodalFamilyCriterion
import TauCeti.AlgebraicGeometry.Curves.Node.Fiber
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component.component_empty_case
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.api
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_dm_separated_finite_type
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.universal_curve_projective_factorization.polarization_power_embedding

/-! # The ambient curve of a scheme cover is at worst nodal -/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

open Stack QRR

set_option backward.isDefEq.respectTransparency false

local notation "B₀" => Spec (CommRingCat.of ℂ)
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β

/-- Tau Ceti's at-worst-nodal property implies the Stacks one: syntomicity transports by
`syntomic_relative_dimension_bridge`, and unramifiedness of the singular subscheme is tested
fibrewise, where over a residue field the two notions agree by `atWorstNodal_spec_iff`. -/
theorem isAtWorstNodal_of_tauCeti {X S : Scheme.{0}} {f : X ⟶ S}
    (h : TauCeti.AlgebraicGeometry.AtWorstNodalOfRelativeDimensionOne f) :
    Stacks.AlgebraicGeometry.IsAtWorstNodalOfRelativeDimensionOne f := by
  have hsyn : TauCeti.AlgebraicGeometry.SyntomicOfRelativeDimension 1 f := h.syntomic
  haveI := hsyn
  haveI : LocallyOfFinitePresentation f :=
    TauCeti.AlgebraicGeometry.SyntomicOfRelativeDimension.locallyOfFinitePresentation 1 f
  refine ⟨(Stack.syntomic_relative_dimension_bridge f 1).mp hsyn, ?_⟩
  rw [Stacks.AlgebraicGeometry.unramified_relativeSingularIdeal_iff_fibres f]
  intro s
  have hfibre := ((TauCeti.AlgebraicGeometry.atWorstNodalOfRelativeDimensionOne_iff_flat_and_fiberToSpecResidueField f).mp h).2.2 s
  exact ((Stack.atWorstNodal_spec_iff _).mp hfibre).2

/-- The ambient curve of a cover is a family of curves with at worst nodal singularities. -/
theorem qrrFlowGRRCover_nodal {F A : SmoothProjectiveComplexVariety} {j : F.over ⟶ A.over} {n : ℕ}
    {β : H₂(F)} {stable : β ≠ 0 ∨ 3 ≤ n + 1} {δ : H₂(A)}
    (c : QrrFlowGRRCover F A j n β stable δ) :
    Stacks.AlgebraicGeometry.IsAtWorstNodalOfRelativeDimensionOne c.ambientProj.left := by
  by_cases hs : δ ≠ 0 ∨ 3 ≤ n + 1
  · have : PrestableFamily c.ambientProj.left := qrrFlowGRRCover_ambientPrestable c hs
    exact isAtWorstNodal_of_tauCeti PrestableFamily.atWorstNodalOfRelativeDimensionOne
  · -- The unstable case: the stable-map stack to `A` is empty, so the ambient base is empty.
    push_neg at hs
    obtain ⟨hδ, hn⟩ := hs
    subst hδ
    by_cases hne : Nonempty ↥c.ambientBase.left
    · exfalso
      obtain ⟨H, hH⟩ := HodgeAtoms.exists_isVeryAmple_smoothProjectiveComplexVariety A
      obtain ⟨N, j, hj, -⟩ :=
        HodgeAtoms.isVeryAmple_exists_closedImmersion_standardProjectiveO1 A H hH
      haveI : AlgebraicGeometry.IsClosedImmersion j.left := hj
      have hempty := (HilbertGraph.homologicalDegreeComponent_emptyCase.{0} A (n + 1) 0
        (HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} A (n + 1) 0)
        (HilbertGraph.homologicalDegreeComponent_isStack.{0} A (n + 1) 0) N j
        (by dsimp only; simp; omega)).1
      have hobj := (c.ambientChart.left.app ⟨op c.ambientBase.left⟩).toFunctor.obj
        ⟨⟨𝟙 c.ambientBase.left⟩⟩
      obtain ⟨⟨U, x⟩, hx⟩ := hobj
      have hx' : U.left = c.ambientBase.left := hx
      exact (hempty U (by rw [hx']; exact hne)).false x
    · haveI : IsEmpty ↥c.ambientBase.left := ⟨fun x => hne ⟨x⟩⟩
      haveI : IsEmpty ↥c.ambientCurve.left := ⟨fun x => hne ⟨c.ambientProj.left x⟩⟩
      apply isAtWorstNodal_of_tauCeti
      rw [TauCeti.AlgebraicGeometry.atWorstNodalOfRelativeDimensionOne_iff_flat_and_fiberToSpecResidueField]
      exact ⟨inferInstance, inferInstance, fun y => (IsEmpty.false y).elim⟩

end HodgeAtoms
