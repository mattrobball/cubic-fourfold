module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_dm_separated_finite_type
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_postcomp
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.marked_chart
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_regular_dm
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.projective_ambient_smooth
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation_public.gwVirtualDimension
import HodgeAtoms.Nodes.«def».qrr_flow.grr.marked_next
import HodgeAtoms.Nodes.«def».chow.stack_point_of_object
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.smooth_over_fiberwise_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.degree_zero_unstable_no_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.no_points_of_no_complex_family
public noncomputable section
open TauCeti.AlgebraicGeometry.Spaces

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans Classical

namespace HodgeAtoms

open Stack

set_option backward.isDefEq.respectTransparency false

local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))


local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "B₀" => Spec (CommRingCat.of ℂ)
set_option quotPrecheck false in
local notation "U(" V "," X ")" => (⟨StableMapMarkedCotangentPresentation.U V,
  (StableMapMarkedCotangentPresentation.π V).vcomp (StackOver.toBase X)⟩ : StackOver B₀)

theorem qrrMarkedSmooth (A : SmoothProjectiveComplexVariety) (m : ℕ)
    (hA : Nonempty (A.over ≅ Over.mk (ProjectiveSpace.toBase (Fin (m+1)) B₀)))
    (k : ℕ) (d : H₂(A)) (W : StableMapMarkedCotangentPresentation A k d (stableMapDMRealization_dm A k d).1) :
    IsSmoothOver U(W,M(A,k,d)) := by
  by_cases h : d ≠ 0 ∨ 3 ≤ k
  · obtain ⟨e, he, -⟩ := exists_equiv_markedCurve A k d h W
    exact IsSmoothOver.ofFiberwiseEquiv e he (qrrFlowGRRProjectiveAmbient_smooth A m hA (k + 1) d)
  · push Not at h
    obtain ⟨rfl, hk⟩ := h
    -- without enough marks there is no constant stable map, so every atlas of the curve is empty
    have := stableMap_points_empty_of_no_complex_family A k 0 (degreeZero_unstable_no_complex_family A k hk)
    obtain ⟨a⟩ := W.hU.isAlgebraicStack.nonempty_smoothAtlas
    refine ⟨a, ?_⟩
    have : IsEmpty a.U := ⟨fun x => IsEmpty.false (StackPoints.ofObj (X := M(A,k,0).X) (T := a.U)
      ((W.π.app ⟨Opposite.op a.U⟩).toFunctor.obj
        ((a.map.app ⟨Opposite.op a.U⟩).toFunctor.obj ⟨⟨𝟙 a.U⟩⟩)) x)⟩
    infer_instance

end HodgeAtoms
