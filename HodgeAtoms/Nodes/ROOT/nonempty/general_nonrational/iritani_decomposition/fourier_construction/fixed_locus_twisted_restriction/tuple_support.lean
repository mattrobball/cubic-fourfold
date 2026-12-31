module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.tuple_degree
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.slice_property
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.rational_stack_chow_empty
import HodgeAtoms.Nodes.def.chow.stack_points_empty_of_no_geometric_point
import HodgeAtoms.Nodes.def.chow.equivariant_chow_homological_restriction.flatness.atlas_lft
import HodgeAtoms.Nodes.def.qrr_flow.grr.boundary_regular_dm
import HodgeAtoms.Nodes.def.stack_layer.stacks_bridge.atlas_point_bridge
import Mathlib.AlgebraicGeometry.AlgClosed.Basic

public section
open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory Opposite HodgeAtoms.Stack
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
/-- A nonzero Chow class on the matching stack forces the tuple degree to be
represented. The projection need only be given on the fibre over the complex point. -/
theorem bigJFixed_tuple_support (F Y : SmoothProjectiveComplexVariety)
    (f : F.over ⟶ Y.over) [IsClosedImmersion f.left] {n : ℕ}
    (e : effectiveNumericalCurveClasses F.structureMap)
    (d : Fin n → effectiveNumericalCurveClasses Y.structureMap)
    (b : ↥(representedStableMapNumericalFiber F e))
    (a : ∀ j, ↥(representedStableMapNumericalFiber Y (d j))) :
    let W : Fin (n+1) → SmoothProjectiveComplexVariety := Fin.cons (α := fun _ : Fin (n+1) => SmoothProjectiveComplexVariety) F (fun _ => Y)
    let inc : ∀ l, (W l).over ⟶ Y.over := Fin.cons (α := fun l => (W l).over ⟶ Y.over)
      f (fun _ => 𝟙 Y.over)
    let δ : ∀ l, IntegralSingularHomology 2 (ComplexPoint (W l).over) :=
      Fin.cons (α := fun l => IntegralSingularHomology 2 (ComplexPoint (W l).over))
        b.val.2 (fun j => (a j).val.2)
    let ds := fun i => IntegralKronecker.integralHomologyMap 2
      (complexAnalytification.map (inc i)) (δ i)
    let point := Over.mk (𝟙 (Spec (.of ℂ)))
    ∀ (m : ℕ) (Q : StackOver (Spec (.of ℂ))) (_ : IsSeparatedDMFiniteType Q)
      (_ : (Q.sliceProperty.prop ⟨op point⟩).FullSubcategory →
        ((degreeStableMapProperty Y m (∑ i, ds i)).prop ⟨op point⟩).FullSubcategory)
      (k : ℤ) (z : rationalChowGroup Q.X k), z ≠ 0 →
      (∑ i, ds i) ∈ representedStableMapHomologyClasses Y.over
        (numericalInclusionPushforward f.left (Over.w f) e + ∑ j, d j) := by
  intro W inc δ ds point m G hG proj k z hz
  have hg : Nonempty (GeometricPoint G.X) := by
    by_contra h
    have := stackPoints_isEmpty_of_not_nonempty_geometricPoint G.X h
    exact hz ((rationalChowGroup_subsingleton_of_isEmpty G.X k).elim _ _)
  obtain ⟨g⟩ := hg
  let S := Spec (CommRingCat.of ℂ)
  obtain ⟨A⟩ := hG.1.isAlgebraicStack.nonempty_smoothAtlas
  have hft : LocallyOfFiniteType (G.atlasStr A) :=
    atlasStr_locallyOfFiniteType_of_isFiniteTypeStack hG.2.2 A
  have : Nonempty A.U := nonempty_of_surjective_atlas A.map A.isSurjective g.point
  have : JacobsonSpace A.U := LocallyOfFiniteType.jacobsonSpace (G.atlasStr A)
  obtain ⟨x, -, hx⟩ := nonempty_inter_closedPoints (X := A.U) (Z := Set.univ)
    Set.univ_nonempty isOpen_univ.isLocallyClosed
  let v := (A.map.app ⟨op S⟩).toFunctor.obj
    (show ULift.{1} (Discrete (S ⟶ A.U)) from ⟨⟨pointOfClosedPoint (G.atlasStr A) x hx⟩⟩)
  apply bigJFixed_tuple_degree F Y f e d b a m
  apply proj
  refine ⟨v, (G.sliceProperty_iff point v).mpr ?_⟩
  apply ULift.ext
  apply Discrete.ext
  exact (Stack.StacksBridge.str_atlasMap G A S
    (pointOfClosedPoint (G.atlasStr A) x hx)).trans
    (pointOfClosedPoint_comp (G.atlasStr A) x hx)

end HodgeAtoms
