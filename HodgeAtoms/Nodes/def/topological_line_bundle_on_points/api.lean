module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».topological_line_bundle_on_points
import all HodgeAtoms.Nodes.«def».topological_line_bundle_on_points

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open TopologicalSpace.Opens

namespace HodgeAtoms

/-- The change of frame as a unit, obtained from its canonical coordinate. -/
noncomputable def topologicalLineBundleOnPointsTransitionUnit
    {K : Type} [NontriviallyNormedField K] (Y : Over (Spec ↧K)) (M : Y.left.Modules)
    (t : TauCeti.SheafOfModules.LocalTrivializations M) (i j : t.I) :
    Γ(Y.left, t.X i ⊓ t.X j)ˣ :=
  (show IsUnit (Scheme.Modules.trivializationCoordinate M (t.iso j)
      (infLERight (t.X i) (t.X j))
      (M.presheaf.map (infLELeft (t.X i) (t.X j)).op
        (Scheme.Modules.trivializationGenerator M (t.iso i)))) from by
    obtain ⟨u, hu⟩ := (Scheme.Modules.existsUnique_map_trivializationGenerator_eq_smul M
      (t.iso i) (t.iso j) (infLELeft (t.X i) (t.X j))
      (infLERight (t.X i) (t.X j))).exists
    refine ⟨u, ?_⟩
    have h := congrArg (Scheme.Modules.trivializationCoordinate M (t.iso j)
      (infLERight (t.X i) (t.X j))) hu
    rw [LinearEquiv.map_smul, Scheme.Modules.trivializationCoordinate_map_trivializationGenerator,
      smul_eq_mul, mul_one] at h
    exact h.symm).unit

/-- The `i`-th frame generator restricts to the transition unit times the
`j`-th frame generator on the overlap. -/
theorem topologicalLineBundleOnPointsTransitionUnit_spec
    {K : Type} [NontriviallyNormedField K] (Y : Over (Spec ↧K)) (M : Y.left.Modules)
    (t : TauCeti.SheafOfModules.LocalTrivializations M) (i j : t.I) :
    M.presheaf.map (infLELeft (t.X i) (t.X j)).op
        (Scheme.Modules.trivializationGenerator M (t.iso i)) =
      (topologicalLineBundleOnPointsTransitionUnit Y M t i j :
        Γ(Y.left, t.X i ⊓ t.X j)) •
        M.presheaf.map (infLERight (t.X i) (t.X j)).op
          (Scheme.Modules.trivializationGenerator M (t.iso j)) := by
  unfold topologicalLineBundleOnPointsTransitionUnit
  rw [IsUnit.unit_spec]
  exact Scheme.Modules.eq_trivializationCoordinate_smul_map_trivializationGenerator M
    (t.iso j) (infLERight (t.X i) (t.X j)) _

/-- The coordinate change of `topologicalLineBundleOnPoints` between charts `i`
and `j` at a point is scalar multiplication by the evaluated transition unit. -/
theorem topologicalLineBundleOnPoints_coordChange_apply
    {K : Type} [NontriviallyNormedField K] (Y : Over (Spec ↧K)) (M : Y.left.Modules)
    (t : TauCeti.SheafOfModules.LocalTrivializations M) (i j : t.I)
    (z : Point K Y) (v : K) :
    (topologicalLineBundleOnPoints Y M t).coordChange i j z v =
      Point.evaluate (t.X i ⊓ t.X j)
        (topologicalLineBundleOnPointsTransitionUnit Y M t i j) z • v := by
  have hold := (Scheme.Modules.existsUnique_map_trivializationGenerator_eq_smul M
    (t.iso i) (t.iso j) (infLELeft (t.X i) (t.X j))
    (infLERight (t.X i) (t.X j))).exists.choose_spec
  have hc := congrArg (Scheme.Modules.trivializationCoordinate M (t.iso j)
    (infLERight (t.X i) (t.X j))) hold
  rw [LinearEquiv.map_smul, Scheme.Modules.trivializationCoordinate_map_trivializationGenerator,
    smul_eq_mul, mul_one] at hc
  dsimp only [topologicalLineBundleOnPoints]
  erw [← hc]
  unfold topologicalLineBundleOnPointsTransitionUnit
  rw [IsUnit.unit_spec]
  simp only [smul_apply, ContinuousLinearMap.id_apply]

/-- The `i`-th base set of `topologicalLineBundleOnPoints` is the set of points
whose underlying point lies in the `i`-th frame open. -/
theorem topologicalLineBundleOnPoints_baseSet
    {K : Type} [NontriviallyNormedField K] (Y : Over (Spec ↧K)) (M : Y.left.Modules)
    (t : TauCeti.SheafOfModules.LocalTrivializations M) (i : t.I) :
    (topologicalLineBundleOnPoints Y M t).baseSet i = Point.overOpen (t.X i) :=
  rfl

end HodgeAtoms
