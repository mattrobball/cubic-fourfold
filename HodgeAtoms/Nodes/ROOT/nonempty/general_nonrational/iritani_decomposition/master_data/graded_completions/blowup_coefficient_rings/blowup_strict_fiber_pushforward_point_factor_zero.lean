module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.IdealSheaf.Order.Constructible
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_curve_classes
import HodgeAtoms.Nodes.def.proper_numerical_curve_pushforward.api.properNumericalCurvePushforward_numericalCurveClassOfMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle.api.imageCycle_pushforward_zero_of_pointFactor
public import HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward_public.properNumericalCurvePushforward
public import Mathlib.CategoryTheory.Groupoid.Discrete
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.Sections
public import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory
public import TauCeti.GroupTheory.Finiteness

public section

open AlgebraicGeometry CategoryTheory
open TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward (properNumericalCurvePushforward)

namespace HodgeAtoms.BlowupCoefficientRings

local notation "S[" K "]" => Spec (CommRingCat.of K)
local notation "Pline[" S "]" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)

@[blueprint "blowup_strict_fiber_pushforward_point_factor_zero"]
theorem properNumericalCurvePushforward_pointFactorZero
    {K : Type*} [Field K] {V W : Scheme}
    {v : V ⟶ S[K]} {w : W ⟶ S[K]}
    [IsProper v] [IsProper w]
    (g : V ⟶ W) [IsProper g] (hbase : g ≫ w = v)
    [IsNoetherian (Pline[S[K]]).left]
    (f : (Pline[S[K]]).left ⟶ V)
    (z : S[K] ⟶ W)
    (hconst : f ≫ g = ProjectiveSpace.toBase (Fin 2) S[K] ≫ z) :
    properNumericalCurvePushforward g hbase
      (numericalCurveClassOfMap (C := (Pline[S[K]]).left) v f) = 0 := by
  rw [HodgeAtoms.Nodes.def.proper_numerical_curve_pushforward.properNumericalCurvePushforward_numericalCurveClassOfMap]
  have hcycle :=
    HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle.imageCycle_pushforward_zero_of_pointFactor
      g f z hconst
  rw [hcycle]
  simp

end HodgeAtoms.BlowupCoefficientRings
