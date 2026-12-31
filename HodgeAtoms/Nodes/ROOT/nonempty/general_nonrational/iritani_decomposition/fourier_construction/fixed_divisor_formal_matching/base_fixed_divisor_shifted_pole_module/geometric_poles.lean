module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_tangent_coefficient
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTargetModObj
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTarget_continuousSMul
public import HodgeAtoms.Nodes.«def».iritani.master_borel_localization_bijective
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.masterNormalFactorX
public import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_borel_partial_fractions
import HodgeAtoms.Nodes.change.geometric_borel_tangent_coefficient.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.base_fixed_divisor_shifted_pole_module.master_tangent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.base_fixed_divisor_shifted_pole_module.pole_restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.base_fixed_divisor_shifted_pole_module.pole_finite_support

public section

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open scoped Classical
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MonObj
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)

/-- A geometric tangent loop of the master target has only the positive
simple base poles after localized restriction to infinity. -/
theorem base_poles_of_geometric_tangent
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    let W := masterEquivariantTarget X I
    letI := masterTargetModObj g
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    letI : MulAction ℂˣ (ComplexPoint X.over) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
    letI := trivialTorusAction_continuousSMul (ComplexPoint X.over)
    ∀ (d : effectiveNumericalCurveClasses W.structureMap)
      (f : LocalizedBorelLoopCohomology (ComplexPoint W.over) ℂ),
      GeometricBorelTangentCoefficient W d f →
      FixedDivisorBorelPartialFractions (ComplexPoint X.over)
        (fun k => -masterNormalFactorX X.over (k.val : ℤ))
          (masterBorelRestrictionHom X.over I g f).1 := by
  intro W
  let := masterTargetModObj g
  let := masterTargetMulAction g
  let := masterTarget_continuousSMul g
  let : MulAction ℂˣ (ComplexPoint X.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
  let := trivialTorusAction_continuousSMul (ComplexPoint X.over)
  intro d f hf
  obtain ⟨ω, N, b, k, pairing, cor, hu, hh, hin, p, m, he⟩ :=
    (geometricBorelTangentCoefficient_iff W d f).mp hf
  exact base_pole_restriction_of_expansion X.over I g f _ he
    (master_tangent_sequence_poles X I r hr hcodim g (base_pole_finite_support (ComplexPoint X.over))
      ω pairing cor hin N b k hu hh p d m)

end HodgeAtoms
