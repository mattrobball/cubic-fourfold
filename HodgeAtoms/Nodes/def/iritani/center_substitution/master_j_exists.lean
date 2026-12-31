module

public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_j_function
import HodgeAtoms.Nodes.«def».iritani.master_equivariant_j_function.api
import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTarget_action_coordinates
import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTarget_continuousSMul
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization
import HodgeAtoms.Nodes.change.fundamental_solution_unit_eq_j
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support

public section

open AlgebraicGeometry CategoryTheory
open scoped MonObj
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

/-- Choose rational lifts of the unit column of the geometric solution on the
master space, coefficient by coefficient in the given frame. -/
theorem masterEquivariantJFunction_exists
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hc : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    {N : ℕ} (frame : MasterEquivariantFrame X I g N) :
    ∃ f, MasterEquivariantJFunction X I g frame f := by
  classical
  let W := masterEquivariantTarget X I
  let : ModObj (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))).X W.over :=
    masterTargetModObj g
  let : MulAction ℂˣ (ComplexPoint W.over) := masterTargetMulAction g
  let : ContinuousSMul ℂˣ (ComplexPoint W.over) := masterTarget_continuousSMul g
  let H := BorelCohomologyRing (ComplexPoint W.over) ℂ
  let : Module (Polynomial ℂ) H :=
    Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint W.over) ℂ)).toRingHom
  obtain ⟨B, cor, hIn⟩ := (geometricBorelFundamentalSolutionRealization W
    (masterTarget_action_coordinates g)).2
  let odd (a : Fin N ×ₗ ℕ) := decide (frame.degree (ofLex a).1 % 2 = 1)
  let bulk (a : Fin N ×ₗ ℕ) : H :=
    ((Polynomial.X : Polynomial ℂ) ^ (ofLex a).2) • (show H from frame.basis (ofLex a).1)
  have hlift (d : effectiveNumericalCurveClasses W.structureMap) (m : (Fin N ×ₗ ℕ) →₀ ℕ) :
      ∃ w : LocalizedBorelLoopCohomology (ComplexPoint W.over) ℂ,
        BorelLoopExpansionAtInfinity (ComplexPoint W.over) ℂ w (fun i : ℤ =>
          if i ≤ 0 then equivariantGenusZeroJFunction B 1 bulk odd cor d m (-i).toNat else 0) := by
    obtain ⟨w, hw, -⟩ := masterRationalityPoleSupport X I r hr hc g B cor hIn bulk odd 1 false d m
    refine ⟨w, ?_⟩
    have he : (fun i : ℤ => if i = 0 then genusZeroFundamentalSolution B bulk odd cor 1 false d m 0
        else if i < 0 then genusZeroFundamentalSolution B bulk odd cor 1 false d m (-i).toNat
        else 0) = (fun i : ℤ =>
          if i ≤ 0 then equivariantGenusZeroJFunction B 1 bulk odd cor d m (-i).toNat else 0) := by
      funext i
      simp only [fundamentalSolutionUnitEqJ]
      rcases lt_trichotomy i 0 with h | h | h
      · rw [ite_eq_right h.ne, ite_eq_left h, ite_eq_left h.le]
      · subst i
        simp
      · rw [ite_eq_right h.ne', ite_eq_right (not_lt.mpr h.le), ite_eq_right (not_le.mpr h)]
    rw [← he]
    exact hw
  choose f hf using hlift
  refine ⟨f, ?_⟩
  rw [masterEquivariantJFunction_def]
  exact ⟨B, cor, hIn, hf⟩

end HodgeAtoms
