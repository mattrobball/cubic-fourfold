module

public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_inputs
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.degree_zero_unit
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value_smul
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.congr_insertions
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.degree_zero_unit
import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient.psi_zero.api
import HodgeAtoms.Nodes.change.finite_borel_descendant_stage_reindex.psi.api
import HodgeAtoms.Nodes.Concepts.is_geometric_stable_map_borel_stage.class_zero_psi.api

/-!
# Class-zero covectors with a positive cotangent power vanish
-/

public section

open AlgebraicGeometry CategoryTheory HodgeAtoms.Stack
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj

namespace HodgeAtoms

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- On geometric stages of class zero with three markings, every descendant coefficient with a
positive cotangent power is zero. -/
theorem finiteBorelDescendantCoefficient_class_zero_eq_zero
    (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over] [MulAction ℂˣ (ComplexPoint Y.over)]
    [ContinuousSMul ℂˣ (ComplexPoint Y.over)] (s : ℕ)
    (stage : FiniteBorelDescendantStage (representedStableMapNumericalFiber Y 0) 3 s (2 * s)
      (borelApproximation (ComplexPoint Y.over) s) (borelApproximation PUnit s))
    (mark : ∀ c : representedStableMapNumericalFiber Y 0,
      IsGeometricStableMapBorelStage Y 3 c.val.2 s (stage.reindex (fun _ : PUnit.{1} => c)))
    (v : Fin 3 → OrdinaryCohomologyRing (borelApproximation (ComplexPoint Y.over) s) ℂ)
    (a : Fin 3 → ℕ) (i : Fin 3) (ha : 0 < a i) :
    finiteBorelDescendantCoefficient 0 (representedStableMapNumericalFiber Y 0) Prod.fst
        (fun c => c.2 ∈ representedStableMapHomologyClasses Y.over c.1)
        (mem_representedStableMapNumericalFiber Y 0) stage v a = 0 := by
  refine finiteBorelDescendantCoefficient_eq_zero_of_psi 0 _ Prod.fst _ _ stage v a i ha ?_
  intro c t x
  exact stage.psi_eq_zero_of_reindex (fun _ : PUnit.{1} => c) PUnit.unit i
    (fun t x => (mark c).psi_eq_zero
      (congrArg Prod.snd (representedStableMapNumericalFiber_zero Y c)) i t x) t x

/-- A polynomial with the geometric value of three insertions in class zero with a positive
cotangent power is zero. -/
theorem IsGeometricBorelDescendantValue.eq_zero_of_class_zero
    (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over] [MulAction ℂˣ (ComplexPoint Y.over)]
    [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (inj : Function.Injective (Polynomial.aeval (R := ℂ) (borelLambda PUnit ℂ)))
    (v : Fin 3 → BorelCohomologyRing (ComplexPoint Y.over) ℂ) (a : Fin 3 → ℕ) (i : Fin 3)
    (ha : 0 < a i) (p : Polynomial ℂ) (h : IsGeometricBorelDescendantValue Y 3 0 v a p) :
    p = 0 := by
  letI : Module (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint Y.over) ℂ) :=
    Module.compHom _ (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
  have h0 := geometricBorelDescendantValue_smul Y 3 0 v a i 0 p h
  have h1 := h.congr_insertions Y 3 0 _ (Function.update v i ((0 : Polynomial ℂ) • v i)) a p
    fun stages mark s =>
      (finiteBorelDescendantCoefficient_class_zero_eq_zero Y s (stages s) (mark s) _ a i ha).trans
        (finiteBorelDescendantCoefficient_class_zero_eq_zero Y s (stages s) (mark s) _ a i ha).symm
  obtain ⟨⟨s, m, k, hk⟩, -⟩ := h0
  have := inj (hk.trans (h1.2 s m k).symm)
  rw [← this, zero_mul]

/-- In class zero, the last-marking covector of two insertions with a positive power of the
cotangent class vanishes. -/
theorem GeometricBorelFundamentalSolutionInputs.correlator_zero_psi
    (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over] [MulAction ℂˣ (ComplexPoint Y.over)]
    [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (inj : Function.Injective (Polynomial.aeval (R := ℂ) (borelLambda PUnit ℂ))) :
    let H := BorelCohomologyRing (ComplexPoint Y.over) ℂ
    letI : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
      (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
    ∀ (B : H ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) H)
      (c : effectiveNumericalCurveClasses Y.structureMap → ℕ → List H →
        Module.Dual (Polynomial ℂ) H),
      GeometricBorelFundamentalSolutionInputs Y B c → ∀ (k : ℕ) (_ : 0 < k) (w x y : H),
        c 0 k [w, x] y = 0 := by
  intro H
  letI : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
      (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
  intro B c h k hk w x y
  exact IsGeometricBorelDescendantValue.eq_zero_of_class_zero Y inj ([w, x] ++ [y] : List H).get
    (fun i : Fin 3 => if i.val = [w, x].length then k else 0) 2 (by simpa using hk) _ (h.2 0 k [w, x] y)

end HodgeAtoms
