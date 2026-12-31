module

public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.borel_stage_restriction
import HodgeAtoms.Nodes.change.geometric_borel_descendant_integral.slot_add
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.lambda_power
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_inputs
import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.discrete_fourier_support.finite_actual_chamber_support.correlator_slot

public section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory
open HodgeAtoms.Stack HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj

namespace HodgeAtoms

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- To detect a linear relation it suffices to test the integrals with one
extra equivariant parameter in the last insertion. This avoids stages zero and
one, and does not require a simultaneous choice of compatible presentations. -/
theorem geometricBorelDescendant_sum_zero_of_positive_stages
    (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over]
    [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (n : ℕ) (d : effectiveNumericalCurveClasses Y.structureMap)
    {Idx : Type*} (J : Finset Idx) (p : Idx → Polynomial ℂ)
    (ins : Idx → Fin n → BorelCohomologyRing (ComplexPoint Y.over) ℂ) (a : Idx → Fin n → ℕ)
    (hp : ∀ j, IsGeometricBorelDescendantValue Y n d (ins j) (a j) (Polynomial.X * p j))
    (h : ∀ (s : ℕ), 2 ≤ s →
      ∀ stage : Idx → FiniteBorelDescendantStage (representedStableMapNumericalFiber Y d)
        n s (2 * s) (borelApproximation (ComplexPoint Y.over) s) (borelApproximation PUnit s),
      (∀ j (c : representedStableMapNumericalFiber Y d),
        IsGeometricStableMapBorelStage Y n c.val.2 s ((stage j).reindex (fun _ : PUnit.{1} => c))) →
      ∑ j ∈ J, finiteBorelDescendantCoefficient d (representedStableMapNumericalFiber Y d) Prod.fst
        (fun c => c.2 ∈ representedStableMapHomologyClasses Y.over c.1)
        (mem_representedStableMapNumericalFiber Y d) (stage j)
        (fun i => borelStageRestriction (ComplexPoint Y.over) s (ins j i)) (a j) = 0) :
    ∑ j ∈ J, p j = 0 := by
  ext r
  rw [Polynomial.coeff_zero]
  by_contra hn
  have hn' : (Polynomial.X * ∑ j ∈ J, p j).coeff (r + 1) ≠ 0 := by
    rw [Polynomial.coeff_X_mul]
    exact hn
  apply aeval_borelLambda_punit_component_ne_zero _ _ hn'
  let s := 2 * (r + 1)
  let ev := Polynomial.aeval (R := ℂ) (borelLambda PUnit.{1} ℂ)
  let proj := DirectSum.component ℂ ℕ
    (fun j => ↥(borelCohomology (ModuleCat.of ℂ ℂ) PUnit.{1} j)) s
  let cmp := (HomologicalComplex.homologyMap
    ((betti_hc_cochain_comparison ℂ).choose (borelApproximation PUnit s)).inv s).hom
  let Stage := FiniteBorelDescendantStage (representedStableMapNumericalFiber Y d)
    n s (2 * s) (borelApproximation (ComplexPoint Y.over) s) (borelApproximation PUnit s)
  let val := fun (j : Idx) (t : Stage) =>
    (finiteBorelDescendantCoefficient d (representedStableMapNumericalFiber Y d) Prod.fst
      (fun c => c.2 ∈ representedStableMapHomologyClasses Y.over c.1)
      (mem_representedStableMapNumericalFiber Y d) t
      (fun i => borelStageRestriction (ComplexPoint Y.over) s (ins j i)) (a j)) s
  have aux (j : Idx) : ∃ t : Stage,
      (∀ c : representedStableMapNumericalFiber Y d,
        IsGeometricStableMapBorelStage Y n c.val.2 s (t.reindex (fun _ : PUnit.{1} => c))) ∧
      proj (ev (Polynomial.X * p j)) = cmp (val j t) := by
    obtain ⟨stages, mark, compat, he⟩ := (hp j).1
    refine ⟨stages s, mark s, ?_⟩
    exact (congrArg proj he).trans
      (geometricBorelDescendantIntegral_component Y n d (ins j) (a j) stages mark compat s)
  choose t ht he using aux
  change proj (ev (Polynomial.X * ∑ j ∈ J, p j)) = 0
  rw [Finset.mul_sum, map_sum, map_sum, Finset.sum_congr rfl (fun j _ => he j)]
  let pr := DirectSum.component ℂ ℕ (fun j =>
    ↥(Cohomology ℂ (borelApproximation PUnit s) j)) s
  have hz := congrArg pr (h s (by dsimp [s]; omega) t ht)
  rw [map_sum, map_zero] at hz
  exact (map_sum cmp (fun j => val j (t j)) J).symm.trans
    ((congrArg cmp hz).trans (map_zero cmp))

/-- Reduce a polynomial relation on the correlators to finite-stage identities,
separately for each represented homology class. The extra factor X makes the
test start at stage two, even for the constant term of the relation. -/
theorem correlator_relation_of_marked_stages
    (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over]
    [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (d : effectiveNumericalCurveClasses Y.structureMap)
    {Idx : Type*} (J : Finset Idx) (k : Idx → ℕ) (c : Idx → Polynomial ℂ) :
    let H := BorelCohomologyRing (ComplexPoint Y.over) ℂ
    letI : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
      (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
    ∀ (B : H ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) H)
      (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ → List H → Module.Dual (Polynomial ℂ) H),
      GeometricBorelFundamentalSolutionInputs Y B cor →
      ∀ (xs : List H) (b : Idx → H),
      let ins := fun (j : Idx) (i : Fin (xs.length + 1)) =>
        (xs ++ [(Polynomial.X * c j) • b j]).get (Fin.cast (by simp) i)
      (∀ (s : ℕ), 2 ≤ s →
        ∀ stage : Idx → FiniteBorelDescendantStage (representedStableMapNumericalFiber Y d)
          (xs.length + 1) s (2 * s) (borelApproximation (ComplexPoint Y.over) s)
          (borelApproximation PUnit s),
        ∀ β : representedStableMapNumericalFiber Y d,
        (∀ j, IsGeometricStableMapBorelStage Y (xs.length + 1) β.val.2 s
          ((stage j).reindex (fun _ : PUnit.{1} => β))) →
        ∑ j ∈ J, finiteBorelDescendantCoefficient d (Finset.univ : Finset PUnit.{1})
          (fun _ => d) (fun _ => True) (by intro z; simp)
          ((stage j).reindex (fun _ : ↥(Finset.univ : Finset PUnit.{1}) => β))
          (fun i => borelStageRestriction (ComplexPoint Y.over) s (ins j i))
          (fun i => if i.val = xs.length then k j else 0) = 0) →
      ∑ j ∈ J, c j * cor d (k j) xs (b j) = 0 := by
  intro H
  let _ : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
    (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
  intro B cor hcor xs b ins h
  refine geometricBorelDescendant_sum_zero_of_positive_stages Y (xs.length + 1) d J
    (fun j => c j * cor d (k j) xs (b j)) ins
    (fun j i => if i.val = xs.length then k j else 0) ?_ ?_
  · intro j
    let y := (Polynomial.X * c j) • b j
    have hv := hcor.2 d (k j) xs y
    have he : cor d (k j) xs y = Polynomial.X * (c j * cor d (k j) xs (b j)) := by
      dsimp only [y]
      rw [map_smul, smul_eq_mul, mul_assoc]
    rw [← he]
    exact IsGeometricBorelDescendantValue.cast_fin Y
      (show (xs ++ [y]).length = xs.length + 1 by simp) d (xs ++ [y]).get
      (fun i => if i.val = xs.length then k j else 0) _ hv
  · intro s hs stage mark
    simp only [finiteBorelDescendantCoefficient_eq_sum_singleton_reindex d
      (representedStableMapNumericalFiber Y d)]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun β _ => h s hs stage β (fun j => mark j β)

end HodgeAtoms
