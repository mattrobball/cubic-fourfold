module

public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_inputs
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value
public import HodgeAtoms.Nodes.def.iritani.borel_trivial_action_localized_equiv
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.external_cup_product
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.congr_insertions
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.contracted_stage_algebra
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.degree_zero_unit
import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient.self_map.api
import HodgeAtoms.Nodes.change.geometricBorelDescendantCorrelator
import HodgeAtoms.Nodes.def.iritani.equivariant_fundamental_solution_coefficient.lambda_power
import HodgeAtoms.Nodes.def.iritani.borel_cohomology_ring_carriers.stage_unit
import HodgeAtoms.Nodes.change.finite_borel_descendant_stage_reindex.api
import HodgeAtoms.Nodes.Concepts.is_geometric_stable_map_borel_stage.self_map.api

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory
open HodgeAtoms.Stack HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj

namespace HodgeAtoms

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- Evaluation at the weight-one Borel class of a point is injective. -/
theorem borelLambda_aeval_punit_injective :
    Function.Injective (Polynomial.aeval (R := ℂ) (borelLambda PUnit.{1} ℂ)) := by
  intro p q hpq
  by_contra hne
  have hsub : p - q ≠ 0 := sub_ne_zero.mpr hne
  obtain ⟨r, hr⟩ : ∃ r, (p - q).coeff r ≠ 0 := by
    by_contra h
    apply hsub
    ext n
    exact not_not.mp fun hn => h ⟨n, hn⟩
  have hzero : (Polynomial.aeval (R := ℂ) (borelLambda PUnit.{1} ℂ)) (p - q) = 0 := by
    rw [map_sub, hpq, sub_self]
  have hcomp := aeval_borelLambda_punit_component_ne_zero (p - q) r hr
  rw [hzero] at hcomp
  exact hcomp (by simp)

/-- A finite-stage descendant coefficient depends only on the external cup product of its
insertions. -/
theorem finiteBorelDescendantCoefficient_of_externalCupProduct_eq
    {D β : Type*} [Zero D] {n : ℕ} (d : D) (classes : Finset β) (numerical : β → D)
    (represented : β → Prop) (support : ∀ c, c ∈ classes ↔ represented c ∧ numerical c = d)
    {Y B : TopCat.{0}} {a b : ℕ} (stage : FiniteBorelDescendantStage classes n a b Y B)
    (gamma gamma' : Fin n → OrdinaryCohomologyRing Y ℂ) (k : Fin n → ℕ)
    (hprod : externalCupProduct ℂ n stage.pr gamma =
      externalCupProduct ℂ n stage.pr gamma') :
    finiteBorelDescendantCoefficient d classes numerical represented support stage gamma k =
      finiteBorelDescendantCoefficient d classes numerical represented support stage gamma' k := by
  refine finiteBorelDescendantCoefficient_congr d classes numerical represented support stage
    gamma gamma' k ?_
  intro i t x e z
  rw [hprod]

/-- A finite-stage class-zero three-point descendant coefficient is unchanged when a factor is
moved from the first insertion to the second. -/
theorem finiteBorelDescendantCoefficient_mul_rotate
    (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over]
    [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (s : ℕ)
    (stage : FiniteBorelDescendantStage (representedStableMapNumericalFiber Y 0) 3 s (2 * s)
      (borelApproximation (ComplexPoint Y.over) s) (borelApproximation PUnit.{1} s))
    (mark : ∀ c : representedStableMapNumericalFiber Y 0,
      IsGeometricStableMapBorelStage Y 3 c.val.2 s
        (stage.reindex (fun _ : PUnit.{1} => c)))
    (x u y : OrdinaryCohomologyRing (borelApproximation (ComplexPoint Y.over) s) ℂ)
    (v v' : Fin 3 → OrdinaryCohomologyRing (borelApproximation (ComplexPoint Y.over) s) ℂ)
    (h0 : v 0 = x * u) (h1 : v 1 = y) (h2 : v 2 = 1)
    (h0' : v' 0 = x) (h1' : v' 1 = u * y) (h2' : v' 2 = 1)
    (a : Fin 3 → ℕ) :
    finiteBorelDescendantCoefficient 0 (representedStableMapNumericalFiber Y 0) Prod.fst
        (fun c => c.2 ∈ representedStableMapHomologyClasses Y.over c.1)
        (mem_representedStableMapNumericalFiber Y 0) stage v a =
      finiteBorelDescendantCoefficient 0 (representedStableMapNumericalFiber Y 0) Prod.fst
        (fun c => c.2 ∈ representedStableMapHomologyClasses Y.over c.1)
        (mem_representedStableMapNumericalFiber Y 0) stage v' a := by
  have hcup_mul : ∀ {X Z : TopCat.{0}} (g : Z ⟶ X)
      (x u y : OrdinaryCohomologyRing X ℂ)
      (v v' : Fin 3 → OrdinaryCohomologyRing X ℂ)
      (h0 : v 0 = x * u) (h1 : v 1 = y) (h2 : v 2 = 1)
      (h0' : v' 0 = x) (h1' : v' 1 = u * y) (h2' : v' 2 = 1),
      externalCupProduct ℂ 3 (fun _ => g) v =
        externalCupProduct ℂ 3 (fun _ => g) v' := by
    intro X Z g x u y v v' h0 h1 h2 h0' h1' h2'
    rw [externalCupProduct_three_const (g := g) (v := v),
      externalCupProduct_three_const (g := g) (v := v')]
    rw [h0, h1, h2, h0', h1', h2']
    simp only [map_mul, map_one, mul_one, mul_assoc]
  by_cases hne : Nonempty (representedStableMapNumericalFiber Y 0)
  · obtain ⟨c0⟩ := hne
    have hall (c : representedStableMapNumericalFiber Y 0) : c = c0 :=
      Subtype.ext ((representedStableMapNumericalFiber_zero Y c).trans
        (representedStableMapNumericalFiber_zero Y c0).symm)
    obtain ⟨c, hp, hpr, hev⟩ := stage.exists_self_map_of_reindex (fun _ : PUnit.{1} => c0)
      PUnit.unit 0 ((mark c0).exists_self_map
        (congrArg Prod.snd (representedStableMapNumericalFiber_zero Y c0)) 0)
    refine finiteBorelDescendantCoefficient_eq_of_self_map 0 _ Prod.fst _ _ stage v v' a c hp
      (fun i => ?_) ?_
    · obtain rfl := hall i
      exact hev
    · rw [funext hpr]
      exact hcup_mul (stage.pr 0) x u y v v' h0 h1 h2 h0' h1' h2'
  · exact finiteBorelDescendantCoefficient_congr 0 _ Prod.fst _ _ stage v v' a
      fun i => (hne ⟨i⟩).elim

/-- The class-zero three-point geometric value is unchanged when a factor is moved from the
first insertion to the second. -/
theorem IsGeometricBorelDescendantValue.mul_assoc_rotate
    (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over]
    [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (x u y : BorelCohomologyRing (ComplexPoint Y.over) ℂ) (a : Fin 3 → ℕ) (p : Polynomial ℂ)
    (h : IsGeometricBorelDescendantValue Y 3 0 ![x * u, y, 1] a p) :
    IsGeometricBorelDescendantValue Y 3 0 ![x, u * y, 1] a p := by
  classical
  refine h.congr_insertions Y 3 0 _ _ a p fun stages mark s => ?_
  rw [atStage_eq_atStageMap (ComplexPoint Y.over) s]
  have hstage_mul (z w : BorelCohomologyRing (ComplexPoint Y.over) ℂ) :
      atStageMap (ComplexPoint Y.over) s (z * w) =
        atStageMap (ComplexPoint Y.over) s z * atStageMap (ComplexPoint Y.over) s w := by
    rw [atStageMap_eq_borelStageRestriction]
    exact borelStageRestriction_mul (ComplexPoint Y.over) s z w
  have hstage_one : atStageMap (ComplexPoint Y.over) s
      (1 : BorelCohomologyRing (ComplexPoint Y.over) ℂ) = 1 := by
    rw [← atStage_eq_atStageMap (ComplexPoint Y.over) s]
    exact borelStageRestriction_one (ComplexPoint Y.over) s
  refine finiteBorelDescendantCoefficient_mul_rotate Y s (stages s) (mark s)
    (atStageMap (ComplexPoint Y.over) s x)
    (atStageMap (ComplexPoint Y.over) s u)
    (atStageMap (ComplexPoint Y.over) s y)
    _ _ ?_ ?_ ?_ ?_ ?_ ?_ a
  · exact hstage_mul x u
  · rfl
  · exact hstage_one
  · rfl
  · exact hstage_mul u y
  · exact hstage_one

/-- Under the Borel fundamental-solution inputs, the Poincaré pairing satisfies
`B (x * u) y = B x (u * y)`. -/
theorem pairing_frobenius
    (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over]
    [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)] :
    let H := BorelCohomologyRing (ComplexPoint Y.over) ℂ
    letI : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
      (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
    ∀ (B : H ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) H)
      (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ → List H →
        Module.Dual (Polynomial ℂ) H),
      GeometricBorelFundamentalSolutionInputs Y B cor →
      ∀ x u y : H, B (x * u) y = B x (u * y) := by
  intro H
  letI : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
    (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
  intro B cor hB x u y
  have hinj : Function.Injective (Polynomial.aeval (R := ℂ) (borelLambda PUnit.{1} ℂ)) :=
    borelLambda_aeval_punit_injective
  have h1 : IsGeometricBorelDescendantValue Y 3 0 ![x * u, y, 1] (fun _ : Fin 3 => (0 : ℕ))
      (B (x * u) y) := hB.1 (x * u) y
  have h2 : IsGeometricBorelDescendantValue Y 3 0 ![x, u * y, 1] (fun _ : Fin 3 => (0 : ℕ))
      (B x (u * y)) := hB.1 x (u * y)
  have h1' : IsGeometricBorelDescendantValue Y 3 0 ![x, u * y, 1] (fun _ : Fin 3 => (0 : ℕ))
      (B (x * u) y) :=
    h1.mul_assoc_rotate Y x u y (fun _ : Fin 3 => (0 : ℕ)) (B (x * u) y)
  exact geometricBorelDescendantValue_unique Y hinj 3 0 ![x, u * y, 1]
    (fun _ : Fin 3 => (0 : ℕ)) (B (x * u) y) (B x (u * y)) h1' h2

end HodgeAtoms
