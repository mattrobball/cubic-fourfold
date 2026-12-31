module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_series_finiteness.equivariant_genus_zero_j_function
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_inputs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.ordinary_fs_inputs_exist
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.geometric_borel_fs_inputs_exist
import HodgeAtoms.Nodes.change.fundamental_solution_unit_eq_j
import HodgeAtoms.Nodes.change.finite_borel_descendant_sum_over_classes
public import Mathlib.AlgebraicTopology.SimplicialSet.HoFunctorMonoidal
public import Mathlib.CategoryTheory.MarkovCategory.Basic
public import Mathlib.Data.Multiset.Interval

@[expose] public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Stack HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped BigOperators MonObj

namespace HodgeAtoms

set_option cleanup.letToHave false

attribute [local instance] Classical.propDecidable
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- The ordinary and rank-one equivariant fundamental solutions and their unit columns
come from the actual geometric numerical descendants. Each fixed coefficient pairs with
the last-mark covector and each numerical integration is a finite class sum. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_series_finiteness.actual_equivariant_descendant_coefficients"]
theorem actualGeometricDescendantFundamentalCoefficients (Y : SmoothProjectiveComplexVariety)
    [ModObj (T).X Y.over] [MulAction ℂˣ (ComplexPoint Y.over)]
    [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (_coordinates : letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint Y.over) :=
        CategoryTheory.Hom.mulAction (𝟙_ (Over S))
      ∀ (g : 𝟙_ (Over S) ⟶ (T).X) (x : ComplexPoint Y.over),
        (TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ) (sigma := ULift (Fin 1))
          (ClosedPointAction.baseIso.hom ≫ g) ⟨0⟩) • x = g • x) :
    let D := effectiveNumericalCurveClasses Y.structureMap
    let equations {A H : Type} [CommRing A] [Algebra ℚ A] [AddCommGroup H] [Module A H]
        (B : H ≃ₗ[A] Module.Dual A H) (cor : D → ℕ → List H → Module.Dual A H) (unit : H) :=
      ∀ {J : Type} [LinearOrder J] (bulk : J → H) (odd : J → Bool) (d : D) (m : J →₀ ℕ)
        (x : H) (xOdd : Bool) (k : ℕ),
        B (genusZeroFundamentalSolution B bulk odd cor x xOdd d m (k+1)) =
          (if d = 0 ∧ m = 0 then 0 else
            ((-1 : A) ^ (if xOdd then m.toMultiset.toList.countP odd else 0)) •
              descendantBulkCoefficient odd m (fun word => cor d k (x :: word.map bulk))) ∧
        ∀ j, genusZeroFundamentalSolution B bulk odd cor unit false d m j =
          equivariantGenusZeroJFunction B unit bulk odd cor d m j
    let Z := ComplexPoint Y.over
    let H := OrdinaryCohomologyRing Z ℂ
    (∃ (B : H ≃ₗ[ℂ] Module.Dual ℂ H) (cor : D → ℕ → List H → Module.Dual ℂ H),
      OrdinaryFundamentalSolutionInputs Y B cor ∧ equations B cor 1 ∧
      ∀ (n : ℕ) (powers : Fin n → ℕ) (d : D) (v : Fin n → OrdinaryCohomologyRing Z ℚ),
        let integral := descendantCorrelators Y n powers
        integral.2 d v = ∑ β ∈ (representedStableMapHomologyClasses_finite Y d).toFinset, integral.1 β v) ∧
      let HT := BorelCohomologyRing Z ℂ
      let A := Polynomial ℂ
      letI : Module A HT := Module.compHom HT (Polynomial.aeval (R := ℂ) (borelLambda Z ℂ)).toRingHom
      ∃ (B : HT ≃ₗ[A] Module.Dual A HT) (cor : D → ℕ → List HT → Module.Dual A HT),
        GeometricBorelFundamentalSolutionInputs Y B cor ∧ equations B cor 1 ∧
        ∀ (n : ℕ) (d : D) (s : ℕ),
          let classes := representedStableMapNumericalFiber Y d
          ∀ (stage : FiniteBorelDescendantStage classes n s (2*s) (borelApproximation Z s) (borelApproximation PUnit s))
            (v : Fin n → DirectSum ℕ (fun j => ↥((borelApproximation Z s).singularCohomology
              (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j))) (powers : Fin n → ℕ),
            finiteBorelDescendantCoefficient d classes Prod.fst
              (fun c => c.2 ∈ representedStableMapHomologyClasses Y.over c.1) (mem_representedStableMapNumericalFiber Y d)
              stage v powers =
              ∑ c : classes, let one : Finset PUnit.{1} := Finset.univ
                finiteBorelDescendantCoefficient d one (fun _ => d) (fun _ => True) (by intro z; simp [one])
                  (stage.reindex (fun _ : one => c)) v powers := by
  intro D equations Z H
  constructor
  · obtain ⟨B, cor, hIn⟩ := ordinaryFSInputsExist Y
    refine ⟨B, cor, hIn, ?_, ?_⟩
    · intro J _ bulk odd d m x xOdd k
      constructor
      · by_cases hdm : d = 0 ∧ m = 0
        · simp [genusZeroFundamentalSolution, hdm]
        · simp only [genusZeroFundamentalSolution, hdm, ↓reduceIte]
          rw [map_smul, LinearEquiv.apply_symm_apply]
      · intro j
        exact fundamentalSolutionUnitEqJ B 1 bulk odd cor d m j
    · intro n powers d v
      rfl
  · intro HT A
    let _ : Module A HT :=
      Module.compHom HT (Polynomial.aeval (R := ℂ) (borelLambda Z ℂ)).toRingHom
    obtain ⟨B, cor, hIn⟩ := geometricBorelFSInputsExist Y _coordinates
    refine ⟨B, cor, hIn, ?_, ?_⟩
    · intro J _ bulk odd d m x xOdd k
      constructor
      · by_cases hdm : d = 0 ∧ m = 0
        · simp [genusZeroFundamentalSolution, hdm]
        · simp only [genusZeroFundamentalSolution, hdm, ↓reduceIte]
          rw [map_smul, LinearEquiv.apply_symm_apply]
      · intro j
        exact fundamentalSolutionUnitEqJ B 1 bulk odd cor d m j
    · intro n d s classes stage v powers
      exact finiteBorelDescendantSumOverClasses d classes Prod.fst
        (fun c => c.2 ∈ representedStableMapHomologyClasses Y.over c.1)
        (mem_representedStableMapNumericalFiber Y d) stage v powers

end HodgeAtoms
