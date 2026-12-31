module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_series_finiteness.equivariant_genus_zero_j_function
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_inputs
import HodgeAtoms.Nodes.change.fundamental_solution_unit_eq_j
import HodgeAtoms.Nodes.change.finite_borel_descendant_sum_over_classes
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data_public.masterCenterNormalData
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTargetModObj
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTarget_continuousSMul
public import Mathlib.CategoryTheory.Sigma.Basic
public import Mathlib.Data.Multiset.Interval
public import Mathlib.Data.Sigma.Interval
import TauCeti.Data.Nat.Factorial.Basic
public import TauCeti.Topology.Separation.Sigma

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory MonoidalCategory
open CartesianMonoidalCategory
open HodgeAtoms.Stack
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped BigOperators MonObj

namespace HodgeAtoms

set_option cleanup.letToHave false

attribute [local instance] Classical.propDecidable

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

/-- For a smooth connected projective complex variety `X` and smooth connected closed subvariety
`Z ⊂ X` of codimension `r ≥ 2`, the four targets `Y ∈ {X, X̃, Z, W}` of `master_data` have finite
represented stable-map homology support `B_Y(d)` in every effective numerical class `d ∈ M_Y`.
Consequently, for every fixed bulk monomial `m` and `k ∈ ℕ`, only finitely many represented
homological classes contribute to the coefficient of `Q_Y^d m z^(-k-1)` in the actual descendant
formula; for `Y = W` these are the actual `T`-equivariant virtual integrals over the same finite
numerical fiber, and the same finite class support applies to `M_W(u) 1`. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_series_finiteness.actual_equivariant_descendant_coefficients.finite_homological_support"]
theorem finiteHomologicalSupport
    (X : SmoothProjectiveComplexVariety)
    (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (gKir : degenerationGeometry X.over I
      ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩) :
    let Xtilde : SmoothProjectiveComplexVariety := smoothCenterBlowupVariety X I r hr hcodim
    let Z : SmoothProjectiveComplexVariety := (masterCenterNormalData X I r hr hcodim).1
    let W : SmoothProjectiveComplexVariety := masterEquivariantTarget X I
    let targets : Set SmoothProjectiveComplexVariety := {X, Xtilde, Z, W}
    letI : ModObj (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))).X W.over :=
      masterTargetModObj gKir
    letI : MulAction ℂˣ (ComplexPoint W.over) := masterTargetMulAction gKir
    letI : ContinuousSMul ℂˣ (ComplexPoint W.over) := masterTarget_continuousSMul gKir
    (∀ Y ∈ targets, ∀ d : effectiveNumericalCurveClasses Y.structureMap,
      (representedStableMapHomologyClasses Y.over d).Finite) ∧
    (∀ Y ∈ targets,
      let D := effectiveNumericalCurveClasses Y.structureMap
      let Zpt := ComplexPoint Y.over
      let H := OrdinaryCohomologyRing Zpt ℂ
      let Hq := OrdinaryCohomologyRing Zpt ℚ
      let change : Hq →+ H := DirectSum.map (rationalToComplexCohomology (TopCat.of Zpt))
      ∀ (B : H ≃ₗ[ℂ] Module.Dual ℂ H) (cor : D → ℕ → List H → Module.Dual ℂ H),
        OrdinaryFundamentalSolutionInputs Y B cor →
        ∀ {J : Type} [LinearOrder J] (bulk : J → Hq) (odd : J → Bool)
          (d : D) (m : J →₀ ℕ) (k : ℕ) (x b : Hq) (xOdd : Bool),
          B (genusZeroFundamentalSolution B (fun j => change (bulk j)) odd cor
            (change x) xOdd d m (k + 1)) (change b) =
            if d = 0 ∧ m = 0 then 0 else
              ∑ β ∈ (representedStableMapHomologyClasses_finite Y d).toFinset,
                ((-1 : ℂ) ^ (if xOdd then m.toMultiset.toList.countP odd else 0)) *
                  descendantBulkCoefficient odd m (fun word =>
                    let marks := (x :: word.map bulk) ++ [b]
                    let powers (i : Fin marks.length) :=
                      if i.val = (x :: word.map bulk).length then k else 0
                    ((descendantCorrelators Y marks.length powers).1 β marks.get : ℂ))) ∧
    (let D := effectiveNumericalCurveClasses W.structureMap
      let Wpt := ComplexPoint W.over
      let HT := BorelCohomologyRing Wpt ℂ
      let A := Polynomial ℂ
      letI : Module A HT :=
        Module.compHom HT (Polynomial.aeval (R := ℂ) (borelLambda Wpt ℂ)).toRingHom
      ∀ (B : HT ≃ₗ[A] Module.Dual A HT) (cor : D → ℕ → List HT → Module.Dual A HT),
        GeometricBorelFundamentalSolutionInputs W B cor →
        ∀ {J : Type} [LinearOrder J] (bulk : J → HT) (odd : J → Bool)
          (d : D) (m : J →₀ ℕ) (k : ℕ) (x b : HT) (xOdd : Bool),
          let classes := representedStableMapNumericalFiber W d
          (B (genusZeroFundamentalSolution B bulk odd cor x xOdd d m (k + 1)) b =
            if d = 0 ∧ m = 0 then 0 else
              ((-1 : A) ^ (if xOdd then m.toMultiset.toList.countP odd else 0)) *
                descendantBulkCoefficient odd m (fun word => cor d k (x :: word.map bulk) b)) ∧
          (∀ word : List J,
            let marks := (x :: word.map bulk) ++ [b]
            let powers (i : Fin marks.length) :=
              if i.val = (x :: word.map bulk).length then k else 0
            IsGeometricBorelDescendantValue W marks.length d marks.get powers
              (cor d k (x :: word.map bulk) b) ∧
            ∀ (s : ℕ)
              (stage : FiniteBorelDescendantStage classes marks.length s (2 * s)
                (borelApproximation Wpt s) (borelApproximation PUnit s))
              (v : Fin marks.length → DirectSum ℕ (fun j =>
                ↥((borelApproximation Wpt s).singularCohomology
                  (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j))),
              finiteBorelDescendantCoefficient d classes Prod.fst
                (fun c => c.2 ∈ representedStableMapHomologyClasses W.over c.1)
                (mem_representedStableMapNumericalFiber W d) stage v powers =
                ∑ c : classes,
                  finiteBorelDescendantCoefficient d (Finset.univ : Finset PUnit.{1})
                    (fun _ => d) (fun _ => True)
                    (fun _ => iff_of_true (Finset.mem_univ _) ⟨trivial, rfl⟩)
                    (stage.reindex (fun _ : (Finset.univ : Finset PUnit.{1}) => c)) v powers) ∧
          (genusZeroFundamentalSolution B bulk odd cor 1 false d m (k + 1) =
            equivariantGenusZeroJFunction B 1 bulk odd cor d m (k + 1) ∧
            ∀ word : List J,
              let marks := (1 :: word.map bulk) ++ [b]
              let powers (i : Fin marks.length) :=
                if i.val = (1 :: word.map bulk).length then k else 0
              IsGeometricBorelDescendantValue W marks.length d marks.get powers
                (cor d k (1 :: word.map bulk) b) ∧
              ∀ (s : ℕ)
                (stage : FiniteBorelDescendantStage classes marks.length s (2 * s)
                  (borelApproximation Wpt s) (borelApproximation PUnit s))
                (v : Fin marks.length → DirectSum ℕ (fun j =>
                  ↥((borelApproximation Wpt s).singularCohomology
                    (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j))),
                finiteBorelDescendantCoefficient d classes Prod.fst
                  (fun c => c.2 ∈ representedStableMapHomologyClasses W.over c.1)
                  (mem_representedStableMapNumericalFiber W d) stage v powers =
                  ∑ c : classes,
                    finiteBorelDescendantCoefficient d (Finset.univ : Finset PUnit.{1})
                      (fun _ => d) (fun _ => True)
                      (fun _ => iff_of_true (Finset.mem_univ _) ⟨trivial, rfl⟩)
                      (stage.reindex (fun _ : (Finset.univ : Finset PUnit.{1}) => c)) v powers)) := by
  intro Xtilde Z W targets
  apply And.intro
  · intro Y _ d
    exact representedStableMapHomologyClasses_finite Y d
  apply And.intro
  · intro Y _ D Zpt H Hq change B cor hIn J _ bulk odd d m k x b xOdd
    simp only [genusZeroFundamentalSolution]
    by_cases hdm : d = 0 ∧ m = 0
    · simp [hdm]
    · simp only [hdm, ↓reduceIte]
      rw [map_smul, LinearEquiv.apply_symm_apply, LinearMap.smul_apply, smul_eq_mul]
      have heval :
          (descendantBulkCoefficient odd m fun word =>
            cor d k (change x :: word.map fun j => change (bulk j)))
            (change b) =
          ∑ β ∈ (representedStableMapHomologyClasses_finite Y d).toFinset,
            descendantBulkCoefficient odd m (fun word =>
              let marks := (x :: word.map bulk) ++ [b]
              let powers (i : Fin marks.length) :=
                if i.val = (x :: word.map bulk).length then k else 0
              ((descendantCorrelators Y marks.length powers).1 β marks.get : ℂ)) := by
        simp only [descendantBulkCoefficient]
        split_ifs with hodd
        · simp
        · simp only [LinearMap.smul_apply, LinearMap.sum_apply, Finset.smul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun word _ => ?_
          have hmap :
              change x :: word.map (fun j => change (bulk j)) =
              (x :: word.map bulk).map change := by
            simp [List.map_map, Function.comp_def]
          rw [hmap, hIn.2.2 d k (x :: word.map bulk) b]
          have hdesc :
              let marks := (x :: word.map bulk) ++ [b]
              let powers (i : Fin marks.length) :=
                if i.val = (x :: word.map bulk).length then k else 0
              (descendantCorrelators Y marks.length powers).2 d marks.get =
                ∑ β ∈ (representedStableMapHomologyClasses_finite Y d).toFinset,
                  (descendantCorrelators Y marks.length powers).1 β marks.get := rfl
          rw [hdesc, Rat.cast_sum, Finset.smul_sum, Finset.smul_sum]
      rw [heval, Finset.mul_sum]
  · intro D Wpt HT A
    let _ : ModObj (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))).X W.over :=
      masterTargetModObj gKir
    let _ : MulAction ℂˣ (ComplexPoint W.over) := masterTargetMulAction gKir
    let _ : ContinuousSMul ℂˣ (ComplexPoint W.over) := masterTarget_continuousSMul gKir
    let _ : Module A HT :=
      Module.compHom HT (Polynomial.aeval (R := ℂ) (borelLambda Wpt ℂ)).toRingHom
    intro B cor hIn J _ bulk odd d m k x b xOdd classes
    apply And.intro
    · simp only [genusZeroFundamentalSolution]
      by_cases hdm : d = 0 ∧ m = 0
      · simp [hdm]
      · simp only [hdm, ↓reduceIte]
        rw [map_smul, LinearEquiv.apply_symm_apply, LinearMap.smul_apply, smul_eq_mul]
        congr 1
        simp only [descendantBulkCoefficient]
        split_ifs with hodd
        · rfl
        · simp only [LinearMap.smul_apply, LinearMap.sum_apply]
    apply And.intro
    · intro word
      refine ⟨hIn.2 d k (x :: word.map bulk) b, ?_⟩
      intro s stage v
      exact finiteBorelDescendantSumOverClasses d classes
        Prod.fst
        (fun c => c.2 ∈ representedStableMapHomologyClasses W.over c.1)
        (mem_representedStableMapNumericalFiber W d)
        stage v
        (fun i => if i.val = (x :: word.map bulk).length then k else 0)
    · refine ⟨fundamentalSolutionUnitEqJ B 1 bulk odd cor d m (k + 1), ?_⟩
      intro word
      refine ⟨hIn.2 d k (1 :: word.map bulk) b, ?_⟩
      intro s stage v
      exact finiteBorelDescendantSumOverClasses d classes
        Prod.fst
        (fun c => c.2 ∈ representedStableMapHomologyClasses W.over c.1)
        (mem_representedStableMapNumericalFiber W d)
        stage v
        (fun i => if i.val = (1 :: word.map bulk).length then k else 0)

end HodgeAtoms
