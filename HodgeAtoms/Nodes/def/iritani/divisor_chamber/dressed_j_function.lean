module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_dressed_series
import HodgeAtoms.Nodes.«def».iritani.master_fourier_dressed_series.api
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_j_function
import HodgeAtoms.Nodes.«def».iritani.master_equivariant_j_function.api
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_frame
import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target
import HodgeAtoms.Nodes.change.fundamental_solution_unit_eq_j
import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity.api
import HodgeAtoms.Nodes.change.fundamental_solution_tangent_coefficient.api
import HodgeAtoms.Nodes.change.descendant_bulk_coefficient.words.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_dressed_series.linear_term
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.koszul
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_series_finiteness.equivariant_genus_zero_j_function
import Mathlib.Order.CompleteLattice.PiLex

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MonObj BigOperators TensorProduct DirectSum
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I

open scoped Classical in
/-- A dressed series with unit input is the equivariant J-function of the master blowup. -/
theorem masterEquivariantJFunction_of_dressed
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    {N : ℕ} (frame : MasterEquivariantFrame X I g N) (one : Fin N)
    (hone : frame.basis one = 1) :
    letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
    letI : ModObj (T).X W[X.over,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
    let F := ComplexPoint W[X.over,I]
    let D := effectiveNumericalCurveClasses (W[X.over,I]).hom
    let M := (Fin N ×ₗ ℕ) →₀ ℕ
    let p : D → M → ((Fin N × ℕ) →₀ Polynomial ℂ) :=
      fun d m => if d = 0 ∧ m = 0 then Finsupp.single (one, 0) (1 : Polynomial ℂ) else 0
    ∀ f : D → M → LocalizedBorelLoopCohomology F ℂ,
      MasterFourierDressedSeries X I g N frame.basis frame.degree p f →
      MasterEquivariantJFunction X I g frame f := by
  classical
  dsimp only
  intro f hf
  let : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
  let : ModObj (T).X W[X.over,I] := g.action
  let : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
  let : Module (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ) :=
    Module.compHom _ (Polynomial.aeval (R := ℂ)
      (borelLambda (ComplexPoint W[X.over,I]) ℂ)).toRingHom
  let F := ComplexPoint W[X.over,I]
  let D := effectiveNumericalCurveClasses (W[X.over,I]).hom
  let M := (Fin N ×ₗ ℕ) →₀ ℕ
  let p : D → M → ((Fin N × ℕ) →₀ Polynomial ℂ) :=
    fun d m => if d = 0 ∧ m = 0 then Finsupp.single (one, 0) (1 : Polynomial ℂ) else 0
  let bulk (a : Fin N ×ₗ ℕ) : BorelCohomologyRing F ℂ :=
    ((Polynomial.X : Polynomial ℂ) ^ (ofLex a).2) • frame.basis (ofLex a).1
  let basisOdd (a : Fin N) : Bool := decide (frame.degree a % 2 = 1)
  let odd (a : Fin N ×ₗ ℕ) : Bool := decide (frame.degree (ofLex a).1 % 2 = 1)
  obtain ⟨ωf, Bf, corf, hgeo_f, hexp_f⟩ :=
    (masterFourierDressedSeries_iff X I g N frame.basis frame.degree p f).mp hf
  let : Finset.HasAntidiagonal D := effectiveCurveAntidiagonal (W[X.over,I]).hom ωf
  rw [masterEquivariantJFunction_def X I g frame]
  dsimp only
  refine ⟨Bf, corf, hgeo_f, ?_⟩
  have hdeg_one : frame.degree one = 0 :=
    borelFrame_unit_degree_eq_zero F frame.basis one frame.degree hone frame.homogeneous
  have hodd_one : basisOdd one = false := by
    simp [basisOdd, hdeg_one]
  have hgen : ∀ (d : D) (m : M) (n : ℕ),
      genusZeroFundamentalSolution Bf bulk odd corf (frame.basis one)
          (basisOdd one) d m n =
        equivariantGenusZeroJFunction Bf 1 bulk odd corf d m n := by
    intro d m n
    rw [hodd_one, hone]
    exact fundamentalSolutionUnitEqJ Bf 1 bulk odd corf d m n
  have hseq : ∀ (d : D) (m : M) (i : ℤ),
      fundamentalSolutionTangentCoefficient Bf bulk odd corf frame.basis basisOdd p d m i =
        (if i ≤ 0 then equivariantGenusZeroJFunction Bf 1 bulk odd corf d m (-i).toNat
          else 0) := by
    intro d m i
    by_cases hodd : ∀ j : Fin N ×ₗ ℕ, odd j = true → m j ≤ 1
    · have hp0 : p = fun d' m' =>
          if d' = 0 ∧ m' = 0 then
            Finsupp.single (one, 0) ((Polynomial.X : Polynomial ℂ) ^ 0) else 0 := by
        funext d' m'
        by_cases h : d' = 0 ∧ m' = 0 <;> simp [p, h]
      rw [hp0, fundamentalSolutionTangentCoefficient_single Bf bulk odd corf frame.basis
        basisOdd one 0 d m i hodd]
      simp only [bulkKoszulSign_sort_get, pow_zero, one_smul, zero_sub]
      by_cases hi : i ≤ 0
      · simp [hi, hgen]
      · simp [hi]
    · have hnot := hodd
      push_neg at hnot
      obtain ⟨j, hjodd, hjnotle⟩ := hnot
      have hjgt : 1 < m j := by omega
      have hmem : j ∈ m.support :=
        Finsupp.mem_support_iff.mpr (by omega)
      have hrep : ∃ i ∈ m.support, odd i = true ∧ 1 < m i :=
        ⟨j, hmem, hjodd, hjgt⟩
      have hm0 : m ≠ 0 := by
        intro hm
        rw [hm] at hmem
        simp at hmem
      have hJzero : ∀ n : ℕ,
          equivariantGenusZeroJFunction Bf 1 bulk odd corf d m n = 0 := by
        intro n
        cases n with
        | zero =>
            unfold equivariantGenusZeroJFunction
            dsimp only
            simp [hm0]
        | succ k =>
            unfold equivariantGenusZeroJFunction
            dsimp only
            rw [ite_eq_right (by rintro ⟨-, hm⟩; exact hm0 hm)]
            rw [descendantBulkCoefficient_of_repeated odd m
              (fun word => corf d k (1 :: word.map bulk)) hrep]
            simp
      rw [fundamentalSolutionTangentCoefficient_eq_zero_of_not_squarefree _ _ _ _ _ _ _ _ _ _
        hodd]
      simp [hJzero]
  intro d m
  have hfun : fundamentalSolutionTangentCoefficient Bf bulk odd corf
        frame.basis basisOdd p d m =
      (fun i : ℤ => if i ≤ 0 then
        equivariantGenusZeroJFunction Bf 1 bulk odd corf d m (-i).toNat else 0) := by
    funext i
    exact hseq d m i
  have hExp := hexp_f d m
  rwa [hfun] at hExp

end HodgeAtoms
