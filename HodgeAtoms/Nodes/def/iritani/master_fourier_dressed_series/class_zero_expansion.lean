module

public import HodgeAtoms.Nodes.«def».iritani.master_fourier_dressed_series
public import HodgeAtoms.Nodes.«def».iritani.fourier_left_bulk_coefficient
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.localizedZ
import HodgeAtoms.Nodes.«def».iritani.fourier_left_bulk_coefficient.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_dressed_series.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_dressed_series.linear_term
import HodgeAtoms.Nodes.«def».iritani.master_fourier_dressed_series_bulk_derivative
import HodgeAtoms.Nodes.change.fundamental_solution_tangent_coefficient
import HodgeAtoms.Nodes.change.fundamental_solution_tangent_coefficient.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign.monotone.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.api

/-!
# The dressed series of the unit in class zero

The coefficient of a bulk monomial in class zero has no nonnegative loop exponent except the unit
at the trivial monomial, and one derivative in a bulk variable removes the loop exponent `-1` from
every monomial of degree at least two.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped MonObj TensorProduct
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "W[" X "," I "]" => masterBlowup X I

/-- The tangent coefficient of a constant class in degree zero has no positive loop exponent, and
at loop exponent zero it is the class itself at the trivial monomial. -/
private theorem fundamentalSolutionTangentCoefficient_single_nonneg {R₀ H D J I : Type*}
    [CommRing R₀] [Algebra ℚ (Polynomial R₀)] [AddCommGroup H] [Module (Polynomial R₀) H]
    [AddMonoid D] [DecidableEq D] [Finset.HasAntidiagonal D] [LinearOrder J]
    (pairing : H ≃ₗ[Polynomial R₀] Module.Dual (Polynomial R₀) H) (bulk : J → H)
    (bulkOdd : J → Bool) (correlator : D → ℕ → List H → Module.Dual (Polynomial R₀) H)
    (basis : I → H) (basisOdd : I → Bool) (idx : I) (k : ℕ) (m : J →₀ ℕ) (t : ℤ) (ht : 0 ≤ t) :
    fundamentalSolutionTangentCoefficient pairing bulk bulkOdd correlator basis basisOdd
        (fun d' m' => if d' = 0 ∧ m' = 0 then
          Finsupp.single (idx, 0) ((Polynomial.X : Polynomial R₀) ^ k) else 0) 0 m t =
      if m = 0 ∧ t = 0 then ((Polynomial.X : Polynomial R₀) ^ k) • basis idx else 0 := by
  classical
  by_cases hodd : ∀ j, bulkOdd j = true → m j ≤ 1
  · rw [fundamentalSolutionTangentCoefficient_single pairing bulk bulkOdd correlator basis basisOdd
      idx k 0 m t hodd]
    by_cases ht0 : t = 0
    · subst ht0
      rw [ite_eq_left le_rfl, show ((0 : ℤ) - 0).toNat = 0 by simp,
        genusZeroFundamentalSolution_zero]
      by_cases hm : m = 0
      · subst hm
        rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_left ⟨rfl, rfl⟩,
          bulkKoszulSign_of_monotone _
            (((0 : J →₀ ℕ).toMultiset.sort (fun a b => a ≤ b)).get)
            (List.pairwise_iff_get.mp
              (Multiset.pairwise_sort (0 : J →₀ ℕ).toMultiset (fun a b => a ≤ b))),
          one_smul]
      · rw [ite_eq_right (fun h => hm h.2), ite_eq_right (fun h => hm h.1), smul_zero, smul_zero]
    · rw [ite_eq_right (by omega), smul_zero, ite_eq_right (fun h => ht0 h.2)]
  · rw [fundamentalSolutionTangentCoefficient_eq_zero_of_not_squarefree _ _ _ _ _ _ _ _ _ _ hodd,
      ite_eq_right]
    rintro ⟨rfl, -⟩
    exact hodd fun j _ => by simp

open scoped Classical in
/-- Class-zero coefficients of the dressed series of the unit. (1) Each has an expansion with no
nonnegative loop exponent except the unit at the trivial monomial, and with `λ^n b_i` at loop
exponent `-1` for the monomial `(i, n)`. (2) A monomial with a repeated odd variable has expansion
zero. (3) The derivative of a monomial of degree at least two has an expansion which vanishes at
loop exponent zero. -/
@[blueprint "master_fourier_dressed_series_class_zero_expansion"]
theorem masterFourierDressedSeries_class_zero_expansion
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (N : ℕ) :
    letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
    letI : ModObj (T).X W[X.over,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
    let F := ComplexPoint W[X.over,I]
    let H := BorelCohomologyRing F ℂ
    let A := Polynomial ℂ
    letI : Module A H := Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda F ℂ)).toRingHom
    ∀ (b : Module.Basis (Fin N) A H) (one : Fin N) (degree : Fin N → ℕ),
      b one = 1 → (∀ i q, q ≠ degree i → (b i) q = 0) →
      ∀ f, MasterFourierDressedSeries X I g N b degree
          (fun d m => if d = 0 ∧ m = 0 then Finsupp.single (one, 0) 1 else 0) f →
        (∀ m : (Fin N ×ₗ ℕ) →₀ ℕ, ∃ a : ℤ → H, BorelLoopExpansionAtInfinity F ℂ (f 0 m) a ∧
          (∀ t : ℤ, 0 ≤ t → a t = if m = 0 ∧ t = 0 then 1 else 0) ∧
          ∀ c : Fin N ×ₗ ℕ, m = Finsupp.single c 1 →
            a (-1) = ((Polynomial.X : A) ^ (ofLex c).2) • b (ofLex c).1) ∧
        (∀ (c : Fin N ×ₗ ℕ) (m : (Fin N ×ₗ ℕ) →₀ ℕ),
          fourierLeftBulkCoefficient
              (fun c : Fin N ×ₗ ℕ => 2 - (degree c.1 : ℤ) - 2 * (c.2 : ℤ)) c m = 0 →
            BorelLoopExpansionAtInfinity F ℂ (f 0 (m + Finsupp.single c 1)) (fun _ => 0)) ∧
        ∀ (c : Fin N ×ₗ ℕ) (m : (Fin N ×ₗ ℕ) →₀ ℕ), m ≠ 0 →
          ∃ a : ℤ → H, BorelLoopExpansionAtInfinity F ℂ
            (fourierLeftBulkCoefficient
              (fun c : Fin N ×ₗ ℕ => 2 - (degree c.1 : ℤ) - 2 * (c.2 : ℤ)) c m •
              (localizedZ F * f 0 (m + Finsupp.single c 1))) a ∧ a 0 = 0 := by
  dsimp only
  intro b one degree hb1 hdeg f hf
  let : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
  let : ModObj (T).X W[X.over,I] := g.action
  let : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
  let : Module (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ) :=
    Module.compHom _ (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint W[X.over,I]) ℂ)).toRingHom
  have hodd1 : degree one % 2 = 0 := by
    rw [borelFrame_unit_degree_eq_zero (ComplexPoint W[X.over,I]) b one degree hb1 hdeg]
  have hp : (fun (d : effectiveNumericalCurveClasses (W[X.over,I]).hom)
      (m : (Fin N ×ₗ ℕ) →₀ ℕ) => if d = 0 ∧ m = 0 then
        (Finsupp.single (one, 0) 1 : (Fin N × ℕ) →₀ Polynomial ℂ) else 0) =
      fun d m => if d = 0 ∧ m = 0 then
        Finsupp.single (one, 0) ((Polynomial.X : Polynomial ℂ) ^ 0) else 0 := by
    simp only [pow_zero]
  have hf0 := hf
  rw [hp] at hf0
  refine ⟨fun m => ?_, fun c m hcm => ?_, fun c m hm => ?_⟩
  · by_cases hs : ∃ c : Fin N ×ₗ ℕ, m = Finsupp.single c 1
    · obtain ⟨c, rfl⟩ := hs
      refine ⟨_, masterFourierDressedSeries_linear_term X I g N b one degree hb1 hodd1 f hf c,
        fun t ht => ?_, fun c' hc' => ?_⟩
      · rw [ite_eq_right (by omega), ite_eq_right]
        exact fun h => Finsupp.single_ne_zero.mpr one_ne_zero h.1
      · obtain rfl := (Finsupp.single_left_inj one_ne_zero).mp hc'
        exact ite_eq_left rfl
    · obtain ⟨ω, B, cor, -, hexp⟩ := masterFourierDressedSeries_exists X I g N b degree _ f hf0
      let := effectiveCurveAntidiagonal (masterEquivariantTarget X I).structureMap ω
      refine ⟨_, hexp 0 m, fun t ht => ?_, fun c hc => (hs ⟨c, hc⟩).elim⟩
      refine (fundamentalSolutionTangentCoefficient_single_nonneg B _ _ cor b _ one 0 m t ht).trans ?_
      rw [pow_zero, one_smul, hb1]
  · obtain ⟨ω, B, cor, -, hexp⟩ := masterFourierDressedSeries_exists X I g N b degree _ f hf0
    let := effectiveCurveAntidiagonal (masterEquivariantTarget X I).structureMap ω
    have hrep : ∃ i : Fin N ×ₗ ℕ, Odd (2 - (degree i.1 : ℤ) - 2 * (i.2 : ℤ)) ∧
        1 < m i + Finsupp.single c 1 i := by
      by_contra hne
      rw [fourierLeftBulkCoefficient_of_not_repeated _ c m hne] at hcm
      rcases mul_eq_zero.mp hcm with h | h
      · exact pow_ne_zero _ (by norm_num) h
      · omega
    obtain ⟨i, hi, hi2⟩ := hrep
    have hz : (fun t => fundamentalSolutionTangentCoefficient B
        (fun a : Fin N ×ₗ ℕ => ((Polynomial.X : Polynomial ℂ) ^ (ofLex a).2) • b (ofLex a).1)
        (fun a : Fin N ×ₗ ℕ => decide (degree (ofLex a).1 % 2 = 1)) cor b
        (fun a => decide (degree a % 2 = 1))
        (fun d m => if d = 0 ∧ m = 0 then
          Finsupp.single (one, 0) ((Polynomial.X : Polynomial ℂ) ^ 0) else 0) 0
        (m + Finsupp.single c 1) t) = fun _ => 0 := by
      funext t
      refine fundamentalSolutionTangentCoefficient_eq_zero_of_not_squarefree _ _ _ _ _ _ _ _ _ _
        fun h => ?_
      have h1 := h i (decide_eq_true (by
        rw [Int.odd_iff] at hi
        change degree i.1 % 2 = 1
        omega))
      rw [Finsupp.add_apply] at h1
      omega
    exact hz ▸ hexp 0 (m + Finsupp.single c 1)
  · have hd := masterFourierDressedSeries_bulk_derivative X I g N b one degree hb1 hdeg f hf c
    obtain ⟨ω, B, cor, -, hexp⟩ := masterFourierDressedSeries_exists X I g N b degree _ _ hd
    let := effectiveCurveAntidiagonal (masterEquivariantTarget X I).structureMap ω
    refine ⟨_, hexp 0 m, ?_⟩
    refine (fundamentalSolutionTangentCoefficient_single_nonneg B _ _ cor b _ c.1 c.2 m 0
      le_rfl).trans ?_
    exact ite_eq_right fun h => hm h.1

end HodgeAtoms
