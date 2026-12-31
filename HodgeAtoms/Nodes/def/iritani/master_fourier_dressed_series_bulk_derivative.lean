module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_dressed_series
public import HodgeAtoms.Nodes.«def».iritani.fourier_left_bulk_coefficient
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.localizedZ

import HodgeAtoms.Nodes.«def».iritani.master_fourier_dressed_series_bulk_derivative.relations
import HodgeAtoms.Nodes.«def».iritani.master_fourier_dressed_series_bulk_derivative.symmetry_nonzero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.borel_string_models
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.class_zero_symmetry
import HodgeAtoms.Nodes.change.geometric_borel_cor_zero_singleton_eq_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.stage_transfer_pairing
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.hat_surjective.loop_degree

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped MonObj
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "W[" X "," I "]" => masterBlowup X I

open scoped Classical in
/-- The bulk derivative of the dressed unit is the dressed series of the
single bulk monomial `λ^k b_i`: for `a = (i, k)`, the coefficient at `(d, m)`
of `M_W(θ)(λ^k b_i)` is the left-derivative coefficient at `a` times `z`
times the coefficient at `(d, m + e_a)` of `M_W(θ)1`. -/
@[blueprint "master_fourier_dressed_series_bulk_derivative"]
theorem masterFourierDressedSeries_bulk_derivative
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
    let D := effectiveNumericalCurveClasses (W[X.over,I]).hom
    letI : Module A H := Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda F ℂ)).toRingHom
    ∀ (b : Module.Basis (Fin N) A H) (one : Fin N) (degree : Fin N → ℕ),
      b one = 1 →
      (∀ i q, q ≠ degree i → (b i) q = 0) →
      ∀ (f : D → ((Fin N ×ₗ ℕ) →₀ ℕ) → LocalizedBorelLoopCohomology F ℂ),
        MasterFourierDressedSeries X I g N b degree
          (fun d m => if d = 0 ∧ m = 0 then Finsupp.single (one, 0) 1 else 0) f →
        ∀ a : Fin N ×ₗ ℕ,
          MasterFourierDressedSeries X I g N b degree
            (fun d m => if d = 0 ∧ m = 0 then
              Finsupp.single (a.1, 0) (Polynomial.X ^ a.2) else 0)
            (fun d m => fourierLeftBulkCoefficient
              (fun c : Fin N ×ₗ ℕ => 2 - (degree c.1 : ℤ) - 2 * (c.2 : ℤ)) a m •
              (localizedZ F * f d (m + Finsupp.single a 1))) := by
  dsimp only
  intro b one degree hb1 hdeg f hf
  refine masterFourierDressedSeries_bulk_derivative_of_relations X I g N b one degree hb1 hdeg f hf ?_
  intro B cor
  dsimp only
  intro hgeo
  have : IsProjective (W[X.over,I]).hom :=
    (masterBlowupStableMapTarget X I).2.2
  let : ModObj (T).X W[X.over,I] := g.action
  let : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
  let : Module (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ) :=
    Module.compHom _ (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint W[X.over,I]) ℂ)).toRingHom
  letI : ModObj (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))).X
      (masterEquivariantTarget X I).over := masterTargetModObj g
  letI : MulAction ℂˣ (ComplexPoint (masterEquivariantTarget X I).over) :=
    masterTargetMulAction g
  letI : ModObj (T).X (masterEquivariantTarget X I).over := g.action
  letI : ContinuousSMul ℂˣ (ComplexPoint (masterEquivariantTarget X I).over) :=
    complexPoint_continuousSMul (masterEquivariantTarget X I).over
  let H := BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ
  have hs := geometricBorelString_of_models (masterEquivariantTarget X I) N b degree hdeg B cor hgeo
  refine ⟨hs.1, hs.2, geometricBorel_cor_zero_singleton_eq_zero (masterEquivariantTarget X I) B cor hgeo, ?_⟩
  have hhom : ∀ (a' : Fin N ×ₗ ℕ) (q : ℕ),
      q ≠ degree (ofLex a').1 + 2 * (ofLex a').2 →
      (((Polynomial.X : Polynomial ℂ) ^ (ofLex a').2) • b (ofLex a').1) q = 0 := by
    intro a' q hq
    obtain ⟨c, hc⟩ := borelLambda_pow_mul_component (ComplexPoint W[X.over,I])
      (b (ofLex a').1) (degree (ofLex a').1) (hdeg (ofLex a').1) (ofLex a').2
    have hsm : ((Polynomial.X : Polynomial ℂ) ^ (ofLex a').2) • b (ofLex a').1 =
        (borelLambda (ComplexPoint W[X.over,I]) ℂ) ^ (ofLex a').2 * b (ofLex a').1 := by
      change Polynomial.aeval (borelLambda (ComplexPoint W[X.over,I]) ℂ)
          ((Polynomial.X : Polynomial ℂ) ^ (ofLex a').2) * b (ofLex a').1 = _
      rw [map_pow, Polynomial.aeval_X]
    rw [hsm, hc]
    exact DirectSum.of_eq_of_ne
      (β := fun k => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X.over,I]) k : Type))
      _ q c hq
  have hpar : ∀ a' : Fin N ×ₗ ℕ,
      (Odd (degree (ofLex a').1 + 2 * (ofLex a').2) ↔
        decide (degree (ofLex a').1 % 2 = 1) = true) := by
    intro a'
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨m, hm⟩
      omega
    · intro h
      refine ⟨degree (ofLex a').1 / 2 + (ofLex a').2, ?_⟩
      omega
  have hP : ∀ (d' : effectiveNumericalCurveClasses (W[X.over,I]).hom) (k : ℕ)
      (pre : List (BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ))
      (l₁ : List (Fin N ×ₗ ℕ)) (x y : Fin N ×ₗ ℕ) (l₂ : List (Fin N ×ₗ ℕ)),
      cor d' k (pre ++ (l₁ ++ x :: y :: l₂).map
          (fun a' : Fin N ×ₗ ℕ => ((Polynomial.X : Polynomial ℂ) ^ (ofLex a').2) • b (ofLex a').1)) =
        ((-1 : Polynomial ℂ) ^
          (if (fun a' => decide (degree (ofLex a').1 % 2 = 1)) x = true ∧
            (fun a' => decide (degree (ofLex a').1 % 2 = 1)) y = true then 1 else 0)) •
          cor d' k (pre ++ (l₁ ++ y :: x :: l₂).map
            (fun a' : Fin N ×ₗ ℕ => ((Polynomial.X : Polynomial ℂ) ^ (ofLex a').2) • b (ofLex a').1)) := by
    intro d' k pre l₁ x y l₂
    have hswap :
      ∀ (d : effectiveNumericalCurveClasses (W[X.over,I]).hom) (k : ℕ) (pre : List H)
        (x y : H) (rest : List H) (r s : ℕ),
        (∀ q, q ≠ r → x q = 0) → (∀ q, q ≠ s → y q = 0) →
        cor d k (pre ++ x :: y :: rest) =
          ((-1 : Polynomial ℂ) ^ (if Odd r ∧ Odd s then 1 else 0)) •
            cor d k (pre ++ y :: x :: rest) := by
      intro e
      by_cases he : e = 0
      · subst e
        exact geometricBorelCorrelator_symmetry_class_zero (masterEquivariantTarget X I)
          borelLambda_aeval_punit_injective B cor hgeo
      exact geometricBorelCorrelator_symmetry_nonzero (masterEquivariantTarget X I) B cor hgeo e he
    have hchild := hswap
      d' k (pre ++ l₁.map
        (fun a' : Fin N ×ₗ ℕ => ((Polynomial.X : Polynomial ℂ) ^ (ofLex a').2) • b (ofLex a').1))
      (((Polynomial.X : Polynomial ℂ) ^ (ofLex x).2) • b (ofLex x).1)
      (((Polynomial.X : Polynomial ℂ) ^ (ofLex y).2) • b (ofLex y).1)
      (l₂.map
        (fun a' : Fin N ×ₗ ℕ => ((Polynomial.X : Polynomial ℂ) ^ (ofLex a').2) • b (ofLex a').1))
      (degree (ofLex x).1 + 2 * (ofLex x).2) (degree (ofLex y).1 + 2 * (ofLex y).2)
      (hhom x) (hhom y)
    have e1 : (pre ++ l₁.map
        (fun a' : Fin N ×ₗ ℕ => ((Polynomial.X : Polynomial ℂ) ^ (ofLex a').2) • b (ofLex a').1)) ++
        (((Polynomial.X : Polynomial ℂ) ^ (ofLex x).2) • b (ofLex x).1) ::
          (((Polynomial.X : Polynomial ℂ) ^ (ofLex y).2) • b (ofLex y).1) ::
            l₂.map
              (fun a' : Fin N ×ₗ ℕ => ((Polynomial.X : Polynomial ℂ) ^ (ofLex a').2) • b (ofLex a').1) =
        pre ++ (l₁ ++ x :: y :: l₂).map
          (fun a' : Fin N ×ₗ ℕ => ((Polynomial.X : Polynomial ℂ) ^ (ofLex a').2) • b (ofLex a').1) := by
      simp [List.map_append, List.append_assoc]
    have e2 : (pre ++ l₁.map
        (fun a' : Fin N ×ₗ ℕ => ((Polynomial.X : Polynomial ℂ) ^ (ofLex a').2) • b (ofLex a').1)) ++
        (((Polynomial.X : Polynomial ℂ) ^ (ofLex y).2) • b (ofLex y).1) ::
          (((Polynomial.X : Polynomial ℂ) ^ (ofLex x).2) • b (ofLex x).1) ::
            l₂.map
              (fun a' : Fin N ×ₗ ℕ => ((Polynomial.X : Polynomial ℂ) ^ (ofLex a').2) • b (ofLex a').1) =
        pre ++ (l₁ ++ y :: x :: l₂).map
          (fun a' : Fin N ×ₗ ℕ => ((Polynomial.X : Polynomial ℂ) ^ (ofLex a').2) • b (ofLex a').1) := by
      simp [List.map_append, List.append_assoc]
    have hsign : (if Odd (degree (ofLex x).1 + 2 * (ofLex x).2) ∧
        Odd (degree (ofLex y).1 + 2 * (ofLex y).2) then (1 : ℕ) else 0) =
        (if (fun a' => decide (degree (ofLex a').1 % 2 = 1)) x = true ∧
          (fun a' => decide (degree (ofLex a').1 % 2 = 1)) y = true then 1 else 0) := by
      have hiff : (Odd (degree (ofLex x).1 + 2 * (ofLex x).2) ∧
          Odd (degree (ofLex y).1 + 2 * (ofLex y).2)) ↔
          ((fun a' => decide (degree (ofLex a').1 % 2 = 1)) x = true ∧
            (fun a' => decide (degree (ofLex a').1 % 2 = 1)) y = true) :=
        and_congr (hpar x) (hpar y)
      by_cases h : Odd (degree (ofLex x).1 + 2 * (ofLex x).2) ∧
          Odd (degree (ofLex y).1 + 2 * (ofLex y).2)
      · rw [if_pos h, if_pos (hiff.mp h)]
      · rw [if_neg h, if_neg (fun hh => h (hiff.mpr hh))]
    rw [← e1, ← e2, ← hsign]
    exact hchild
  exact hP

end HodgeAtoms
