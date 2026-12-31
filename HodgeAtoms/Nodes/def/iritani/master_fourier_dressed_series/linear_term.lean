module

public import HodgeAtoms.Nodes.«def».iritani.master_fourier_dressed_series
import HodgeAtoms.Nodes.«def».iritani.master_fourier_dressed_series.api
import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTarget_continuousSMul
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.unit_linear_term
import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity.api
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_inputs.two_point_unit
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_inputs.two_point_psi
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_inputs_unique

/-!
# The linear term of the dressed series of the unit in class zero
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped MonObj TensorProduct
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "W[" X "," I "]" => masterBlowup X I

/-- The basis element equal to the unit has degree zero. -/
theorem borelFrame_unit_degree_eq_zero (F : Type) [TopologicalSpace F] [MulAction ℂˣ F]
    [ContinuousSMul ℂˣ F] {N : ℕ} :
    letI : Module (Polynomial ℂ) (BorelCohomologyRing F ℂ) :=
      Module.compHom _ (Polynomial.aeval (R := ℂ) (borelLambda F ℂ)).toRingHom
    ∀ (b : Module.Basis (Fin N) (Polynomial ℂ) (BorelCohomologyRing F ℂ)) (one : Fin N)
      (degree : Fin N → ℕ), b one = 1 → (∀ i k, k ≠ degree i → (b i) k = 0) → degree one = 0 := by
  letI : Module (Polynomial ℂ) (BorelCohomologyRing F ℂ) :=
    Module.compHom _ (Polynomial.aeval (R := ℂ) (borelLambda F ℂ)).toRingHom
  intro b one degree hb1 hdeg
  by_contra hne
  refine b.ne_zero one ?_
  rw [hb1]
  refine DFinsupp.ext fun k => ?_
  by_cases hk : k = 0
  · subst hk
    rw [← hb1]
    exact hdeg one 0 (Ne.symm hne)
  · exact DirectSum.of_eq_of_ne 0 k _ hk

open scoped Classical in
/-- The coefficient of the dressed series of the unit input in class zero that is linear in the
bulk variable `(i, n)` is `λ^n b_i` at loop exponent `-1`, and has no other loop exponent. -/
theorem masterFourierDressedSeries_linear_term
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
      b one = 1 → degree one % 2 = 0 →
      ∀ f, MasterFourierDressedSeries X I g N b degree
          (fun d m => if d = 0 ∧ m = 0 then Finsupp.single (one, 0) 1 else 0) f →
        ∀ a : Fin N ×ₗ ℕ, BorelLoopExpansionAtInfinity F ℂ (f 0 (Finsupp.single a 1))
          (fun t => if t = -1 then ((Polynomial.X : A) ^ (ofLex a).2) • b (ofLex a).1 else 0) := by
  dsimp only
  intro b one degree hb1 hodd f hf a
  letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
  letI : ModObj (T).X W[X.over,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
  letI : Module (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ) :=
    Module.compHom _ (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint W[X.over,I]) ℂ)).toRingHom
  obtain ⟨ω, B, cor, hgeo, hexp⟩ := masterFourierDressedSeries_exists X I g N b degree _ f hf
  letI : ModObj (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))).X
      (masterEquivariantTarget X I).over := masterTargetModObj g
  letI : MulAction ℂˣ (ComplexPoint (masterEquivariantTarget X I).over) :=
    masterTargetMulAction g
  letI : ContinuousSMul ℂˣ (ComplexPoint (masterEquivariantTarget X I).over) :=
    masterTarget_continuousSMul g
  have inj : Function.Injective (Polynomial.aeval (R := ℂ) (borelLambda PUnit ℂ)) :=
    lambdaInjective (ComplexPoint W[X.over,I]) ⟨N, b, one, hb1⟩
  have h0 : ∀ x, cor 0 0 [b one, x] = B x := fun x => LinearMap.ext fun y => by
    rw [hb1]
    exact GeometricBorelFundamentalSolutionInputs.correlator_zero_unit
      (masterEquivariantTarget X I) inj B cor hgeo x y
  have hpsi : ∀ (k : ℕ) x, 0 < k → cor 0 k [b one, x] = 0 := fun k x hk => LinearMap.ext fun y =>
    GeometricBorelFundamentalSolutionInputs.correlator_zero_psi
      (masterEquivariantTarget X I) inj B cor hgeo k hk (b one) x y
  letI := effectiveCurveAntidiagonal (masterEquivariantTarget X I).structureMap ω
  have key := fun t => fundamentalSolutionTangentCoefficient_unit_single B
    (fun a : Fin N ×ₗ ℕ => ((Polynomial.X : Polynomial ℂ) ^ (ofLex a).2) • b (ofLex a).1)
    (fun a : Fin N ×ₗ ℕ => decide (degree (ofLex a).1 % 2 = 1)) cor b
    (fun a => decide (degree a % 2 = 1)) one (by simp [hodd]) h0 hpsi a t _ (fun _ _ => rfl)
  exact (funext key) ▸ hexp 0 (Finsupp.single a 1)

open scoped Classical in
/-- For the frame coordinates of any equivariant class `c`, the same combination of the linear
class-zero coefficients of the dressed series of the unit is `c` at loop exponent `-1`, and has no
other loop exponent. -/
theorem masterFourierDressedSeries_linear_combination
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
      b one = 1 → degree one % 2 = 0 →
      ∀ f, MasterFourierDressedSeries X I g N b degree
          (fun d m => if d = 0 ∧ m = 0 then Finsupp.single (one, 0) 1 else 0) f →
        ∀ c : H, BorelLoopExpansionAtInfinity F ℂ
          ((b.repr c).sum fun i p => p.sum fun n s =>
            s • f 0 (Finsupp.single (toLex (i, n)) (1 : ℕ)))
          (fun t => if t = -1 then c else 0) := by
  dsimp only
  intro b one degree hb1 hodd f hf c
  letI : ModObj (T).X W[X.over,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
  letI : Module (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ) :=
    Module.compHom _ (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint W[X.over,I]) ℂ)).toRingHom
  haveI : IsScalarTower ℂ (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ) :=
    IsScalarTower.of_algebraMap_smul fun s x => by
      change Polynomial.aeval (borelLambda (ComplexPoint W[X.over,I]) ℂ) (Polynomial.C s) * x = _
      rw [Polynomial.aeval_C, ← Algebra.smul_def]
  have hlin := masterFourierDressedSeries_linear_term X I g N b one degree hb1 hodd f hf
  have hsum := borelLoopExpansionAtInfinity_sum (ComplexPoint W[X.over,I]) ℂ (b.repr c).support
    (fun i => ∑ n ∈ (b.repr c i).support,
      (b.repr c i).coeff n • f 0 (Finsupp.single (toLex (i, n)) (1 : ℕ)))
    (fun i t => ∑ n ∈ (b.repr c i).support, (b.repr c i).coeff n •
      (if t = -1 then ((Polynomial.X : Polynomial ℂ) ^ n) • b i else 0))
    fun i _ => borelLoopExpansionAtInfinity_sum (ComplexPoint W[X.over,I]) ℂ _ _ _
      fun n _ => borelLoopExpansionAtInfinity_smul (ComplexPoint W[X.over,I]) ℂ _
        (hlin (toLex (i, n)))
  have hcoef : (fun t : ℤ => ∑ i ∈ (b.repr c).support, ∑ n ∈ (b.repr c i).support,
      (b.repr c i).coeff n •
        (if t = -1 then ((Polynomial.X : Polynomial ℂ) ^ n) • b i else 0)) =
      fun t => if t = -1 then c else 0 := by
    funext t
    by_cases ht : t = -1
    · simp only [ht, if_true]
      exact sum_repr_coeff_smul_X_pow b c
    · simp only [ht, if_false, smul_zero, Finset.sum_const_zero]
  exact hcoef ▸ hsum

open scoped Classical in
/-- For the frame coordinates of any equivariant class `c`, the loop variable `z` times the same
combination of the linear class-zero coefficients of the dressed series of the unit is `c`. -/
theorem masterFourierDressedSeries_z_mul_linear_combination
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
      b one = 1 → degree one % 2 = 0 →
      ∀ f, MasterFourierDressedSeries X I g N b degree
          (fun d m => if d = 0 ∧ m = 0 then Finsupp.single (one, 0) 1 else 0) f →
        ∀ c : H, algebraMap (MvPolynomial Bool ℂ) (LocalizedBorelLoopCohomology F ℂ)
            (MvPolynomial.X false) *
          ((b.repr c).sum fun i p => p.sum fun n s =>
            s • f 0 (Finsupp.single (toLex (i, n)) (1 : ℕ))) =
          (1 : HomogeneousParameterLocalization ℂ) ⊗ₜ[MvPolynomial Bool ℂ]
            (Polynomial.C c : BorelLoopCohomologyRing F ℂ) := by
  dsimp only
  intro b one degree hb1 hodd f hf c
  letI : ModObj (T).X W[X.over,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
  have h1 := borelLoopExpansionAtInfinity_z_mul (ComplexPoint W[X.over,I]) ℂ
    (masterFourierDressedSeries_linear_combination X I g N b one degree hb1 hodd f hf c)
  have h2 := borelPolynomialExpansionAtInfinity (ComplexPoint W[X.over,I]) ℂ (Polynomial.C c)
  refine borelLoopExpansionAtInfinity_eq_of_same (ComplexPoint W[X.over,I]) ℂ h1 ?_
  refine (congrArg (BorelLoopExpansionAtInfinity (ComplexPoint W[X.over,I]) ℂ _) ?_).mp h2
  funext i
  rw [Polynomial.coeff_C]
  split_ifs <;> first | rfl | omega

end HodgeAtoms
