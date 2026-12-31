module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_dressed_series
import HodgeAtoms.Nodes.«def».iritani.master_fourier_dressed_series.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_dressed_series.linear.api
import HodgeAtoms.Nodes.«def».iritani.master_blowup_ample_divisor
import HodgeAtoms.Nodes.change.fundamental_solution_tangent_coefficient.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_ample_energy_pos_and_finite
public import HodgeAtoms.Nodes.change.fundamental_solution_tangent_coefficient
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTargetModObj
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTargetMulAction
import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity.api
import HodgeAtoms.Nodes.change.fundamental_solution_tangent_coefficient.linear
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_inputs_unique
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization
import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTarget_continuousSMul
import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTarget_action_coordinates

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped MonObj
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "W[" X "," I "]" => masterBlowup X I

/-- A dressed series is determined by its input. -/
@[blueprint "master_fourier_dressed_series_unique"]
theorem masterFourierDressedSeries_unique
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
    ∀ (b : Module.Basis (Fin N) A H) (degree : Fin N → ℕ)
      (p : D → ((Fin N ×ₗ ℕ) →₀ ℕ) → ((Fin N × ℕ) →₀ A))
      (f f' : D → ((Fin N ×ₗ ℕ) →₀ ℕ) → LocalizedBorelLoopCohomology F ℂ),
      MasterFourierDressedSeries X I g N b degree p f →
      MasterFourierDressedSeries X I g N b degree p f' → f = f' := by
  dsimp only
  intro b degree p f f' hf hf'
  let : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
  let : ModObj (T).X W[X.over,I] := g.action
  let : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
  let : Module (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ) :=
    Module.compHom _ (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint W[X.over,I]) ℂ)).toRingHom
  obtain ⟨ω1, B1, cor1, hgeo1, hexp1⟩ := (masterFourierDressedSeries_iff X I g N b degree p f).mp hf
  obtain ⟨ω2, B2, cor2, hgeo2, hexp2⟩ :=
    (masterFourierDressedSeries_iff X I g N b degree p f').mp hf'
  letI := masterTargetModObj g
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  obtain ⟨rfl, rfl⟩ := geometricBorelFundamentalSolutionInputs_unique _
    (masterTarget_action_coordinates g) B1 B2 cor1 cor2 hgeo1 hgeo2
  funext d m
  refine borelLoopExpansionAtInfinity_eq_of_same (ComplexPoint W[X.over,I]) ℂ (hexp1 d m) ?_
  refine (congrArg₂ (BorelLoopExpansionAtInfinity (ComplexPoint W[X.over,I]) ℂ) rfl ?_).mpr
    (hexp2 d m)
  funext i
  exact fundamentalSolutionTangentCoefficient_antidiagonal_independent _ _ B1 _ _ cor1 b _ p d m i

/-- A finite linear combination of dressed series is the dressed series of the combined input. -/
@[blueprint "master_fourier_dressed_series_finset_sum"]
theorem masterFourierDressedSeries_finset_sum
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
    ∀ (b : Module.Basis (Fin N) A H) (degree : Fin N → ℕ) {ν : Type} (s : Finset ν) (α : ν → ℂ)
      (p : ν → D → ((Fin N ×ₗ ℕ) →₀ ℕ) → ((Fin N × ℕ) →₀ A))
      (f : ν → D → ((Fin N ×ₗ ℕ) →₀ ℕ) → LocalizedBorelLoopCohomology F ℂ),
      (∀ i, MasterFourierDressedSeries X I g N b degree (p i) (f i)) →
      MasterFourierDressedSeries X I g N b degree (∑ i ∈ s, α i • p i)
        (fun d m => ∑ i ∈ s, α i • f i d m) := by
  dsimp only
  intro b degree ν s α p f h
  let : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
  let : ModObj (T).X W[X.over,I] := g.action
  let : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
  let : Module (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ) :=
    Module.compHom _ (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint W[X.over,I]) ℂ)).toRingHom
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨ω⟩ := (masterBlowup_exists_ample X.over I).2
    simp only [Finset.sum_empty]
    exact masterFourierDressedSeries_zero X I g N ω b degree
  | insert a s ha ih =>
    have h1 := masterFourierDressedSeries_add X I g N b degree _ _ _ _
      (masterFourierDressedSeries_smul X I g N b degree (α a) _ _ (h a)) ih
    simp only [Finset.sum_insert ha]
    exact h1

end HodgeAtoms
