module

public import HodgeAtoms.Nodes.«def».iritani.master_fourier_dressed_series
import all HodgeAtoms.Nodes.«def».iritani.master_fourier_dressed_series
import HodgeAtoms.Nodes.change.fundamental_solution_tangent_coefficient.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_ample_energy_pos_and_finite
public import HodgeAtoms.Nodes.change.fundamental_solution_tangent_coefficient
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTargetModObj
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTargetMulAction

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

/-- Every coefficient of a `MasterFourierDressedSeries` admits a `BorelLoopExpansionAtInfinity`,
and at `(0, 0)` its expansion is the raw degree-`(0, 0)` polynomial input `p 0 0`. -/
theorem masterFourierDressedSeries_def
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
      (f : D → ((Fin N ×ₗ ℕ) →₀ ℕ) → LocalizedBorelLoopCohomology F ℂ),
      MasterFourierDressedSeries X I g N b degree p f →
      (∀ d m, ∃ a : ℤ → H, BorelLoopExpansionAtInfinity F ℂ (f d m) a) ∧
      BorelLoopExpansionAtInfinity F ℂ (f 0 0)
        (fun i => (p 0 0).sum fun term c => if (term.2 : ℤ) = i then c • b term.1 else 0) := by
  dsimp only
  intro b degree p f hf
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
  obtain ⟨ω, B, cor, _, hexp⟩ := hf
  refine ⟨fun d m => ⟨_, hexp d m⟩, ?_⟩
  let := effectiveCurveAntidiagonal (W[X.over,I]).hom ω
  have hanti0 : Finset.antidiagonal (0 : effectiveNumericalCurveClasses (W[X.over,I]).hom) = {(0, 0)} := by
    ext ⟨u, v⟩
    simp only [Finset.mem_antidiagonal, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · intro huv
      have hpos := (BlowupCoefficientRings.ampleCurveEnergy_pos_and_finite (W[X.over,I]).hom ω).1
      let E := (ampleCurveEnergy (W[X.over,I]).hom ω).comp
        (effectiveNumericalCurveClasses (W[X.over,I]).hom).subtype
      have hE : E u + E v = 0 := by
        rw [← map_add, huv, map_zero]
      have hu : 0 ≤ E u := by
        by_cases h : u = 0
        · simp [h]
        · exact (hpos u h).le
      have hv : 0 ≤ E v := by
        by_cases h : v = 0
        · simp [h]
        · exact (hpos v h).le
      constructor
      · by_contra hne
        have hu' : 0 < E u := hpos u hne
        linarith
      · by_contra hne
        have hv' : 0 < E v := hpos v hne
        linarith
    · rintro ⟨rfl, rfl⟩
      simp
  have h0 := hexp 0 0
  let B' : BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ ≃ₗ[Polynomial ℂ]
      Module.Dual (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ) := B
  let cor' : effectiveNumericalCurveClasses (W[X.over,I]).hom → ℕ →
      List (BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ) →
      Module.Dual (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ) := cor
  have heq : (fun i => fundamentalSolutionTangentCoefficient B'
      (fun a : Fin N ×ₗ ℕ => ((Polynomial.X : Polynomial ℂ) ^ (ofLex a).2) • b (ofLex a).1)
      (fun a : Fin N ×ₗ ℕ => decide (degree (ofLex a).1 % 2 = 1)) cor' b
      (fun a => decide (degree a % 2 = 1)) p 0 0 i) =
      (fun i => (p 0 0).sum fun term c => if (term.2 : ℤ) = i then c • b term.1 else 0) := by
    funext i
    exact fundamentalSolutionTangentCoefficient_zero_zero B' _ _ cor' b _ p hanti0 i
  change BorelLoopExpansionAtInfinity (ComplexPoint W[X.over,I]) ℂ (f 0 0)
    (fun i => fundamentalSolutionTangentCoefficient B'
      (fun a : Fin N ×ₗ ℕ => ((Polynomial.X : Polynomial ℂ) ^ (ofLex a).2) • b (ofLex a).1)
      (fun a : Fin N ×ₗ ℕ => decide (degree (ofLex a).1 % 2 = 1)) cor' b
      (fun a => decide (degree a % 2 = 1)) p 0 0 i) at h0
  rw [heq] at h0
  exact h0

/-- A family is a `MasterFourierDressedSeries` exactly when there is a single
geometric witness: an ample class, the pairing and the last-mark covectors of
the master blowup as a smooth projective variety, at which every coefficient
expands at infinity as the tangent coefficient of the input. -/
theorem masterFourierDressedSeries_iff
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
      (f : D → ((Fin N ×ₗ ℕ) →₀ ℕ) → LocalizedBorelLoopCohomology F ℂ),
      MasterFourierDressedSeries X I g N b degree p f ↔
      ∃ (ω : AmpleRealDivisorClass (W[X.over,I]).left)
        (B : H ≃ₗ[A] Module.Dual A H)
        (cor : D → ℕ → List H → Module.Dual A H),
        letI : ModObj (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))).X
            (masterEquivariantTarget X I).over := masterTargetModObj g
        letI : MulAction ℂˣ (ComplexPoint (masterEquivariantTarget X I).over) :=
          masterTargetMulAction g
        letI : ModObj (T).X (masterEquivariantTarget X I).over := g.action
        letI : ContinuousSMul ℂˣ (ComplexPoint (masterEquivariantTarget X I).over) :=
          complexPoint_continuousSMul (masterEquivariantTarget X I).over
        GeometricBorelFundamentalSolutionInputs (masterEquivariantTarget X I) B cor ∧
        letI := effectiveCurveAntidiagonal (W[X.over,I]).hom ω
        ∀ d m, BorelLoopExpansionAtInfinity F ℂ (f d m)
          (fundamentalSolutionTangentCoefficient B
            (fun a : Fin N ×ₗ ℕ => ((Polynomial.X : A) ^ (ofLex a).2) • b (ofLex a).1)
            (fun a : Fin N ×ₗ ℕ => decide (degree (ofLex a).1 % 2 = 1)) cor
            b (fun a => decide (degree a % 2 = 1)) p d m) := by
  dsimp only
  intro b degree p f
  constructor
  · intro hf
    obtain ⟨ω, B, cor, hgeo, hexp⟩ := hf
    exact ⟨ω, B, cor, hgeo, hexp⟩
  · rintro ⟨ω, B, cor, hgeo, hexp⟩
    exact ⟨ω, B, cor, hgeo, hexp⟩

/-- The witnesses of a dressed series: an ample class, a pairing and a correlator
with the geometric Borel fundamental solution inputs, whose tangent coefficient
expands every dressed coefficient. -/
theorem masterFourierDressedSeries_exists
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
      (f : D → ((Fin N ×ₗ ℕ) →₀ ℕ) → LocalizedBorelLoopCohomology F ℂ),
      MasterFourierDressedSeries X I g N b degree p f →
      ∃ (ω : AmpleRealDivisorClass (masterEquivariantTarget X I).scheme)
        (B : H ≃ₗ[A] Module.Dual A H)
        (cor : effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap →
          ℕ → List H → Module.Dual A H),
        letI : ModObj (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))).X
            (masterEquivariantTarget X I).over :=
          letI : ModObj (TauCeti.SplitTorus.groupScheme ℂ (Fin 1)).X W[X.over,I] := g.action
          Mod.scalarRestriction
            ((TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)
                (Finsupp.single (⟨0⟩ : ULift.{0} (Fin 1)) (1 : ℤ))) ≫
              (TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := ℂ) (sigma := Fin 1)
                (((Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 1)).toAddEquiv.trans
                  (AddEquiv.piUnique (fun _ : Fin 1 => ℤ))).toMultiplicative.toMonoidHom))).hom.hom
            W[X.over,I]
        letI : MulAction ℂˣ (ComplexPoint (masterEquivariantTarget X I).over) :=
          (inferInstance : MulAction ℂˣ F)
        letI : ContinuousSMul ℂˣ (ComplexPoint (masterEquivariantTarget X I).over) :=
          (inferInstance : ContinuousSMul ℂˣ F)
        GeometricBorelFundamentalSolutionInputs (masterEquivariantTarget X I) B cor ∧
        letI := effectiveCurveAntidiagonal (masterEquivariantTarget X I).structureMap ω
        ∀ d m, BorelLoopExpansionAtInfinity F ℂ (f d m)
          (fundamentalSolutionTangentCoefficient B
            (fun a => ((Polynomial.X : A) ^ (ofLex a).2) • b (ofLex a).1)
            (fun a => decide (degree (ofLex a).1 % 2 = 1)) cor b
            (fun a => decide (degree a % 2 = 1)) p d m) := by
  dsimp only
  intro b degree p f hf
  exact hf

/-- Package fundamental solution inputs and expansions as a dressed series. -/
theorem masterFourierDressedSeries_mk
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
      (f : D → ((Fin N ×ₗ ℕ) →₀ ℕ) → LocalizedBorelLoopCohomology F ℂ)
      (ω : AmpleRealDivisorClass (masterEquivariantTarget X I).scheme)
      (B : H ≃ₗ[A] Module.Dual A H)
      (cor : effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap →
        ℕ → List H → Module.Dual A H),
      letI : ModObj (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))).X
          (masterEquivariantTarget X I).over :=
        letI : ModObj (TauCeti.SplitTorus.groupScheme ℂ (Fin 1)).X W[X.over,I] := g.action
        Mod.scalarRestriction
          ((TauCeti.SplitTorus.characterGroupSchemeMap (R := ℂ)
              (Finsupp.single (⟨0⟩ : ULift.{0} (Fin 1)) (1 : ℤ))) ≫
            (TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := ℂ) (sigma := Fin 1)
              (((Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 1)).toAddEquiv.trans
                (AddEquiv.piUnique (fun _ : Fin 1 => ℤ))).toMultiplicative.toMonoidHom))).hom.hom
          W[X.over,I]
      letI : MulAction ℂˣ (ComplexPoint (masterEquivariantTarget X I).over) :=
        (inferInstance : MulAction ℂˣ F)
      letI : ContinuousSMul ℂˣ (ComplexPoint (masterEquivariantTarget X I).over) :=
        (inferInstance : ContinuousSMul ℂˣ F)
      GeometricBorelFundamentalSolutionInputs (masterEquivariantTarget X I) B cor →
      (letI := effectiveCurveAntidiagonal (masterEquivariantTarget X I).structureMap ω
       ∀ d m, BorelLoopExpansionAtInfinity F ℂ (f d m)
        (fundamentalSolutionTangentCoefficient B
          (fun a => ((Polynomial.X : A) ^ (ofLex a).2) • b (ofLex a).1)
          (fun a => decide (degree (ofLex a).1 % 2 = 1)) cor b
          (fun a => decide (degree a % 2 = 1)) p d m)) →
      MasterFourierDressedSeries X I g N b degree p f := by
  dsimp only
  intro b degree p f ω B cor h hexp
  exact ⟨ω, B, cor, h, hexp⟩

end HodgeAtoms
