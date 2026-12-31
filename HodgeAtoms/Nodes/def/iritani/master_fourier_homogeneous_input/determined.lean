module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.api
import HodgeAtoms.Nodes.«def».iritani.localized_rational_givental_space.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_dressed_series.api
import HodgeAtoms.Nodes.«def».iritani.master_blowup.api
import HodgeAtoms.Nodes.«def».iritani.master_blowup.curve_equiv
import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTarget_action_coordinates
import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTarget_continuousSMul
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.api
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_inputs_unique
import HodgeAtoms.Nodes.change.fundamental_solution_tangent_coefficient.api
import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity.api

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj BigOperators
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.BlowupCoefficientRings
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I

local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)

/-- A homogeneous master Fourier input is determined by its positive polynomial part: two inputs
with the same positive part have the same rational family, whatever their weights. -/
@[blueprint "master_fourier_homogeneous_input_determined"]
theorem masterFourierHomogeneousInput_determined
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (ω : AmpleRealDivisorClass C[X.over,I].blowUp) (N : ℕ) :
    letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
    letI : ModObj (T).X W[X.over,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
    let F := ComplexPoint W[X.over,I]
    let A := Polynomial ℂ
    let H := BorelCohomologyRing F ℂ
    letI : Module A H := Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda F ℂ)).toRingHom
    let M := (Fin N ×ₗ ℕ) →₀ ℕ
    let D := effectiveNumericalCurveClasses (W[X.over,I]).hom
    ∀ (b : Module.Basis (Fin N) A H) (degree : Fin N → ℕ) (w w' : ℤ)
      (p : D → M → ((Fin N × ℕ) →₀ A))
      (R R' : M → localizedRationalGiventalSpace X.over I r hr codimension g ω),
      MasterFourierHomogeneousInput X I r hr codimension g ω N b degree w p R →
      MasterFourierHomogeneousInput X I r hr codimension g ω N b degree w' p R' → R = R' := by
  letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
  haveI : IsProper (W[X.over,I]).hom := inferInstance
  intro F A H M D b degree
  let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
  let QW := lat.2.1.1
  let coord (d : D) : QW :=
    ⟨lat.1.2.1 (masterBlowupCurveEquiv X.over I d.val),
      ⟨masterBlowupCurveEquiv X.over I d.val,
        masterBlowupCurveEquiv_mem_effective X.over I d.property, rfl⟩⟩
  let pos := D → M → ((Fin N × ℕ) →₀ A)
  let rat := M → localizedRationalGiventalSpace X.over I r hr codimension g ω
  letI : ModObj (T).X W[X.over,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
  letI : Module A H := Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda F ℂ)).toRingHom
  have hcoeff : ∀ (w w' : ℤ) (p : pos) (R R' : rat),
      MasterFourierHomogeneousInput X I r hr codimension g ω N b degree w p R →
      MasterFourierHomogeneousInput X I r hr codimension g ω N b degree w' p R' →
      ∀ (d : D) (m : M),
        (localizedRationalGiventalToSeries X.over I r hr codimension g ω (R m)).coeff (coord d) =
          (localizedRationalGiventalToSeries X.over I r hr codimension g ω (R' m)).coeff
            (coord d) := by
    intro w w' p R R' hR hR'
    letI : ModObj (T).X W[X.over,I] := g.action
    letI : MulAction ℂˣ F := MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ F := complexPoint_continuousSMul W[X.over,I]
    letI : Module A H := Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda F ℂ)).toRingHom
    letI : IsProjective W[X.over,I].hom := (masterBlowupStableMapTarget X I).2.2
    letI : IsProper W[X.over,I].hom := inferInstance
    have hdR := masterFourierHomogeneousInput_dressed X I r hr codimension g ω N b degree w p R hR
    have hdR' :=
      masterFourierHomogeneousInput_dressed X I r hr codimension g ω N b degree w' p R' hR'
    obtain ⟨ω₁, B₁, cor₁, h₁, hexp₁⟩ :=
      masterFourierDressedSeries_exists X I g N b degree p _ hdR
    obtain ⟨ω₂, B₂, cor₂, h₂, hexp₂⟩ :=
      masterFourierDressedSeries_exists X I g N b degree p _ hdR'
    letI : ModObj (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))).X
        (masterEquivariantTarget X I).over := masterTargetModObj g
    letI : MulAction ℂˣ (ComplexPoint (masterEquivariantTarget X I).over) :=
      masterTargetMulAction g
    letI : ContinuousSMul ℂˣ (ComplexPoint (masterEquivariantTarget X I).over) :=
      masterTarget_continuousSMul g
    obtain ⟨hB, hcor⟩ := geometricBorelFundamentalSolutionInputs_unique
      (masterEquivariantTarget X I) (masterTarget_action_coordinates g) B₁ B₂ cor₁ cor₂ h₁ h₂
    intro d m
    have h2m := hexp₂ d m
    have hseq : ∀ i : ℤ,
        @fundamentalSolutionTangentCoefficient _ _ _ _ _ _ _ _ _ _
            (effectiveCurveAntidiagonal (masterEquivariantTarget X I).structureMap ω₂) _ B₂
            (fun a => ((Polynomial.X : A) ^ (ofLex a).2) • b (ofLex a).1)
            (fun a => decide (degree (ofLex a).1 % 2 = 1)) cor₂ b
            (fun a => decide (degree a % 2 = 1)) p d m i =
          @fundamentalSolutionTangentCoefficient _ _ _ _ _ _ _ _ _ _
            (effectiveCurveAntidiagonal (masterEquivariantTarget X I).structureMap ω₁) _ B₁
            (fun a => ((Polynomial.X : A) ^ (ofLex a).2) • b (ofLex a).1)
            (fun a => decide (degree (ofLex a).1 % 2 = 1)) cor₁ b
            (fun a => decide (degree a % 2 = 1)) p d m i := by
      intro i
      by_cases hsq : ∀ j, decide (degree (ofLex j).1 % 2 = 1) = true → m j ≤ 1
      · rw [@fundamentalSolutionTangentCoefficient_eq_sum _ _ _ _ _ _ _ _ _ _
              (effectiveCurveAntidiagonal (masterEquivariantTarget X I).structureMap ω₂) _ B₂
              (fun a => ((Polynomial.X : A) ^ (ofLex a).2) • b (ofLex a).1)
              (fun a => decide (degree (ofLex a).1 % 2 = 1)) cor₂ b
              (fun a => decide (degree a % 2 = 1)) p d m i hsq,
            @fundamentalSolutionTangentCoefficient_eq_sum _ _ _ _ _ _ _ _ _ _
              (effectiveCurveAntidiagonal (masterEquivariantTarget X I).structureMap ω₁) _ B₁
              (fun a => ((Polynomial.X : A) ^ (ofLex a).2) • b (ofLex a).1)
              (fun a => decide (degree (ofLex a).1 % 2 = 1)) cor₁ b
              (fun a => decide (degree a % 2 = 1)) p d m i hsq]
        have hanti : @Finset.HasAntidiagonal.antidiagonal _ _
              (effectiveCurveAntidiagonal (masterEquivariantTarget X I).structureMap ω₂) d =
            @Finset.HasAntidiagonal.antidiagonal _ _
              (effectiveCurveAntidiagonal (masterEquivariantTarget X I).structureMap ω₁) d :=
          congrFun (@Finset.HasAntidiagonal.congr _ _
            (effectiveCurveAntidiagonal (masterEquivariantTarget X I).structureMap ω₂)
            (effectiveCurveAntidiagonal (masterEquivariantTarget X I).structureMap ω₁)) d
        rw [hanti, ← hB, ← hcor]
      · rw [@fundamentalSolutionTangentCoefficient_eq_zero_of_not_squarefree _ _ _ _ _ _ _ _ _ _
              (effectiveCurveAntidiagonal (masterEquivariantTarget X I).structureMap ω₂) _ B₂
              (fun a => ((Polynomial.X : A) ^ (ofLex a).2) • b (ofLex a).1)
              (fun a => decide (degree (ofLex a).1 % 2 = 1)) cor₂ b
              (fun a => decide (degree a % 2 = 1)) p d m i hsq,
            @fundamentalSolutionTangentCoefficient_eq_zero_of_not_squarefree _ _ _ _ _ _ _ _ _ _
              (effectiveCurveAntidiagonal (masterEquivariantTarget X I).structureMap ω₁) _ B₁
              (fun a => ((Polynomial.X : A) ^ (ofLex a).2) • b (ofLex a).1)
              (fun a => decide (degree (ofLex a).1 % 2 = 1)) cor₁ b
              (fun a => decide (degree a % 2 = 1)) p d m i hsq]
    have hseqf : @fundamentalSolutionTangentCoefficient _ _ _ _ _ _ _ _ _ _
          (effectiveCurveAntidiagonal (masterEquivariantTarget X I).structureMap ω₂) _ B₂
          (fun a => ((Polynomial.X : A) ^ (ofLex a).2) • b (ofLex a).1)
          (fun a => decide (degree (ofLex a).1 % 2 = 1)) cor₂ b
          (fun a => decide (degree a % 2 = 1)) p d m =
        @fundamentalSolutionTangentCoefficient _ _ _ _ _ _ _ _ _ _
          (effectiveCurveAntidiagonal (masterEquivariantTarget X I).structureMap ω₁) _ B₁
          (fun a => ((Polynomial.X : A) ^ (ofLex a).2) • b (ofLex a).1)
          (fun a => decide (degree (ofLex a).1 % 2 = 1)) cor₁ b
          (fun a => decide (degree a % 2 = 1)) p d m := funext hseq
    have h2' : BorelLoopExpansionAtInfinity F ℂ
        ((localizedRationalGiventalToSeries X.over I r hr codimension g ω (R' m)).coeff
          ⟨lat.1.2.1 (masterBlowupCurveEquiv X.over I d.val),
            ⟨masterBlowupCurveEquiv X.over I d.val,
              masterBlowupCurveEquiv_mem_effective X.over I d.property, rfl⟩⟩)
        (@fundamentalSolutionTangentCoefficient _ _ _ _ _ _ _ _ _ _
          (effectiveCurveAntidiagonal (masterEquivariantTarget X I).structureMap ω₁) _ B₁
          (fun a => ((Polynomial.X : A) ^ (ofLex a).2) • b (ofLex a).1)
          (fun a => decide (degree (ofLex a).1 % 2 = 1)) cor₁ b
          (fun a => decide (degree a % 2 = 1)) p d m) := hseqf ▸ h2m
    exact borelLoopExpansionAtInfinity_eq_of_same F ℂ (hexp₁ d m) h2'
  have hcoord : ∀ ℓ : QW, ∃ d : D, coord d = ℓ := by
    intro ℓ
    letI : IsProper ((masterBlowupCentre X.over I).blowUpπ ≫
      (X.over ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2) S)).hom) :=
      masterBlowup_blowUpπ_comp_hom_isProper X.over I
    have hcoord' := equivariantCurveLattice_coordinates (K := ℂ) ℂ X.over I r hr codimension
      _ g
    have hℓ : ℓ.val ∈ (effectiveNumericalCurveClasses
        ((masterBlowupCentre X.over I).blowUpπ ≫
          (X.over ⊗ Over.mk (ProjectiveSpace.toBase (Fin 2) S)).hom)).map lat.1.2.1 := by
      rw [← hcoord'.2]
      exact ℓ.property
    obtain ⟨δ, hδ, hδeq⟩ := AddSubmonoid.mem_map.mp hℓ
    refine ⟨⟨(masterBlowupCurveEquiv X.over I).symm δ,
      masterBlowupCurveEquiv_symm_mem_effective X.over I hδ⟩, ?_⟩
    apply Subtype.ext
    show lat.1.2.1 (masterBlowupCurveEquiv X.over I
      ((masterBlowupCurveEquiv X.over I).symm δ)) = ℓ.val
    rw [AddEquiv.apply_symm_apply]
    exact hδeq
  have hdet : ∀ (w w' : ℤ) (p : pos) (R R' : rat),
      MasterFourierHomogeneousInput X I r hr codimension g ω N b degree w p R →
      MasterFourierHomogeneousInput X I r hr codimension g ω N b degree w' p R' → R = R' := by
    intro w w' p R R' hR hR'
    have hfinj : Function.Injective
        (localizedRationalGiventalToSeries X.over I r hr codimension g ω) :=
      localizedRationalGiventalToSeries_injective X.over I r hr codimension g ω
    funext m
    apply hfinj
    ext q
    obtain ⟨d, rfl⟩ := hcoord q
    exact hcoeff w w' p R R' hR hR' d m
  exact hdet

end HodgeAtoms
