module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input
public import HodgeAtoms.Nodes.«def».iritani.fourier_left_bulk_coefficient
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.localizedZ
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.exists
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.exists.curve_weight
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.bulk_derivative.algebra
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.bulk_derivative.weight
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.bulk_derivative.constant_sections
import HodgeAtoms.Nodes.«def».iritani.master_fourier_dressed_series.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_dressed_series.unique
import HodgeAtoms.Nodes.«def».iritani.fourier_positive_input_weight.api
import HodgeAtoms.Nodes.«def».iritani.fourier_left_bulk_coefficient.api
import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.localizedZ.api

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj BigOperators Classical
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.BlowupCoefficientRings
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "W[" X "," I "]" => masterBlowup X I

/-- The left bulk derivative `z ∂_a` preserves homogeneous inputs of the master Fourier
construction, shifting the weight from `w` to `w + 2 - θ a`. -/
theorem masterFourierHomogeneousInput_bulk_derivative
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
    let J := Fin N ×ₗ ℕ
    let M := J →₀ ℕ
    let D := effectiveNumericalCurveClasses (W[X.over,I]).hom
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    let index (d : D) : lat.2.1.1 :=
      ⟨lat.1.2.1 (masterBlowupCurveEquiv X.over I d.val),
        ⟨masterBlowupCurveEquiv X.over I d.val,
          masterBlowupCurveEquiv_mem_effective X.over I d.property, rfl⟩⟩
    let pos := D → M → ((Fin N × ℕ) →₀ A)
    let rat := M → localizedRationalGiventalSpace X.over I r hr codimension g ω
    let slice (R : rat) (d : D) (m : M) : LocalizedBorelLoopCohomology F ℂ :=
      (localizedRationalGiventalToSeries X.over I r hr codimension g ω (R m)).coeff (index d)
    ∀ (b : Module.Basis (Fin N) A H) (degree : Fin N → ℕ),
      (∀ i k, k ≠ degree i → (b i) k = 0) →
      let θ (c : J) : ℤ := 2 - (degree c.1 : ℤ) - 2 * (c.2 : ℤ)
      ∀ (w : ℤ) (p : pos) (R : rat) (a : J),
        MasterFourierHomogeneousInput X I r hr codimension g ω N b degree w p R →
        ∃ (p' : pos) (R' : rat),
          MasterFourierHomogeneousInput X I r hr codimension g ω N b degree (w + 2 - θ a) p' R' ∧
          ∀ d m, slice R' d m =
            fourierLeftBulkCoefficient θ a m •
              (localizedZ F * slice R d (m + Finsupp.single a 1)) := by
  intro F A H J M D lat index pos rat slice b degree hdeg θ w p R a hR
  let : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
  let : IsProper (W[X.over,I]).hom := inferInstance
  let : ModObj (T).X W[X.over,I] := g.action
  let : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
  let : Module A H := Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda F ℂ)).toRingHom
  let wt (d : D) : ℤ := lat.1.2.2.2 (index d).val
  let theta (c : J) : ℤ := 2 - (degree (ofLex c).1 : ℤ) - 2 * ((ofLex c).2 : ℤ)
  have hfpw : FourierPositiveInputWeight wt theta degree w p :=
    masterFourierHomogeneousInput_fpw X I r hr codimension g ω N b degree w p R hR
  have hdressed : MasterFourierDressedSeries X I g N b degree p (slice R) :=
    masterFourierHomogeneousInput_dressed X I r hr codimension g ω N b degree w p R hR
  obtain ⟨ωW, B, cor, hgeo, hexp⟩ :=
    masterFourierDressedSeries_exists X I g N b degree p (slice R) hdressed
  let instAnti : Finset.HasAntidiagonal
      (effectiveNumericalCurveClasses (masterEquivariantTarget X I).structureMap) :=
    effectiveCurveAntidiagonal (masterEquivariantTarget X I).structureMap ωW
  let : Finset.HasAntidiagonal D := instAnti
  obtain ⟨q, hq_loop, hq_wt, hq_qde⟩ :=
    masterConstantSections_bulk_qde X I g ωW N b degree hdeg B cor hgeo a
  have hwt_eq : ∀ d : D, wt d = novikovCurveDegree (masterEquivariantTarget X I) d := fun d =>
    masterCurveCoordinate_degree_eq X I r hr codimension g d
  have hwt_add : ∀ x y : D, wt (x + y) = wt x + wt y := by
    intro x y
    rw [hwt_eq, hwt_eq, hwt_eq]
    exact (novikovCurveDegree (masterEquivariantTarget X I)).map_add x y
  have hq_wt' : ∀ i : Fin N, FourierPositiveInputWeight wt theta degree (degree i + 2 - theta a) (q i) := by
    intro i
    have hfn : wt = novikovCurveDegree (masterEquivariantTarget X I) := funext hwt_eq
    rw [hfn]
    exact hq_wt i
  let p' : pos := @bulkDerivativeInput ℂ D J (Fin N) _ _ _ _ instAnti _ theta a q p
  have hp'_wt : FourierPositiveInputWeight wt theta degree (w + 2 - theta a) p' :=
    @fourierPositiveInputWeight_bulkDerivativeInput D (Fin N) J _ _ instAnti _ wt hwt_add theta degree a q hq_wt' w p hfpw
  obtain ⟨R', hR'⟩ :=
    exists_masterFourierHomogeneousInput X I r hr codimension g ω N b degree hdeg
      (w + 2 - theta a) p' hp'_wt
  have hR'_dressed : MasterFourierDressedSeries X I g N b degree p' (slice R') :=
    masterFourierHomogeneousInput_dressed X I r hr codimension g ω N b degree (w + 2 - theta a)
      p' R' hR'
  let fDeriv : D → M → LocalizedBorelLoopCohomology F ℂ := fun d m =>
    fourierLeftBulkCoefficient theta a m • (localizedZ F * slice R d (m + Finsupp.single a 1))
  have hfl_eq : ∀ m : M,
      fourierLeftBulkCoefficient (fun c => if Odd (theta c) then (1 : ℤ) else 0) a m =
        fourierLeftBulkCoefficient theta a m := by
    intro m
    rw [fourierLeftBulkCoefficient_def, fourierLeftBulkCoefficient_def]
    have hodd0 : ∀ c, Odd (if Odd (theta c) then (1 : ℤ) else 0) ↔ Odd (theta c) := by
      intro c; by_cases hc : Odd (theta c) <;> simp [hc]
    have hex : (∃ i, Odd (if Odd (theta i) then (1 : ℤ) else 0) ∧ 1 < m i + Finsupp.single a 1 i) ↔
        (∃ i, Odd (theta i) ∧ 1 < m i + Finsupp.single a 1 i) :=
      exists_congr fun i => and_congr_left' (hodd0 i)
    by_cases h : ∃ i, Odd (theta i) ∧ 1 < m i + Finsupp.single a 1 i
    · rw [ite_eq_left (hex.mpr h), ite_eq_left h]
    · rw [ite_eq_right (fun hh => h (hex.mp hh)), ite_eq_right h]
      congr 2
      by_cases ha : Odd (theta a)
      · rw [ite_eq_left ((hodd0 a).mpr ha), ite_eq_left ha]
        apply Finsupp.sum_congr; intro i _
        by_cases hi : Odd (theta i)
        · simp [hi]
        · simp [hi]
      · have ha' : ¬ Odd (if Odd (theta a) then (1 : ℤ) else 0) := fun hh => ha ((hodd0 a).mp hh)
        rw [ite_eq_right ha', ite_eq_right ha]
  have hoddθ : ∀ j : J, decide (degree (ofLex j).1 % 2 = 1) = decide (Odd (theta j)) := by
    intro j
    have hiff : degree (ofLex j).1 % 2 = 1 ↔ Odd (theta j) := by
      rw [← Nat.odd_iff, ← Int.odd_natCast (degree (ofLex j).1)]
      change Odd (degree (ofLex j).1 : ℤ) ↔
        Odd (2 - (degree (ofLex j).1 : ℤ) - 2 * ((ofLex j).2 : ℤ))
      constructor
      · rintro ⟨t, ht⟩; exact ⟨-t - (ofLex j).2, by omega⟩
      · rintro ⟨t, ht⟩; exact ⟨-t - (ofLex j).2, by omega⟩
    by_cases h : degree (ofLex j).1 % 2 = 1
    · simp [h, hiff.mp h]
    · have h' : ¬ Odd (theta j) := fun hh => h (hiff.mpr hh)
      simp [h, h']
  have hqde_step : ∀ (d : D) (m : M) (t : ℤ),
      fourierLeftBulkCoefficient theta a m •
        @fundamentalSolutionTangentCoefficient A H D J (Fin N) _ _ _ _ _ instAnti _
          B (fun c => ((Polynomial.X : A) ^ (ofLex c).2) • b (ofLex c).1)
          (fun c => decide (degree (ofLex c).1 % 2 = 1)) cor b
          (fun c => decide (degree c % 2 = 1)) p d (m + Finsupp.single a 1) (t - 1) =
        @fundamentalSolutionTangentCoefficient A H D J (Fin N) _ _ _ _ _ instAnti _
          B (fun c => ((Polynomial.X : A) ^ (ofLex c).2) • b (ofLex c).1)
          (fun c => decide (degree (ofLex c).1 % 2 = 1)) cor b
          (fun c => decide (degree c % 2 = 1)) p' d m t := by
    intro d m t
    rw [← hfl_eq m, ← Int.cast_smul_eq_zsmul A]
    exact @fundamentalSolutionTangentCoefficient_bulk_derivative_of_qde ℂ H D J (Fin N)
      _ _ _ _ _ _ instAnti _
      B (fun c => ((Polynomial.X : A) ^ (ofLex c).2) • b (ofLex c).1)
      (fun c => decide (degree (ofLex c).1 % 2 = 1)) cor b
      (fun c => decide (degree c % 2 = 1)) theta hoddθ a q hq_loop
      hq_qde p d m t
  have hfDeriv_dressed : MasterFourierDressedSeries X I g N b degree p' fDeriv := by
    refine masterFourierDressedSeries_mk X I g N b degree p' fDeriv ωW B cor hgeo ?_
    intro d m
    have h2 := borelLoopExpansionAtInfinity_z_mul F ℂ (hexp d (m + Finsupp.single a 1))
    rw [← localizedZ_def] at h2
    have h3 := borelLoopExpansionAtInfinity_zsmul F ℂ (fourierLeftBulkCoefficient theta a m) h2
    exact (congrArg (BorelLoopExpansionAtInfinity F ℂ (fDeriv d m)) (funext (hqde_step d m))).mp h3
  have hEq := masterFourierDressedSeries_unique X I g N b degree p' (slice R') fDeriv
    hR'_dressed hfDeriv_dressed
  refine ⟨p', R', hR', fun d m => ?_⟩
  exact congrFun (congrFun hEq d) m

end HodgeAtoms
