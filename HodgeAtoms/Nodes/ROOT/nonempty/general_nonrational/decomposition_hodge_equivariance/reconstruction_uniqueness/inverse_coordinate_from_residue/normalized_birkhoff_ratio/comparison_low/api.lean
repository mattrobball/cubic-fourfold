module
public import HodgeAtoms.Nodes.«def».iritani.fourier_projection_maps.values

public import HodgeAtoms.Nodes.«def».iritani.completed_fourier_projections
import all HodgeAtoms.Nodes.«def».iritani.completed_fourier_projections

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj BigOperators
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants
open HodgeAtoms.BlowupCoefficientRings
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "W[" X "," I "]" => masterBlowup X I
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)

open scoped Classical in
/-- High filtration kills all three projection values below the prescribed cut. -/
theorem completedFourierProjections_values_low
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (ω : AmpleRealDivisorClass C[X.over,I].blowUp)
    (h : DegenerationHyperplaneClasses g) (N : ℕ) :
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
    let bulk (degree : Fin N → ℕ) (a : J) : ℤ := 2 - (degree a.1 : ℤ) - 2 * (a.2 : ℤ)
    let Λ := N₁[X.over] × (Fin 3 → ℤ)
    let D := effectiveNumericalCurveClasses (W[X.over,I]).hom
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    let QW := lat.2.1.1
    let Ct := lat.2.1.2.2
    let wt := lat.1.2.2.2
    let coord (d : D) : QW :=
      ⟨lat.1.2.1 (masterBlowupCurveEquiv X.over I d.val),
        ⟨masterBlowupCurveEquiv X.over I d.val,
          masterBlowupCurveEquiv_mem_effective X.over I d.property, rfl⟩⟩
    let Xt := smoothCenterBlowupVariety X I r hr codimension
    let Z := (masterCenterNormalData X I r hr codimension).1
    let chamber (l : Λ × ℤ) := l.1 ∈ Ct ∧ l.2 = 0
    let laurent (l : Λ × ℤ) := l.1 ∈ QW
    let chamberDegree (l : Λ × ℤ) := wt l.1
    let lauDegree (l : Λ × ℤ) := wt l.1 + l.2 * (if Even (r : ℤ) then -2 else -1)
    ∀ (b : Module.Basis (Fin N) A H) (degree : Fin N → ℕ)
      (P : MasterFourierParameterSpace X I r hr codimension g (bulk degree))
      (maps : FourierProjectionMaps (masterFourierSourceFiltration X I r hr codimension g ω N b degree)
        (fourierTargetPositivePiece (ComplexPoint Xt.over) Λ J chamber chamberDegree (bulk degree))
        (fourierTargetPositivePiece (ComplexPoint X.over) Λ J laurent lauDegree (bulk degree))
        (fourierTargetPositivePiece (ComplexPoint Z.over) Λ J laurent lauDegree (bulk degree)) r),
      CompletedFourierProjections X I r hr codimension g ω h N b degree P maps →
      let G := masterFourierSourceFiltration X I r hr codimension g ω N b degree
      let energy := masterEffectiveEnergy X.over I r hr codimension g
        (masterOrdinaryCurveCoord_surjective X.over I r hr codimension _ g) ω
      let low (cut : ℕ) (m : J →₀ ℕ) := m.sum (fun _ a => a) < cut ∧ ∀ j ∈ m.support, j.2 < cut
      ∀ (e : Λ →+ ℝ), (∀ l ∈ Ct, l ≠ 0 → 0 < e l) →
        (∀ t : ℝ, {l : Λ | l ∈ Ct ∧ e l < t}.Finite) →
        ∀ w (cut : ℕ), ∃ k, ∀ v : G.1 w, v ∈ G.2.1 w k →
          (∀ l ∈ Ct, e l < cut → ∀ m, low cut m → maps.blowupValue w v (l,0) m = 0) ∧
          (∀ l : QW, energy l < cut → ∀ m, low cut m → ∀ t : ℤ,
            maps.baseValue w v (l.val,t) m = 0 ∧
            ∀ j, maps.centerValue j w v (l.val,t) m = 0) := by
  dsimp only
  intro b degree P maps hMaps e he hf w cut
  let ωcut : AmpleRealDivisorClass (W[X.over,I]).left :=
    (masterBlowup_left X.over I).symm ▸ ω
  have hcast : (masterBlowup_left X.over I ▸ ωcut : AmpleRealDivisorClass C[X.over,I].blowUp) = ω := by
    have hrec : ∀ {A B : Scheme} (e : A = B) (x : AmpleRealDivisorClass B),
        (e ▸ (e.symm ▸ x : AmpleRealDivisorClass A) : AmpleRealDivisorClass B) = x := by
      rintro A _ rfl x; rfl
    exact hrec (masterBlowup_left X.over I) ω
  obtain ⟨k,hk⟩ := hMaps.2.2.2.1 ωcut e he hf w cut
  refine ⟨k, fun v hv => ⟨?_, ?_⟩⟩
  · intro l hl he' m hm
    rw [← FourierProjectionMaps.blowup_eq_blowupValue]
    exact (hk v hv).1 l hl he' m hm
  · intro l hl m hm t
    have hlt : masterEffectiveEnergy X.over I r hr codimension g
        (masterOrdinaryCurveCoord_surjective X.over I r hr codimension _ g)
        (masterBlowup_left X.over I ▸ ωcut) l < (cut : ℝ) := by
      rw [hcast]
      exact hl
    obtain ⟨hx,hz⟩ := (hk v hv).2 l hlt m hm t
    constructor
    · rw [← FourierProjectionMaps.base_eq_baseValue]
      exact hx
    · intro j
      rw [← FourierProjectionMaps.center_eq_centerValue]
      exact hz j
end HodgeAtoms
