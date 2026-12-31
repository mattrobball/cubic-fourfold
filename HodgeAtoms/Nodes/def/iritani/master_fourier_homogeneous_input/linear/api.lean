module

public import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input
public import HodgeAtoms.Nodes.«def».iritani.fourier_positive_input_weight
import all HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input
import all HodgeAtoms.Nodes.«def».iritani.fourier_positive_input_weight
import HodgeAtoms.Nodes.«def».iritani.master_fourier_dressed_series.linear.api
public import HodgeAtoms.Nodes.«def».iritani.localized_rational_givental_space.api

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring (AmpleRealDivisorClass)
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj BigOperators
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "W[" X "," I "]" => masterBlowup X I

/-- Homogeneous dressed inputs of the same weight are closed under addition. -/
theorem masterFourierHomogeneousInput_add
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
    let D := effectiveNumericalCurveClasses (W[X.over,I]).hom
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    let index (d : D) : lat.2.1.1 :=
      ⟨lat.1.2.1 (masterBlowupCurveEquiv X.over I d.val),
        ⟨masterBlowupCurveEquiv X.over I d.val,
          masterBlowupCurveEquiv_mem_effective X.over I d.property, rfl⟩⟩
    ∀ (b : Module.Basis (Fin N) A H) (degree : Fin N → ℕ) (w : ℤ)
      (p p' : D → (J →₀ ℕ) → ((Fin N × ℕ) →₀ A))
      (R R' : (J →₀ ℕ) → localizedRationalGiventalSpace X.over I r hr codimension g ω),
      MasterFourierHomogeneousInput X I r hr codimension g ω N b degree w p R →
      MasterFourierHomogeneousInput X I r hr codimension g ω N b degree w p' R' →
      MasterFourierHomogeneousInput X I r hr codimension g ω N b degree w (p + p') (R + R') := by
  dsimp only
  intro b degree w p p' R R' h h'
  unfold MasterFourierHomogeneousInput FourierPositiveInputWeight at h h' ⊢
  dsimp only at h h' ⊢
  obtain ⟨hw, hd⟩ := h
  obtain ⟨hw', hd'⟩ := h'
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro d m hodd
    show p d m + p' d m = 0
    rw [hw.1 d m hodd, hw'.1 d m hodd, add_zero]
  · intro d m a z k hk
    have hcoeff : ((p + p') d m (a, z)).coeff k =
        (p d m (a, z)).coeff k + (p' d m (a, z)).coeff k := by
      simp only [Pi.add_apply, Finsupp.add_apply, Polynomial.coeff_add]
    rw [hcoeff] at hk
    by_cases hp0 : (p d m (a, z)).coeff k = 0
    · rw [hp0, zero_add] at hk
      exact hw'.2 d m a z k hk
    · exact hw.2 d m a z k hp0
  · have h := masterFourierDressedSeries_add X I g N b degree p p' _ _ hd hd'
    refine (congrArg (MasterFourierDressedSeries X I g N b degree (p + p')) ?_).mpr h
    funext d m
    exact (congrArg (fun q => TauCeti.NovikovSeries.coeff q _)
      (map_add (localizedRationalGiventalToSeries X.over I r hr codimension g ω)
        (R m) (R' m))).trans (TauCeti.NovikovSeries.coeff_add _ _ _)

/-- Homogeneous dressed inputs are stable under complex scalar multiplication. -/
theorem masterFourierHomogeneousInput_smul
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
    let D := effectiveNumericalCurveClasses (W[X.over,I]).hom
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    let index (d : D) : lat.2.1.1 :=
      ⟨lat.1.2.1 (masterBlowupCurveEquiv X.over I d.val),
        ⟨masterBlowupCurveEquiv X.over I d.val,
          masterBlowupCurveEquiv_mem_effective X.over I d.property, rfl⟩⟩
    ∀ (b : Module.Basis (Fin N) A H) (degree : Fin N → ℕ) (w : ℤ) (α : ℂ)
      (p : D → (J →₀ ℕ) → ((Fin N × ℕ) →₀ A))
      (R : (J →₀ ℕ) → localizedRationalGiventalSpace X.over I r hr codimension g ω),
      MasterFourierHomogeneousInput X I r hr codimension g ω N b degree w p R →
      MasterFourierHomogeneousInput X I r hr codimension g ω N b degree w (α • p) (fun m => α • R m) := by
  dsimp only
  intro b degree w α p R h
  unfold MasterFourierHomogeneousInput FourierPositiveInputWeight at h ⊢
  dsimp only at h ⊢
  obtain ⟨hw, hd⟩ := h
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro d m hodd
    show α • p d m = 0
    rw [hw.1 d m hodd, smul_zero]
  · intro d m a z k hk
    have hcoeff : ((α • p) d m (a, z)).coeff k = α * (p d m (a, z)).coeff k := by
      simp only [Pi.smul_apply, Finsupp.smul_apply, Polynomial.coeff_smul, smul_eq_mul]
    rw [hcoeff] at hk
    have hα : α ≠ 0 := by
      rintro rfl
      simp at hk
    exact hw.2 d m a z k (by
      intro h0
      rw [h0, mul_zero] at hk
      exact hk rfl)
  · have h := masterFourierDressedSeries_smul X I g N b degree α p _ hd
    refine (congrArg (MasterFourierDressedSeries X I g N b degree (α • p)) ?_).mpr h
    funext d m
    exact (congrArg (fun q => TauCeti.NovikovSeries.coeff q _)
      (localizedRationalGiventalToSeries_smul X.over I r hr codimension g ω α (R m))).trans
        (TauCeti.NovikovSeries.coeff_smul _ _ _)

/-- The zero pair is a homogeneous dressed input of every weight. -/
theorem masterFourierHomogeneousInput_zero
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
    let D := effectiveNumericalCurveClasses (W[X.over,I]).hom
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    let index (d : D) : lat.2.1.1 :=
      ⟨lat.1.2.1 (masterBlowupCurveEquiv X.over I d.val),
        ⟨masterBlowupCurveEquiv X.over I d.val,
          masterBlowupCurveEquiv_mem_effective X.over I d.property, rfl⟩⟩
    ∀ (b : Module.Basis (Fin N) A H) (degree : Fin N → ℕ) (w : ℤ),
      MasterFourierHomogeneousInput X I r hr codimension g ω N b degree w 0 0 := by
  dsimp only
  intro b degree w
  unfold MasterFourierHomogeneousInput FourierPositiveInputWeight
  dsimp only
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro d m _hodd
    rfl
  · intro d m a z k hk
    simp at hk
  · have h := masterFourierDressedSeries_zero X I g N ω b degree
    refine (congrArg (MasterFourierDressedSeries X I g N b degree 0) ?_).mpr h
    funext d m
    exact (congrArg (fun q => TauCeti.NovikovSeries.coeff q _)
      (map_zero (localizedRationalGiventalToSeries X.over I r hr codimension g ω))).trans
        (TauCeti.NovikovSeries.coeff_zero _)

end HodgeAtoms
