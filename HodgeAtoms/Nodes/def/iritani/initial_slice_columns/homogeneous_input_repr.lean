module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_frame
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.exists
public import HodgeAtoms.Nodes.«def».iritani.fourier_positive_input_weight.api
public import HodgeAtoms.Nodes.«def».iritani.initial_slice_columns.positive_input_weight_repr

public noncomputable section

open AlgebraicGeometry CategoryTheory
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj DirectSum
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring (AmpleRealDivisorClass)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open scoped Classical

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Torus" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "W[" X "," I "]" => masterBlowup X I

/-- Every class concentrated in degree `d` dresses to a homogeneous master Fourier input:
the input fourierInputOfReprHomogeneous b v has positive input weight at the zero curve
class (by the homogeneity of the frame basis), and the existence lemma dresses it. -/
theorem exists_masterFourierHomogeneousInput_of_repr
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (ampleW : AmpleRealDivisorClass C[X.over, I].blowUp)
    {N : ℕ} (frame : MasterEquivariantFrame X I g N) :
    letI : IsProjective (W[X.over, I]).hom := (masterBlowupStableMapTarget X I).2.2
    letI : ModObj (Torus).X W[X.over, I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (Torus).X) (ComplexPoint W[X.over, I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X.over, I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over, I]) :=
      complexPoint_continuousSMul W[X.over, I]
    let F := ComplexPoint W[X.over, I]
    let H := BorelCohomologyRing F ℂ
    letI : Module (Polynomial ℂ) H :=
      Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda F ℂ)).toRingHom
    let b := frame.basis
    let degree := frame.degree
    ∀ (d : ℕ) (v : ↥(borelCohomology (ModuleCat.of ℂ ℂ) F d)),
      ∃ R : (Fin N ×ₗ ℕ →₀ ℕ) → localizedRationalGiventalSpace X.over I r hr codimension g ampleW,
        MasterFourierHomogeneousInput X I r hr codimension g ampleW N b degree
          (d : ℤ) (fourierInputOfReprHomogeneous b v) R := by
  classical
  letI : IsProjective (W[X.over, I]).hom := (masterBlowupStableMapTarget X I).2.2
  letI : ModObj (Torus).X W[X.over, I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (Torus).X) (ComplexPoint W[X.over, I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X.over, I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over, I]) :=
    complexPoint_continuousSMul W[X.over, I]
  let F := ComplexPoint W[X.over, I]
  let H := BorelCohomologyRing F ℂ
  letI : Module (Polynomial ℂ) H :=
    Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda F ℂ)).toRingHom
  let J := Fin N ×ₗ ℕ
  let D := effectiveNumericalCurveClasses (W[X.over, I]).hom
  let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
  let curve (d : D) : ℤ := lat.1.2.2.2 (lat.1.2.1 (masterBlowupCurveEquiv X.over I d.val))
  have hcurve0 : curve 0 = 0 := by
    show lat.1.2.2.2 (lat.1.2.1 (masterBlowupCurveEquiv X.over I (0 : D).val)) = 0
    rw [show (0 : D).val = 0 from rfl, map_zero, map_zero, map_zero]
  have hcompHom : ∀ (p : Polynomial ℂ) (y : BorelCohomologyRing F ℂ),
      p • y = Polynomial.aeval (R := ℂ) (borelLambda F ℂ) p * y := fun _ _ => rfl
  exact fun d v => by
    obtain ⟨R, hRinput⟩ :=
      exists_masterFourierHomogeneousInput X I r hr codimension g ampleW N
        frame.basis frame.degree frame.homogeneous (d : ℤ) _
        (fourierPositiveInputWeight_mapDomain_repr frame.basis frame.degree
          frame.homogeneous hcompHom curve hcurve0
          (fun (a : J) => 2 - (frame.degree a.1 : ℤ) - 2 * (a.2 : ℤ)) v)
    exact ⟨R, hRinput⟩

end HodgeAtoms
