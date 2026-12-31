module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration
import HodgeAtoms.Nodes.«def».iritani.fourier_degreewise_adic_tower.api
import Mathlib.Tactic.Ring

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
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I

local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)

/-- The weight-`w` piece of the master Fourier source is spanned by the words with offset `j y` and
shift `-j` of the homogeneous inputs of weight `w - 2 (r - 1) j`. -/
@[blueprint "master_fourier_source_filtration_carrier_words"]
theorem mem_masterFourierSourceFiltration_carrier (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z)) (g : degenerationGeometry X.over I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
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
    let L := masterOrdinaryCoordinateSubgroup N₁[X.over]
    let y : L := ⟨(0, ![0,1,0]), rfl⟩
    ∀ (b : Module.Basis (Fin N) A H) (degree : Fin N → ℕ) (w : ℤ)
      (v : L → (J →₀ ℕ) → LocalizedBorelLoopCohomology F ℂ),
      v ∈ (masterFourierSourceFiltration X I r hr codimension g ω N b degree).1 w ↔
        v ∈ Submodule.span ℂ {x | ∃ (j : ℕ) (R : _), (∃ p,
          MasterFourierHomogeneousInput X I r hr codimension g ω N b degree
            (w - 2 * ((r : ℤ) - 1) * (j : ℤ)) p R) ∧
          x = masterShiftedFourierWord X I r hr codimension g ω (j • y) (-(j : ℤ)) R} := by
  intro F A H J L y b degree w v
  refine (mem_fourierDegreewiseAdicTower_carrier (k := ℂ) _ w v).trans ?_
  have hset : {x | ∃ j : ℕ, x ∈ {v | ∃ p R,
        MasterFourierHomogeneousInput X I r hr codimension g ω N b degree
          (w - 2 * ((0 : ℕ) : ℤ) - 2 * ((r : ℤ) - 1) * (j : ℤ)) p R ∧
        v = masterShiftedFourierWord X I r hr codimension g ω (j • y)
          (((0 : ℕ) : ℤ) - (j : ℤ)) R}} =
      {x | ∃ (j : ℕ) (R : _), (∃ p,
          MasterFourierHomogeneousInput X I r hr codimension g ω N b degree
            (w - 2 * ((r : ℤ) - 1) * (j : ℤ)) p R) ∧
          x = masterShiftedFourierWord X I r hr codimension g ω (j • y) (-(j : ℤ)) R} := by
    have h1 (j : ℕ) : w - 2 * ((0 : ℕ) : ℤ) - 2 * ((r : ℤ) - 1) * (j : ℤ) =
        w - 2 * ((r : ℤ) - 1) * (j : ℤ) := by push_cast; ring
    have h2 (j : ℕ) : ((0 : ℕ) : ℤ) - (j : ℤ) = -(j : ℤ) := by push_cast; ring
    ext x
    constructor
    · rintro ⟨j, p, R, h, hx⟩
      rw [h1] at h
      rw [h2] at hx
      exact ⟨j, R, ⟨p, h⟩, hx⟩
    · rintro ⟨j, R, ⟨p, h⟩, hx⟩
      refine ⟨j, p, R, ?_, ?_⟩
      · rw [h1]
        exact h
      · rw [h2]
        exact hx
  exact iff_of_eq (congrArg (fun s => v ∈ Submodule.span ℂ s) hset)

end HodgeAtoms
