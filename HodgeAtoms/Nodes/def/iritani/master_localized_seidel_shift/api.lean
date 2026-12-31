module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_localized_seidel_shift
import all HodgeAtoms.Nodes.«def».iritani.master_localized_seidel_shift

public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open scoped BigOperators MonObj

namespace HodgeAtoms

set_option quotPrecheck false

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Index" => {a : ℕ // 0 < a}

variable (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
  [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
  (r : ℕ) (hr : 2 ≤ r)
  (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
    (m : ℕ∞) = Order.coheight z ∧
    ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
  (g : degenerationGeometry X.over I
    ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)

local notation "W[" X ", " I "]" => masterEquivariantTarget X I
local notation "F[" X ", " I "]" => ComplexPoint (W[X, I]).over
local notation "D[" X ", " I "]" => effectiveNumericalCurveClasses (W[X, I]).structureMap

variable (degree : Index → ℕ)
  (bulk : Index → @BorelCohomologyRing F[X, I] inferInstance (masterTargetMulAction g)
    (masterTarget_continuousSMul g) ℂ inferInstance)
  (hbulk : ∀ a q, q ≠ degree a → (bulk a) q = 0)

local notation "BulkMonomial[" degree "]" =>
  (({a : Index // Even (degree a)} →₀ ℕ) × Finset {a : Index // Odd (degree a)})
local notation "loop[" X ", " I "]" => BorelLoopCohomologyRing F[X, I] ℂ

/-- The localized Seidel shift satisfies its section-class convolution spec. This is the
unfolding bridge for the sealed `MasterLocalizedSeidelShiftSpec`. -/
theorem masterLocalizedSeidelShift_spec (inverse : Bool)
    (ω : AmpleRealDivisorClass (W[X, I]).scheme) :
    MasterLocalizedSeidelShiftSpec X I r hr hcodim g ω degree bulk hbulk inverse
      (masterLocalizedSeidelShift X I r hr hcodim g ω degree bulk hbulk inverse) :=
  masterLocalizedSeidelShift_coefficients X I r hr hcodim g ω degree bulk hbulk inverse

/-- Each coefficient operator of the actual localized Seidel shifts sends the image of the
polynomial Borel loops into itself. -/
theorem masterLocalizedSeidelKernel_polynomial (inverse : Bool) :
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    ∀ (q : D[X, I]) (mb : BulkMonomial[degree]) (p : loop[X, I]), ∃ y : loop[X, I],
      masterLocalizedSeidelKernel X I r hr hcodim g degree bulk hbulk inverse q mb
        (borelLoopToRational F[X, I] p) = borelLoopToRational F[X, I] y := by
  intro q mb p
  obtain ⟨y, hy, -⟩ :=
    (masterLocalizedSeidelKernel_coefficients X I r hr hcodim g degree bulk hbulk inverse q mb).2 p
  exact ⟨y, hy⟩

end HodgeAtoms

