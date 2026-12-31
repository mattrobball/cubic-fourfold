module

public import HodgeAtoms.Nodes.«def».iritani.master_localized_seidel_shift
import all HodgeAtoms.Nodes.«def».iritani.master_localized_seidel_shift

public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open scoped MonObj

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
local notation "L[" X ", " I "]" => LocalizedBorelLoopCohomology F[X, I] ℂ
local notation "BulkMonomial[" degree "]" =>
  (({a : Index // Even (degree a)} →₀ ℕ) × Finset {a : Index // Odd (degree a)})

/-- The underlying numerical curve class of `masterRationalInfinityLine` is the numerical image of
`masterInfinityLineClass`. -/
theorem masterRationalInfinityLine_val :
    (masterRationalInfinityLine X I r hr hcodim g).val =
      integralToNumericalCurveClass (W[X, I]).over
        (masterInfinityLineClass X I r hr hcodim g) := by
  rfl

/-- Each coefficient operator of the localized Seidel kernel is semilinear with respect to the
parameter translation by `1` (for the positive shift) or `-1` (for the inverse shift). -/
theorem masterLocalizedSeidelKernel_smul
    (degree : Index → ℕ)
    (bulk : Index → @BorelCohomologyRing F[X, I] inferInstance (masterTargetMulAction g)
      (masterTarget_continuousSMul g) ℂ inferInstance)
    (hbulk : ∀ a q, q ≠ degree a → (bulk a) q = 0)
    (inverse : Bool) :
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    ∀ (q : D[X, I]) (mb : BulkMonomial[degree])
      (c : HomogeneousParameterLocalization ℂ) (v : L[X, I]),
      masterLocalizedSeidelKernel X I r hr hcodim g degree bulk hbulk inverse q mb (c • v) =
        homogeneousParameterTranslationAlgEquiv ℂ (if inverse then -1 else 1) c •
          masterLocalizedSeidelKernel X I r hr hcodim g degree bulk hbulk inverse q mb v := by
  let := masterTargetMulAction g
  let := masterTarget_continuousSMul g
  intro q mb c v
  exact (masterLocalizedSeidelKernel_coefficients X I r hr hcodim g degree bulk hbulk
    inverse q mb).1 c v

end HodgeAtoms
