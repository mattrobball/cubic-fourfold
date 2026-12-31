module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_localized_seidel_shift.coefficient.api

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

local notation "L[" X ", " I "]" => LocalizedBorelLoopCohomology F[X, I] ℂ
local notation "BulkMonomial[" degree "]" =>
  (({a : Index // Even (degree a)} →₀ ℕ) × Finset {a : Index // Odd (degree a)})

/-- The master kernel family exists uniquely for any integer translation and
any ordinary normalization class. -/
theorem masterLocalizedSeidelKernel_existsUnique_with_shift
    (degree : Index → ℕ)
    (bulk : Index → @BorelCohomologyRing F[X, I] inferInstance (masterTargetMulAction g)
      (masterTarget_continuousSMul g) ℂ inferInstance)
    (hbulk : ∀ a q, q ≠ degree a → (bulk a) q = 0)
    (b : ℤ) (inverse : Bool) (z : D[X, I]) :
    letI := masterTargetModObj g
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    let β := masterCocharacterClass X I r hr hcodim g b
    let ordinary (t : D[X, I]) : EquivariantNumericalCurveGroup W[X, I].over :=
      (masterCurveCoordinates X.over I r hr hcodim g).symm
      ((MasterCurveCoordinate.finAddEquiv _).symm
        (masterEffectiveOrdinaryCoordinate X I r hr hcodim g t).val)
    let shift := if inverse then ordinary z else 0
    let k := masterSeidelCocharacter X I r hr hcodim g β
    ∃! K : D[X, I] → BulkMonomial[degree] → (L[X, I] →ₗ[ℂ] L[X, I]),
      ∀ (q : D[X, I]) (mb : BulkMonomial[degree]),
      (∀ (c : HomogeneousParameterLocalization ℂ) v,
        K q mb (c • v) = homogeneousParameterTranslationAlgEquiv ℂ b c • K q mb v) ∧
      ∀ p, ∃ y, K q mb (borelLoopToRational F[X, I] p) = borelLoopToRational F[X, I] y ∧
        ∀ a : SeidelFibreCohomology k F[X, I],
          seidelFibrePairing k W[X, I] (masterTarget_action_coordinates g)
            (seidelTransport k F[X, I] (seidelFibreFromLoop 0 F[X, I] y)) a =
          @seidelSectionCoefficient k W[X, I] (masterTargetMulAction g) (masterTarget_continuousSMul g)
            (masterSeidelVariety X I r hr hcodim g β) bulk
            (fun j => decide (degree j % 2 = 1)) (-β + ordinary q - shift)
            (bulkIndexExponent mb) (seidelFibreFromLoop 0 F[X, I] p) a := by
  let := masterTargetModObj g
  let := masterTargetMulAction g
  let := masterTarget_continuousSMul g
  intro β ordinary shift k
  have h := masterLocalizedSeidelCoefficient_existsUnique X I r hr hcodim g
    degree bulk hbulk b inverse z
  refine ⟨fun q m => (h q m).exists.choose, fun q m => (h q m).exists.choose_spec, ?_⟩
  intro K hK
  funext q m
  exact (h q m).unique (hK q m) (h q m).exists.choose_spec

end HodgeAtoms
