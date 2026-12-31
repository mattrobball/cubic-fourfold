module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_parameter_theorem.integral_to_numerical_curve_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_curve_coordinate_injective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_fiber_classes_in_qw
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.is_virtual_fundamental_class

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MonObj
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

variable (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
  [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)] (r : ℕ) (hr : 2 ≤ r)
  (hcodim : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
    ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
  (g : degenerationGeometry X.over I
    ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)

/-- The class of a projective line over a point of `X` outside the center is effective on the master
blowup and has coordinates `(0, 1, 0, 0)`. -/
@[blueprint "master_infinity_line_class_exists"]
theorem masterInfinityLineClass_exists :
    letI : IsProper (masterBlowup X.over I).hom :=
      show IsProper (masterEquivariantTarget X I).structureMap from inferInstance
    ∃ δ : ↥(projectiveEffectiveCurveHomology (masterEquivariantTarget X I).over),
      (equivariantCurveLattice ℂ X.over I r hr hcodim _ g).1.2.1
        (masterBlowupCurveEquiv X.over I
          (integralToNumericalCurveClass (masterEquivariantTarget X I).over δ)) =
          (0, ![1, 0, 0]) := by
  let : IsProper (masterBlowup X.over I).hom :=
    show IsProper (masterEquivariantTarget X I).structureMap from inferInstance
  have h := BlowupCoefficientRings.blowupFiberClasses_mem_qW (K := ℂ) ℂ X.over I r hr hcodim _ g
  obtain ⟨δ, hδ, hcoord⟩ := AddSubmonoid.add_mem _ h.1 h.2
  obtain ⟨β, hβ⟩ := integralToNumericalCurveClass_surjective
    (masterEquivariantTarget X I).over ((masterBlowupCurveEquiv X.over I).symm δ)
    (masterBlowupCurveEquiv_symm_mem_effective X.over I hδ)
  refine ⟨β, ?_⟩
  rw [hβ, AddEquiv.apply_symm_apply]
  refine hcoord.trans (Prod.ext (add_zero 0) ?_)
  funext i
  fin_cases i <;> rfl

/-- A chosen effective integral homology curve class of the master blowup with
coordinates `(0, 1, 0, 0)`, supplied by `masterInfinityLineClass_exists`. -/
noncomputable def masterInfinityLineClass :
    ↥(projectiveEffectiveCurveHomology (masterEquivariantTarget X I).over) :=
  (masterInfinityLineClass_exists X I r hr hcodim g).choose

/-- The correspondence `B₋(θ) : M₀(W) → C₀^loc` of the master blowup, for the class
`β' = (0, 0, 0, -1)`: the section-class correspondence of the Seidel space `E₊₁(W)` applied to the
source-fibre image, followed by the inverse ambient fibre transport and by multiplication with the
Novikov monomial `x = (0, 1, 0, 0)`. -/
@[blueprint "def.iritani_actual_inverse_seidel_shift"]
def iritaniActualInverseSeidelShift
    (ω : AmpleRealDivisorClass (masterEquivariantTarget X I).scheme)
    (d : {a : ℕ // 0 < a} → ℕ)
    (e : letI := masterTargetMulAction g
      letI := masterTarget_continuousSMul g
      {a : ℕ // 0 < a} →
        BorelCohomologyRing (ComplexPoint (masterEquivariantTarget X I).over) ℂ)
    (he : ∀ a q, q ≠ d a → (e a) q = 0)
    (E : (letI := masterTargetMulAction g
      SeidelVariety (masterSeidelCocharacter X I r hr hcodim g (masterCocharacterClass X I r hr hcodim g (-1)))
        (masterEquivariantTarget X I)) :=
      masterSeidelVariety X I r hr hcodim g (masterCocharacterClass X I r hr hcodim g (-1))) :
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    let F := ComplexPoint (masterEquivariantTarget X I).over
    gradedNovikovBulkCompletion ℂ (BorelLoopCohomologyRing F ℂ) (borelLoopIntegerGrading F)
        (↥(projectiveEffectiveCurveHomology (masterEquivariantTarget X I).over))
        (homologicalNovikovDegree (masterEquivariantTarget X I))
        (homologicalAmpleEnergy (masterEquivariantTarget X I) ω) d →+
      seidelFibreLocalization 0 F
        (↥(projectiveEffectiveCurveHomology (masterEquivariantTarget X I).over))
        (homologicalNovikovDegree (masterEquivariantTarget X I)) (homologicalAmpleEnergy (masterEquivariantTarget X I) ω) d
        (masterNovikovEnergy_nonneg X I ω) :=
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  (DistribSMul.toAddMonoidHom _
      (AddMonoidAlgebra.single (masterInfinityLineClass X I r hr hcodim g) (1 : ℂ))).comp
    ((iritaniAmbientSeidelShift X I r hr hcodim g (masterCocharacterClass X I r hr hcodim g (-1))
        ω d e he (E := E)).2.comp
      (seidelSourceFibreMap (ComplexPoint (masterEquivariantTarget X I).over)
        (↥(projectiveEffectiveCurveHomology (masterEquivariantTarget X I).over))
        (homologicalNovikovDegree (masterEquivariantTarget X I))
        (homologicalAmpleEnergy (masterEquivariantTarget X I) ω) d).toAddMonoidHom)

end HodgeAtoms
