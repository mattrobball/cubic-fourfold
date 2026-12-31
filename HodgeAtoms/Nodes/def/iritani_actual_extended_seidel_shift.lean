module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.is_virtual_fundamental_class
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.fibre_cohomology_public.seidelSourceFibreMap

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MonObj
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring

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

/-- The equivariant numerical curve class of the master blowup with coordinates `(0, 0, 0, m)`. -/
def masterCocharacterClass (m : ℤ) :
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    EquivariantNumericalCurveGroup (masterEquivariantTarget X I).over :=
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  (masterCurveCoordinates X.over I r hr hcodim g).symm (MasterCurveCoordinate.mk 0 0 0 m)

/-- The actual extended Seidel shift `𝕊(θ) : M₀(W) → C₀^loc` of the master blowup, for the class
`β = (0, 0, 0, 1)`: the section-class correspondence of the Seidel space `E₋₁(W)` applied to the
source-fibre image, followed by the inverse ambient fibre transport. -/
@[blueprint "def.iritani_actual_extended_seidel_shift"]
def iritaniActualExtendedSeidelShift
    (ω : AmpleRealDivisorClass (masterEquivariantTarget X I).scheme)
    (d : {a : ℕ // 0 < a} → ℕ)
    (e : letI := masterTargetMulAction g
      letI := masterTarget_continuousSMul g
      {a : ℕ // 0 < a} →
        BorelCohomologyRing (ComplexPoint (masterEquivariantTarget X I).over) ℂ)
    (he : ∀ a q, q ≠ d a → (e a) q = 0)
    (E : (letI := masterTargetMulAction g
      SeidelVariety (masterSeidelCocharacter X I r hr hcodim g (masterCocharacterClass X I r hr hcodim g 1))
        (masterEquivariantTarget X I)) :=
      masterSeidelVariety X I r hr hcodim g (masterCocharacterClass X I r hr hcodim g 1)) :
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
  (iritaniAmbientSeidelShift X I r hr hcodim g (masterCocharacterClass X I r hr hcodim g 1)
      ω d e he (E := E)).2.comp
    (seidelSourceFibreMap (ComplexPoint (masterEquivariantTarget X I).over)
      (↥(projectiveEffectiveCurveHomology (masterEquivariantTarget X I).over))
      (homologicalNovikovDegree (masterEquivariantTarget X I))
      (homologicalAmpleEnergy (masterEquivariantTarget X I) ω) d).toAddMonoidHom

end HodgeAtoms
