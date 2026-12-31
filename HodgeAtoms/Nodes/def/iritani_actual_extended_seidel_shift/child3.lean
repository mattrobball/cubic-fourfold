module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3.coordinates
import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3.coordinates.api
import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3.of_support
import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3.degree_of_difference
import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3.support_of_finite_origins
import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3.section_finite
import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3.degree_difference
import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3.finite_origins

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MonObj
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.blowup_curve_coordinate_homomorphism

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)

variable (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
  [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)] (r : ℕ) (hr : 2 ≤ r)
  (hcodim : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
    ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
  (g : degenerationGeometry X.over I
    ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)

/-- The Seidel variety `E_k(W)` of an equivariant curve class of the master blowup, `k = -β̄`. -/
def masterSeidelVariety
    (β : letI := masterTargetMulAction g
      letI := masterTarget_continuousSMul g
      EquivariantNumericalCurveGroup (masterEquivariantTarget X I).over) :
    letI := masterTargetMulAction g
    SeidelVariety (masterSeidelCocharacter X I r hr hcodim g β) (masterEquivariantTarget X I) :=
  letI := masterTargetModObj g
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  seidelVarietyOf _ _ (masterTarget_action_coordinates g)

/-- The untransported section-class correspondence of an equivariant curve class of the master
blowup exists and is unique. -/
@[blueprint "master_seidel_correspondence_exists_unique"]
theorem masterSeidelCorrespondence_existsUnique
    (β : letI := masterTargetMulAction g
      letI := masterTarget_continuousSMul g
      EquivariantNumericalCurveGroup (masterEquivariantTarget X I).over)
    (E : letI := masterTargetMulAction g
      SeidelVariety (masterSeidelCocharacter X I r hr hcodim g β)
        (masterEquivariantTarget X I))
    (ω : AmpleRealDivisorClass (masterEquivariantTarget X I).scheme)
    (d : {a : ℕ // 0 < a} → ℕ)
    (e : letI := masterTargetMulAction g
      letI := masterTarget_continuousSMul g
      {a : ℕ // 0 < a} →
        BorelCohomologyRing (ComplexPoint (masterEquivariantTarget X I).over) ℂ)
    (_he : ∀ a q, q ≠ d a → (e a) q = 0) :
    letI := masterTargetModObj g
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    ∃! F, IsSeidelCorrespondence (masterTarget_action_coordinates g)
      E d e (homologicalNovikovDegree (masterEquivariantTarget X I))
      (homologicalAmpleEnergy (masterEquivariantTarget X I) ω) (masterNovikovEnergy_nonneg X I ω)
      (masterOrdinaryCurveClass X I g)
      (masterOrdinaryCurveClass_eq_ordinaryEquivariantCurveClass X I g)
      β (masterCocharacterHom X I r hr hcodim g)
      (masterCocharacterHom_cast_eq X I r hr hcodim g)
      (by rw [masterCocharacterHom_apply X I r hr hcodim g β]
          exact masterSeidelCocharacter_eq X I r hr hcodim g β) F := by
  obtain ⟨B, hB, hsec⟩ := masterSeidel_finite_origins X I r hr hcodim g β E
  exact masterSeidelCorrespondence_existsUnique_of_support X I r hr hcodim g β E ω d e _he
    (masterSeidel_section_finite X I r hr hcodim g β E)
    (masterSeidel_degree_of_difference X I r hr hcodim g β E
      (masterSeidel_degree_difference X I r hr hcodim g β E))
    (masterSeidel_support_of_finite_origins X I r hr hcodim g β E B hB hsec)

/-- The section-class correspondence `S̃^β(θ)` of the master blowup, from the completed module of
the fibre over `[1,0]` to the localized completed module of the fibre over `[0,1]`. -/
@[blueprint "master_seidel_correspondence"]
def masterSeidelCorrespondence
    (β : letI := masterTargetMulAction g
      letI := masterTarget_continuousSMul g
      EquivariantNumericalCurveGroup (masterEquivariantTarget X I).over)
    (E : letI := masterTargetMulAction g
      SeidelVariety (masterSeidelCocharacter X I r hr hcodim g β)
        (masterEquivariantTarget X I))
    (ω : AmpleRealDivisorClass (masterEquivariantTarget X I).scheme)
    (d : {a : ℕ // 0 < a} → ℕ)
    (e : letI := masterTargetMulAction g
      letI := masterTarget_continuousSMul g
      {a : ℕ // 0 < a} →
        BorelCohomologyRing (ComplexPoint (masterEquivariantTarget X I).over) ℂ)
    (he : ∀ a q, q ≠ d a → (e a) q = 0) :
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    seidelFibreCompletion 0 (ComplexPoint (masterEquivariantTarget X I).over)
        (↥(projectiveEffectiveCurveHomology (masterEquivariantTarget X I).over))
        (homologicalNovikovDegree (masterEquivariantTarget X I))
        (homologicalAmpleEnergy (masterEquivariantTarget X I) ω) d →+
      seidelFibreLocalization (masterSeidelCocharacter X I r hr hcodim g β)
        (ComplexPoint (masterEquivariantTarget X I).over)
        (↥(projectiveEffectiveCurveHomology (masterEquivariantTarget X I).over))
        (homologicalNovikovDegree (masterEquivariantTarget X I))
        (homologicalAmpleEnergy (masterEquivariantTarget X I) ω) d (masterNovikovEnergy_nonneg X I ω) :=
  (masterSeidelCorrespondence_existsUnique X I r hr hcodim g β E ω d e he).choose

/-- The section-class correspondence `S̃^β(θ)` and the ambient shift
`S_amb^β(θ) = (Φ_k^amb)⁻¹ ∘ S̃^β(θ)` of an equivariant curve class of the master blowup. -/
@[blueprint "def.iritani_actual_extended_seidel_shift.child3"]
def iritaniAmbientSeidelShift
    (β : letI := masterTargetMulAction g
      letI := masterTarget_continuousSMul g
      EquivariantNumericalCurveGroup (masterEquivariantTarget X I).over)
    (ω : AmpleRealDivisorClass (masterEquivariantTarget X I).scheme)
    (d : {a : ℕ // 0 < a} → ℕ)
    (e : letI := masterTargetMulAction g
      letI := masterTarget_continuousSMul g
      {a : ℕ // 0 < a} →
        BorelCohomologyRing (ComplexPoint (masterEquivariantTarget X I).over) ℂ)
    (he : ∀ a q, q ≠ d a → (e a) q = 0)
    (E : (letI := masterTargetMulAction g
      SeidelVariety (masterSeidelCocharacter X I r hr hcodim g β)
        (masterEquivariantTarget X I)) :=
      masterSeidelVariety X I r hr hcodim g β) :=
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  let shift := masterSeidelCorrespondence X I r hr hcodim g β E ω d e he
  (shift, (seidelAmbientInverseTransport (masterSeidelCocharacter X I r hr hcodim g β)
    (ComplexPoint (masterEquivariantTarget X I).over)
    (↥(projectiveEffectiveCurveHomology (masterEquivariantTarget X I).over))
    (homologicalNovikovDegree (masterEquivariantTarget X I)) (homologicalAmpleEnergy (masterEquivariantTarget X I) ω)
    (masterNovikovEnergy_nonneg X I ω) d).toAddMonoidHom.comp shift)

end HodgeAtoms
