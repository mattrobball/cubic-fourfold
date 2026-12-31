module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_parameter_theorem.homological_ample_energy.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_parameter_theorem.homological_ample_energy
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target.novikov

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MonObj
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

variable (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
  [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]




/-- The ample energy is nonnegative on effective classes. -/
@[blueprint "master_novikov_energy_nonneg"]
theorem masterNovikovEnergy_nonneg
    (ω : AmpleRealDivisorClass (masterEquivariantTarget X I).scheme)
    (m : ↥(projectiveEffectiveCurveHomology (masterEquivariantTarget X I).over)) :
    0 ≤ homologicalAmpleEnergy (masterEquivariantTarget X I) ω m :=
  homologicalAmpleEnergy_nonneg (masterEquivariantTarget X I) ω m

end HodgeAtoms
