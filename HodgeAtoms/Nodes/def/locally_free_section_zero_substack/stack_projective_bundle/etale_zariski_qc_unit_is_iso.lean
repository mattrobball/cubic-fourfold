module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.etale_zariski_ringed_topos_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.etale_zariski_qc_unit_affine_sections
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.etale_zariski_qc_unit_affine_detects_iso

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Sheaf
open HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.SchemeEtaleZariski

universe u

/-- At a quasi-coherent module on the lifted Zariski site, the unit of the module
pullback–direct image adjunction for `etaleZariskiRingedToposMorphism` is invertible. -/
@[blueprint "etale_zariski_qc_unit_is_iso"]
theorem etaleZariskiQcUnitIsIso (P : Scheme.{u})
    (M : SheafOfModules.{u + 1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} P).1))
    (hM : SheafOfModules.isQuasicoherent (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} P).1) M) :
    IsIso ((Sheaf.modulePullbackDirectImageAdjunction _ _
      (etaleZariskiRingedToposMorphism P)).unit.app M) :=
  etaleZariskiQcUnitAffineDetectsIso P M
    (fun U hU => etaleZariskiQcUnitAffineSections P U hU M hM)

end HodgeAtoms.SchemeEtaleZariski
