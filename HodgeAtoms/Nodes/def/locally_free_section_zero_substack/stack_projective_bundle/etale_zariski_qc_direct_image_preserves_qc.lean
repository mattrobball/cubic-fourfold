module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.etale_zariski_ringed_topos_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.etale_zariski_direct_image_cartesian_affine_opens
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.zariski_lifted_qc_of_cartesian_affine_opens

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Sheaf
open HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.SchemeEtaleZariski

universe u

/-- Direct image along `etaleZariskiRingedToposMorphism` sends a quasi-coherent
module on the small étale site to a quasi-coherent module on the lifted Zariski site. -/
@[blueprint "etale_zariski_qc_direct_image_preserves_qc"]
theorem etaleZariskiQcDirectImagePreservesQc (P : Scheme.{u})
    (E : SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing (schemeStack P).toSchPseudofunctor)))
    (hE : SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing (schemeStack P).toSchPseudofunctor)) E) :
    SheafOfModules.isQuasicoherent
      (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} P).1)
      ((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism P)).obj E) := by
  exact zariskiLiftedQcOfCartesianAffineOpens P _
    (etaleZariskiDirectImageCartesianAffineOpens P E hE)

end HodgeAtoms.SchemeEtaleZariski
