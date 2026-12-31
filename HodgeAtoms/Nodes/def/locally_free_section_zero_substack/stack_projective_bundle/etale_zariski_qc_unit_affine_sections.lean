module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.etale_zariski_ringed_topos_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.etale_zariski_qc_unit_geometric_affine_sections
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.etale_zariski_qc_unit_scalar_affine_sections
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.module_pullback_direct_image_unit_bijective_of_comp
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.module_pullback_comp_unit_bijective_of_factors

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Sheaf
open HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.SchemeEtaleZariski

universe u

/-- Over an affine open, the sections of the unit of the module pullback–direct
image adjunction for `etaleZariskiRingedToposMorphism` at a quasi-coherent
module are bijective. -/
@[blueprint "etale_zariski_qc_unit_affine_sections"]
theorem etaleZariskiQcUnitAffineSections (P : Scheme.{u}) (U : P.Opens)
    (hU : IsAffine U.toScheme)
    (M : SheafOfModules.{u + 1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} P).1))
    (hM : SheafOfModules.isQuasicoherent (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} P).1) M) :
    Function.Bijective
      (((Sheaf.modulePullbackDirectImageAdjunction _ _
        (etaleZariskiRingedToposMorphism P)).unit.app M).val.app
        (Opposite.op (AsSmall.equiv.functor.obj U))) := by
  refine modulePullbackDirectImageUnitBijectiveOfComp _ _
    (etaleZariskiRingedToposMorphism P) M ?_
  exact modulePullbackCompUnitBijectiveOfFactors _ _
    (etaleZariskiRingedToposMorphism P) M
    (etaleZariskiQcUnitGeometricAffineSections P U hU M hM)
    (etaleZariskiQcUnitScalarAffineSections P U hU M hM)

end HodgeAtoms.SchemeEtaleZariski
