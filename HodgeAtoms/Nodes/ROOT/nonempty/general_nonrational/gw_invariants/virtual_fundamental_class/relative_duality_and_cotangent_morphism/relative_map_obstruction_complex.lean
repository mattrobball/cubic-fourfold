module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.scheme_line_projection_formula_public.smallSheafModuleDerivedCategory_dm_derived_base_change_compa
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_sheaf_monoidal_closed_public.derivedSheafMonoidalClosed
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules

@[expose] public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory MonoidalCategory
open TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

universe u

attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local instance] derived_monoidal_structure

local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Der[" X "]" => DerivedCategory (DifferentialStackModules X)

/-- Dual of the derived direct image of the pulled-back tangent coefficient. -/
@[blueprint "relative_map_obstruction_complex"]
def relativeMapObstructionComplex
    {Y U M : StackInGroupoids.{u}} (F : StackInGroupoids.Hom U Y)
    (π : StackInGroupoids.Hom U M)
    (hY : IsDeligneMumford Y) (hU : IsDeligneMumford U) (hM : IsDeligneMumford M)
    (Ω : DifferentialStackModules Y) : Der[M] :=
  letI := (derivedSheafMonoidalClosed (Ret[Y])).some
  letI := (derivedSheafMonoidalClosed (Ret[M])).some
  let Ω₀ := (DerivedCategory.singleFunctor (DifferentialStackModules Y) 0).obj Ω
  let V := (dmStackDerivedPullback F hY hU).obj ((ihom Ω₀).obj (𝟙_ Der[Y]))
  let R := unboundedTotalDirectImage (inducedEtaleRingedToposMorphism π hM hU)
  (ihom (R.obj V)).obj (𝟙_ Der[M])

end HodgeAtoms.Stack
