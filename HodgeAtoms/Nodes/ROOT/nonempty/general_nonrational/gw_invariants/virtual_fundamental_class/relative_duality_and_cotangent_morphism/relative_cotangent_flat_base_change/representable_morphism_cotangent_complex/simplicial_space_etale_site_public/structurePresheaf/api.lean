module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_site_public.structurePresheaf
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_site_public.structurePresheaf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_site_public.source.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.comm_ring_universe_lift.api
public noncomputable section
open CategoryTheory Opposite TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
namespace HodgeAtoms.Stack.SimplicialSpaceEtaleSite
universe u v w
/-- The structure presheaf pulls functions back along the chart map. -/
theorem structurePresheaf_map_apply {C : Type v} [Category.{w} C] (X : Cᵒᵖ ⥤ AlgSpace.{u})
    {U V : SimplicialSpaceEtaleSite X} (f : U ⟶ V) (s : globalFunctions V.obj.left.obj) :
    ((structurePresheaf X).map f.op).hom s = globalFunctionsMap f.hom.left.hom s := by
  change globalFunctionsMap ((source (X := X)).map f).hom s = _
  exact congrArg (fun m => globalFunctionsMap m s)
    (source_map_hom (X := X) (P := @IsEtaleSpaceHom) f)

/-- The universe-lifted structure presheaf pulls back lifted functions along the chart map. -/
theorem structurePresheaf_lift_map_apply {C : Type v} [Category.{w} C] (X : Cᵒᵖ ⥤ AlgSpace.{u})
    {U V : SimplicialSpaceEtaleSite X} (f : U ⟶ V) (s : globalFunctions V.obj.left.obj) :
    ((structurePresheaf X ⋙ commRingUniverseLift.{0, u + 1}).map f.op).hom (ULift.up s) =
      ULift.up (globalFunctionsMap f.hom.left.hom s) := by
  change (commRingUniverseLift.{0, u + 1}.map ((structurePresheaf X).map f.op)).hom (ULift.up s) = _
  exact (commRingUniverseLift_map_up ((structurePresheaf X).map f.op) s).trans
    (congrArg ULift.up (structurePresheaf_map_apply X f s))
end HodgeAtoms.Stack.SimplicialSpaceEtaleSite
