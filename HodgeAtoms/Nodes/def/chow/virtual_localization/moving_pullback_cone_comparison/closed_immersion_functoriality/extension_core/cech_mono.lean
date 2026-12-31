module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_total_qc_affine_vanishing.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_augmented_topos.relative_cotangent_etale_pullback_covering_public.degreeInclusion.api
public section
open CategoryTheory Opposite TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
open SimplicialSpaceEtaleSite

/-- Degree restrictions jointly detect monomorphisms on the total étale site. -/
theorem coneSpecialization_cechMono {D : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{0}}
    {M N : SheafOfModules.{1} (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf D))} (f : M ⟶ N)
    (hf : ∀ j, Mono ((degreeModuleRestriction D j).map f)) : Mono f := by
  constructor
  intro Z g h e
  have eq (j) : (degreeModuleRestriction D j).map g = (degreeModuleRestriction D j).map h := by
    apply (cancel_mono ((degreeModuleRestriction D j).map f)).mp
    rw [← Functor.map_comp, ← Functor.map_comp, e]
  ext ⟨U⟩ x
  suffices ∀ (j) (V : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj j)).toSchPseudofunctor),
      g.val.app (op ((degreeInclusion D j).obj V)) = h.val.app (op ((degreeInclusion D j).obj V)) by
    have H : g.val.app (op U) = h.val.app (op U) := by
      rw [← degreeInclusion_obj_of_total U]
      apply this
    rw [H]
  intro j V
  ext y
  let s := cast (degreeModuleRestriction_obj_carrier_eq j Z V).symm y
  have he := congrArg (fun a => a.val.app (op V) s) (eq j)
  rw [degreeModuleRestriction_map_val_app_apply, degreeModuleRestriction_map_val_app_apply] at he
  simpa only [s, cast_cast, cast_eq, cast_inj] using he
end HodgeAtoms.Stack
