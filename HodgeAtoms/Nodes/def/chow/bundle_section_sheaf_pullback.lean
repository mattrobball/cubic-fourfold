module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».bundle_geometry_total_stack_geography
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
import HodgeAtoms.Nodes.«def».bundle_geometry_total_stack_geography.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_comp_iso

public section

open CategoryTheory Opposite TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck (map)
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The sheaf of sections of a bundle pulled back along two maps is the sheaf of sections of the
bundle, restricted along the composite. -/
theorem exists_bundleSectionSheaf_pullback_pullback_iso {W Z Y : StackInGroupoids.{u}}
    (f : W.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    (g : Z.toSchPseudofunctor ⟶ Y.toSchPseudofunctor) (F : StackFiniteLocallyFreeModule Y) :
    Nonempty (((bundleSectionSheaf W
          (stackFiniteLocallyFree_pullback f (stackFiniteLocallyFree_pullback g F))).obj ⋙
        CategoryTheory.forget AddCommGrpCat) ≅
      (map (f ≫ g)).op ⋙ ((bundleSectionSheaf Y F).obj ⋙ CategoryTheory.forget AddCommGrpCat)) := by
  have i := (PresheafOfModules.toPresheaf _).mapIso ((SheafOfModules.forget _).mapIso
    (stackFiniteLocallyFree_pullbackCompIso f g F))
  have h := congrArg PresheafOfModules.presheaf
    (stackFiniteLocallyFree_pullback_carrier_val (f ≫ g) F)
  rw [bundleSectionSheaf_obj, bundleSectionSheaf_obj]
  exact ⟨Functor.isoWhiskerRight (i ≪≫ eqToIso h) (CategoryTheory.forget AddCommGrpCat)⟩

end HodgeAtoms.Stack
