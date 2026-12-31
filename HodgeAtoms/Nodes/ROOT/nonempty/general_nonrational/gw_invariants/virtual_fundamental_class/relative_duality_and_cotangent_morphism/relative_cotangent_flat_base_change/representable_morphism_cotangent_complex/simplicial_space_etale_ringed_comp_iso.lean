module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_ringed_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_pullback_site
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_ringed_square_iso.ringedSquare_of_transpose_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_ringed_square_iso.simplicialRingedComp_eval
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_ringed_square_iso.simplicialRingedToposMorphism_underlying_transpose
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_ringed_square_iso.simplicialStructureSheafMap_comp
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.composition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.invertible_two_morphism

public section

namespace HodgeAtoms.Stack.SimplicialSpaceEtaleSite

open CategoryTheory TauCeti.AlgebraicGeometry.Spaces Opposite

universe u

local notation "Ringed" a:arg =>
  ringedToposMorphism a (pullbackFunctor_isSiteMorphism a)

/-- Composition of the total étale ringed morphisms, with the prescribed
comparison on geometric direct images, also for a specified composite. -/
@[blueprint "simplicial_space_etale_ringed_comp_iso"]
theorem ringedToposMorphism_comp_iso
    {X Y Z : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}}
    (a : X ⟶ Y) (b : Z ⟶ X) (m : Z ⟶ Y) (w : m = b ≫ a) :
    ∃ e : Sheaf.RingedToposMorphism.Iso (Ringed m) ((Ringed a).comp (Ringed b)),
      e.toGeometricIso.beta = eqToIso (congrArg (fun f => (Ringed f).geometric.R) w) ≪≫
        (@Functor.sheafPushforwardContinuousComp' _ _ _ _ _ _ _ _ _
          (pullbackFunctorCompIso a b) (Type (u + 1)) _
          (topology Y) (topology X) (topology Z)
          (pullbackFunctor_isSiteMorphism a).1
          (pullbackFunctor_isSiteMorphism b).1
          (pullbackFunctor_isSiteMorphism (b ≫ a)).1).symm := by
  subst m
  refine ringedSquare_of_transpose_eq _ _ _ ?_
  ext U x
  have hcomp := simplicialRingedComp_eval a b U x
  have hsingle := simplicialRingedToposMorphism_underlying_transpose (b ≫ a) U x
  have hs := ConcreteCategory.congr_hom
    (NatTrans.congr_app (congrArg InducedCategory.Hom.hom (simplicialStructureSheafMap_comp b a)) U) x
  exact (congrArg (fun y => (structureSheaf Z).obj.map
    ((pullbackFunctorCompIso a b).inv.app U.unop).op y) hcomp).trans (hs.trans hsingle.symm)

end HodgeAtoms.Stack.SimplicialSpaceEtaleSite
