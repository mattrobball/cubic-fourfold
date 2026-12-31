module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_ringed_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_pullback_site
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_ringed_square_iso.ringedSquare_of_transpose_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_ringed_square_iso.simplicialRingedToposSquare_transpose_eq
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.composition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.invertible_two_morphism

@[expose] public noncomputable section

namespace HodgeAtoms.Stack.SimplicialSpaceEtaleSite

open CategoryTheory TauCeti.AlgebraicGeometry.Spaces

universe u

local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)

/-- Formal compatibility of the total étale ringed morphisms: a strictly commuting
square `b ≫ a = d ≫ c` of maps of semisimplicial algebraic spaces gives an invertible
2-morphism between the two composite morphisms of total étale ringed topoi, derived from
`simplicial_space_etale_ringed_morphism` and its providers. Its direct-image component
pastes the canonical isomorphisms for the nested étale fibre products with the equality
of the two composite diagram maps. -/
@[blueprint "simplicial_space_etale_ringed_square_iso"]
theorem ringedToposMorphism_square_iso
    {X Y Z X' : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}}
    (a : X ⟶ Y) (b : Z ⟶ X) (c : X' ⟶ Y) (d : Z ⟶ X') (w : b ≫ a = d ≫ c) :
    ∃ e : Sheaf.RingedToposMorphism.Iso ((Ringed a).comp (Ringed b))
        ((Ringed c).comp (Ringed d)),
      e.toGeometricIso.beta = @Functor.sheafPushforwardContinuousComp' _ _ _ _ _ _ _ _ _
          (pullbackFunctorCompIso a b) (Type (u + 1)) _
          (topology Y) (topology X) (topology Z)
          (pullbackFunctor_isSiteMorphism a).1
          (pullbackFunctor_isSiteMorphism b).1
          (pullbackFunctor_isSiteMorphism (b ≫ a)).1 ≪≫
        eqToIso (congrArg (fun m => (Ringed m).geometric.R) w) ≪≫
        (@Functor.sheafPushforwardContinuousComp' _ _ _ _ _ _ _ _ _
          (pullbackFunctorCompIso c d) (Type (u + 1)) _
          (topology Y) (topology X') (topology Z)
          (pullbackFunctor_isSiteMorphism c).1
          (pullbackFunctor_isSiteMorphism d).1
          (pullbackFunctor_isSiteMorphism (d ≫ c)).1).symm := by
  exact HodgeAtoms.Stack.ringedSquare_of_transpose_eq ((Ringed a).comp (Ringed b))
    ((Ringed c).comp (Ringed d)) _
    (HodgeAtoms.Stack.simplicialRingedToposSquare_transpose_eq b a d c w)

end HodgeAtoms.Stack.SimplicialSpaceEtaleSite
