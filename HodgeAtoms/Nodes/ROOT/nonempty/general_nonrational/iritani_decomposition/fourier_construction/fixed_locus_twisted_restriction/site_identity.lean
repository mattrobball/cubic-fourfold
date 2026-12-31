module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_ringed_square_iso.simplicialStructureSheafMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.identity_underlying_transpose
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_ringed_square_iso.ringedSquare_of_transpose_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_ringed_square_iso.simplicialRingedToposMorphism_underlying_transpose
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_ringed_square_iso.simplicialStructureSheafMap.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_ringed_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_ringed_morphism.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_base_change.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.site_identity
public section
open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
namespace HodgeAtoms.Stack
open SimplicialSpaceEtaleSite
set_option backward.isDefEq.respectTransparency false

/-- The ringed morphism of the identity diagram agrees with the identity
ringed morphism, including its map on the structure sheaf. -/
theorem bigJFixed_site_identity (X : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{0}) :
    Nonempty (Sheaf.RingedToposMorphism.Iso
      (ringedToposMorphism (𝟙 X) (pullbackFunctor_isSiteMorphism _))
      (Sheaf.RingedToposMorphism.id (structureSheaf X))) := by
  let ha :=  pullbackFunctor_isSiteMorphism (𝟙 X)
  let := ha.1
  let := ha.2
  let a : X ⟶ X := 𝟙 X
  let lift := commRingUniverseLift.{0, 1}
  let T := ((pullbackFunctor a).sheafPushforwardContinuous CommRingCat.{1}
    (topology X) (topology X)).obj (structureSheaf X)
  let h : structurePresheaf X ⋙ lift ⟶ T.obj :=
    Functor.whiskerRight (structurePresheafMap a) lift ≫
      Functor.whiskerLeft (pullbackFunctor a).op
        (toSheafify (topology X) (structurePresheaf X ⋙ lift))
  let j := (sheafificationAdjunction (topology X) CommRingCat.{1}).homEquiv
    (structurePresheaf X ⋙ lift) T
  obtain ⟨e, he⟩ := pullbackFunctor_identityIso X
  let i := Functor.sheafPushforwardContinuousId' e CommRingCat.{1} (topology X)
  have hi : j.symm h = i.inv.app (structureSheaf X) := by
    apply j.injective
    rw [Equiv.apply_symm_apply]
    apply NatTrans.ext
    funext U
    change lift.map ((structurePresheafMap a).app U) ≫ _ =
      (toSheafify (topology X) (structurePresheaf X ⋙ lift)).app U ≫
        (structureSheaf X).obj.map (e.hom.app U.unop).op
    have hw : (structurePresheafMap a).app U =
        (structurePresheaf X).map (e.hom.app U.unop).op := by
      rw [structurePresheafMap_app, ← he U.unop]
      rfl
    rw [hw]
    exact (toSheafify (topology X) (structurePresheaf X ⋙ lift)).naturality _

  have hs : simplicialStructureSheafMap a = i.inv.app (structureSheaf X) := by
    rw [simplicialStructureSheafMap_def, ringedToposMorphism_structureMap_transpose]
    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    exact hi
  let β := Functor.sheafPushforwardContinuousId' e (Type 1) (topology X)
  suffices h : ∃ δ : Sheaf.RingedToposMorphism.Iso (ringedToposMorphism a ha)
      (Sheaf.RingedToposMorphism.id (structureSheaf X)), δ.toGeometricIso.beta = β from
    ⟨h.choose⟩
  refine ringedSquare_of_transpose_eq _ _ _ ?_
  dsimp only
  rw [Sheaf.RingedToposMorphism.id_underlying_transpose, Category.id_comp]
  ext U x
  have heq := simplicialRingedToposMorphism_underlying_transpose a U x
  rw [hs] at heq
  exact heq.symm

end HodgeAtoms.Stack
