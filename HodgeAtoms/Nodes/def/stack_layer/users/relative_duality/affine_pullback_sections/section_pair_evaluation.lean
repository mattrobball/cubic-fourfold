module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_presheaf_restriction
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.qc_face_cartesian.pullback_point_values
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_cartesian_hom_equiv
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePointPaste
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.geometric_morphism.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.direct_image_evaluation_linear

/-!
# Sections of a direct image at a cartesian section pair
-/

public section

open CategoryTheory CategoryTheory.Sheaf Limits Opposite TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

set_option autoImplicit false in
set_option backward.isDefEq.respectTransparency false in
/-- Evaluation at a cartesian section pair is a bijection from sections of a direct image over `V`
to sections over `U`. -/
@[blueprint "direct_image_evaluation_cartesian_bijective"]
theorem evaluateDirectImageSection_sectionPair_bijective {X Y : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom Y X) (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    (s : (sectionPairPresheaf f V hX hY).obj (op U))
    (hcart : ∀ W : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor,
      Function.Bijective (fun a : W ⟶ U => (sectionPairPresheaf f V hX hY).map a.op s))
    (H : Sheaf (etaleTopology Y.toSchPseudofunctor) (Type (u + 1))) :
    Function.Bijective (fun x : ((inducedEtaleGeometricMorphism f hX hY).R.obj H).obj.obj (op V) =>
      evaluateDirectImageSection (inducedEtaleGeometricMorphism f hX hY)
        ((sectionPairsToEtaleInverseImage hX hY f V).hom.app (op U) s) x) := by
  obtain ⟨ι, -, hι⟩ := exists_sheafifiedRepresentableIso_inducedEtale f hX hY
  obtain ⟨e, he⟩ := sectionPair_cartesian_homEquiv f hX hY V U s hcart H
  obtain ⟨e', he'⟩ := evaluateDirectImageSection_equiv (inducedEtaleGeometricMorphism f hX hY) H V
  have hιV : ι.inv.app V = sectionPairsToEtaleInverseImage hX hY f V :=
    (hι V).trans (sectionPairsToEtaleInverseImage_eq hX hY f V).symm
  have hiso : IsIso (sectionPairsToEtaleInverseImage hX hY f V) := by
    rw [← hιV]
    infer_instance
  let p := (asIso (sectionPairsToEtaleInverseImage hX hY f V)).homFromEquiv (Z := H)
  have hfun : (fun x : ((inducedEtaleGeometricMorphism f hX hY).R.obj H).obj.obj (op V) =>
      evaluateDirectImageSection (inducedEtaleGeometricMorphism f hX hY)
        ((sectionPairsToEtaleInverseImage hX hY f V).hom.app (op U) s) x) =
      fun x => e (sectionPairsToEtaleInverseImage hX hY f V ≫ e' x) := by
    funext x
    rw [he, ← he' x U]
    rfl
  rw [hfun]
  refine e.bijective.comp (Function.Bijective.comp ?_ e'.bijective)
  refine ⟨fun a b h => (cancel_epi (sectionPairsToEtaleInverseImage hX hY f V)).mp h, fun a => ?_⟩
  exact ⟨inv (sectionPairsToEtaleInverseImage hX hY f V) ≫ a, IsIso.hom_inv_id_assoc _ _⟩

end HodgeAtoms.Stack
