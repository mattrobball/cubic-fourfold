module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas
public import TauCeti.CategoryTheory.Sites.Descent.TwoFiberProduct
import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas.etale_local_atlas_lift
import HodgeAtoms.Nodes.«def».stack_layer.space_representation_iso_over_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.dm_pullback_projection_fibre_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.dm_pullback_projection_space_rep_transport
import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_exists.closed_immersion_etale_local

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Closed immersions of stacks descend from a smooth atlas: a base change to the atlas that is
representable by closed immersions forces the morphism to be a closed immersion. -/
@[blueprint "closedImmersion_descends_from_smoothAtlas"]
theorem closedImmersion_descends_from_smoothAtlas
    {Z Y : StackInGroupoids.{u}} (f : StackInGroupoids.Hom Z Y)
    (A : Stack.SmoothAtlas Y.toSchPseudofunctor)
    (hBase : Stack.IsRepresentableWith
      (fun _ _ q => MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion q)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f A.map)) :
    Stack.IsClosedImmersion f := by
  refine Stack.isClosedImmersion_of_etaleLocal f fun T t => ?_
  obtain ⟨W, hW, s, hEt, hsurj, -, -, hlift⟩ := A.etaleLocalAtlasLiftEta Y t
  refine ⟨W, hW, hEt, hsurj, fun x => ?_⟩
  obtain ⟨R₁, h₁⟩ := hBase.2.2 (W x) (schemeStackMap (s x))
  have h₁' : MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion R₁.toBase := h₁
  obtain ⟨E, hNat, hSnd⟩ := Stack.dmPullbackProjectionFiberEquiv.{u + 1, u, u + 1, u}
    f A.map (schemeStackMap (s x))
  obtain ⟨R₂, hsig⟩ := Stack.dmPullbackProjectionSpaceRepTransportSymm
    f A.map (schemeStackMap (s x)) E hNat hSnd R₁
  have h₂ : MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion R₂.toBase :=
    (congrArg (fun σ : Σ F : SchemePresheaf.{u}, F ⟶ yoneda.obj (W x) =>
      MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion σ.2) hsig).symm ▸ h₁'
  obtain ⟨e⟩ := hlift x
  exact Stack.SpaceRep.iso_congr_point
    (P := fun _ _ q => MorphismProperty.presheaf @AlgebraicGeometry.IsClosedImmersion q)
    e R₂ h₂

end HodgeAtoms
