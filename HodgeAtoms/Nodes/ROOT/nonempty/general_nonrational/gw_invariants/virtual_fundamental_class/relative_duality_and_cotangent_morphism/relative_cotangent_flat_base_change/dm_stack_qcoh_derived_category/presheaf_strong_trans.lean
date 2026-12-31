module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.smooth_artin_stack_definition_public.BaseHomProperty

@[expose] public section

open CategoryTheory Limits Opposite AlgebraicGeometry
open scoped Bicategory

namespace HodgeAtoms.DMStackDerived

attribute [local instance] CategoryTheory.uliftCategory

open HodgeAtoms.SmoothArtin

/-- The strong transformation `h_φ : h_{V'} ⟶ h_V` of discrete pseudofunctors induced by a
morphism of presheaves `φ : V' ⟶ V`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_qcoh_derived_category.presheaf_strong_trans"]
noncomputable def presheafStrongTrans {V' V : (Over (Spec (CommRingCat.of ℂ)))ᵒᵖ ⥤ Type} (φ : V' ⟶ V) :
    (presheafPseudofunctor V').StrongTrans (presheafPseudofunctor V) where
  app T := Functor.toCatHom
    { obj := fun a => (ULift.up (Discrete.mk (φ.app T.as a.down.as)))
      map := fun h => ⟨congrArg (φ.app T.as) h.eq⟩ }
  naturality {T T'} u := Cat.Hom.isoMk (NatIso.ofComponents
    (fun a => eqToIso (congrArg (fun x => ULift.up.{1} (Discrete.mk x)) (NatTrans.naturality_apply φ u.as a.down.as)))
    (fun _ => Discrete.hom_eq))
  naturality_naturality _ := by ext; exact Discrete.hom_eq
  naturality_id _ := by ext; exact Discrete.hom_eq
  naturality_comp _ _ := by ext; exact Discrete.hom_eq

end HodgeAtoms.DMStackDerived
