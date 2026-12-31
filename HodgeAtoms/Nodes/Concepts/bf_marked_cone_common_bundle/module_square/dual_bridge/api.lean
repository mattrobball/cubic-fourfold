module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_square3.closed_change_square
public section
open CategoryTheory Opposite MonoidalCategory MonoidalClosed
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false in
/-- Express the given global dual comparison using the closed structures
used to normalize restriction, including the change to the exact functor. -/
theorem markedDualTransportBridge
    {C D : Type*} [Category* C] [Category* D]
    [MonoidalCategory C] [MonoidalCategory D]
    (c c' : MonoidalClosed C) (d d' : MonoidalClosed D)
    (F G : C ⥤ D) [F.Monoidal] (δ : F ≅ G) (P : C) {Y : D} (ψ : Y ⟶ F.obj P)
    {X : C} {Z : D}
    (e : X ≅ ((@MonoidalClosed.internalHom C _ _ c).flip.obj (𝟙_ C)).obj (op P))
    (f : Z ≅ ((@MonoidalClosed.internalHom D _ _ d).flip.obj (𝟙_ D)).obj (op Y))
    (i : G.obj X ⟶ Z)
    (hi : i ≫ f.hom = δ.inv.app X ≫ F.map e.hom ≫
      @monoidalInternalDualComparison C D _ _ _ _ c d F _ P ≫
      ((@MonoidalClosed.internalHom D _ _ d).flip.obj (𝟙_ D)).map ψ.op) :
    G.map ((monoidalClosedIhomFlipUnitIsoChange c c').inv.app (op P) ≫ e.inv) ≫ i =
      (δ.inv.app _ ≫ @monoidalInternalDualComparison C D _ _ _ _ c' d' F _ P ≫
        ((@MonoidalClosed.internalHom D _ _ d').flip.obj (𝟙_ D)).map ψ.op) ≫
          (monoidalClosedIhomFlipUnitIsoChange d d').inv.app (op Y) ≫ f.inv := by
  have h := monoidalInternalDualComparison_changeClosed_comp c c' d d' F P ψ
  rw [← cancel_mono (f.hom ≫ (monoidalClosedIhomFlipUnitIsoChange d d').hom.app (op Y))]
  simp only [Category.assoc, f.inv_hom_id_assoc, Iso.inv_hom_id_app, Category.comp_id]
  rw [reassoc_of% hi, δ.inv.naturality_assoc, ← F.map_comp_assoc, Category.assoc _ e.inv]
  simp only [e.inv_hom_id, Category.comp_id]
  rw [← Category.assoc _ _ ((monoidalClosedIhomFlipUnitIsoChange d d').hom.app (op Y)),
    h, ← F.map_comp_assoc, Iso.inv_hom_id_app, F.map_id, Category.id_comp]
  rfl

end HodgeAtoms.Stack
