module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_square3.closed_change_square
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.dual_bridge.api
public section
open CategoryTheory Opposite MonoidalCategory MonoidalClosed
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false in
/-- Transport a restriction square for the duals to the chosen global
presentations and the prescribed comparison on these presentations. -/
theorem markedRestrictedDualTransport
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
      ((@MonoidalClosed.internalHom D _ _ d).flip.obj (𝟙_ D)).map ψ.op)
    {A B : Type*} [Category* A] [Category* B]
    (L : C ⥤ A) (K : A ⥤ B) (L' : D ⥤ B) (J : L ⋙ K ≅ G ⋙ L')
    {U : A} {V : B}
    (u : U ≅ L.obj (((@MonoidalClosed.internalHom C _ _ c').flip.obj (𝟙_ C)).obj (op P)))
    (v : V ≅ L'.obj (((@MonoidalClosed.internalHom D _ _ d').flip.obj (𝟙_ D)).obj (op Y)))
    (t : K.obj U ⟶ V)
    (ht : t ≫ v.hom = K.map u.hom ≫ J.hom.app _ ≫
      L'.map (δ.inv.app _ ≫ @monoidalInternalDualComparison C D _ _ _ _ c' d' F _ P ≫
        ((@MonoidalClosed.internalHom D _ _ d').flip.obj (𝟙_ D)).map ψ.op)) :
    t ≫ v.hom ≫ L'.map ((monoidalClosedIhomFlipUnitIsoChange d d').inv.app (op Y) ≫ f.inv) =
      K.map (u.hom ≫ L.map ((monoidalClosedIhomFlipUnitIsoChange c c').inv.app (op P) ≫ e.inv)) ≫
        J.hom.app X ≫ L'.map i := by
  have h := markedDualTransportBridge c c' d d' F G δ P ψ e f i hi
  have hn := J.hom.naturality ((monoidalClosedIhomFlipUnitIsoChange c c').inv.app (op P) ≫ e.inv)
  dsimp only [Functor.comp_map] at hn
  rw [← Category.assoc, ht, Category.assoc, Category.assoc, K.map_comp, Category.assoc,
    reassoc_of% hn, ← L'.map_comp, ← L'.map_comp, h]
  rfl

end HodgeAtoms.Stack
