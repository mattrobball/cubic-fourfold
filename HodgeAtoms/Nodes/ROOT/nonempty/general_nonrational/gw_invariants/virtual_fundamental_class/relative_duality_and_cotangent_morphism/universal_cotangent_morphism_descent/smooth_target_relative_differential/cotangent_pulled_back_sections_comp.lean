module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.ringed_topos_cotangent_base_change_of_ring_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections_square
import StacksFrontier.AlgebraicGeometry.Spaces.DirectImageChartProjectionSquare
public noncomputable section
open CategoryTheory CategoryTheory.Sheaf Opposite
namespace HodgeAtoms.Stack
universe w
set_option backward.isDefEq.respectTransparency false in
/-- Postcomposition of the ring map commutes with evaluation of pulled-back sections. -/
@[blueprint "cotangent_pulled_back_sections_comp"]
theorem cotangentPulledBackRingSections_comp {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    (g : GeometricMorphism J K) {A : Sheaf J CommRingCat.{w}}
    {A' A'' : Sheaf K CommRingCat.{w}} (a : (ringedInverseImage g).obj A ⟶ A')
    (c : A' ⟶ A'') (V : C) (U : D)
    (p : (g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U))
    (z : A.obj.obj (op V)) :
    cotangentPulledBackRingSections g (a ≫ c) p z =
      c.hom.app (op U) (cotangentPulledBackRingSections g a p z) := by
  rw [← pulledBackRingSections_eval g (a ≫ c) p z,
    ← pulledBackRingSections_eval g a p z]
  simp only [Functor.map_comp, ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
    ConcreteCategory.comp_apply]
  exact Stacks.AlgebraicGeometry.Space.sheafCompose_forget_map_hom_app_apply c _ _

set_option backward.isDefEq.respectTransparency false in
/-- Pulling back a section after a ring map agrees with first applying that map. -/
@[blueprint "cotangent_pulled_back_sections_precomp"]
theorem cotangentPulledBackRingSections_precomp {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (g : GeometricMorphism J K) {A B : Sheaf J CommRingCat.{w}}
    {B' : Sheaf K CommRingCat.{w}} (s : A ⟶ B)
    (b : (ringedInverseImage g).obj B ⟶ B') (V : C) (U : D)
    (p : (g.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj V))).obj.obj (op U)) :
    cotangentPulledBackRingSections g ((ringedInverseImage g).map s ≫ b) p =
      (cotangentPulledBackRingSections g b p).comp (s.hom.app (op V)).hom := by
  have h := cotangentPulledBackRingSections_square g s (𝟙 B')
    ((ringedInverseImage g).map s ≫ b) b (by rw [Category.comp_id]) p
  simpa only [ObjectProperty.FullSubcategory.id_hom, NatTrans.id_app,
    CommRingCat.hom_id, RingHom.id_comp] using h
end HodgeAtoms.Stack
