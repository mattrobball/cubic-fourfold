module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.relative_cech_augmentation_pullback_face_cartesian.point_values
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections.api
public section
namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

universe u

section Geometric

variable {C D B : Type (u + 1)} [SmallCategory C] [SmallCategory D] [SmallCategory B]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D} {H : GrothendieckTopology B}

/-- A map out of a composite inverse image evaluates a given direct
image section if it does so on successive generalized points. -/
theorem chartComposite_points (f : GeometricMorphism J K) (g : GeometricMorphism K H)
    {F : Sheaf H (Type (u + 1))} {V : C}
    (a : (f.comp g).L.obj ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V)) ⟶ F)
    (z : ((f.comp g).R.obj F).obj.obj (op V))
    (h : ∀ (U : D) (W : B)
      (p : (f.L.obj ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V))).obj.obj (op U))
      (q : (g.L.obj ((presheafToSheaf K (Type (u + 1))).obj (yoneda.obj U))).obj.obj (op W)),
      let r := (g.L.map (((sheafificationAdjunction K (Type (u + 1))).homEquiv _ _).symm
        (yonedaEquiv.symm p))).hom.app (op W) q
      a.hom.app (op W) r = evaluateDirectImageSection (F := F) (f.comp g) r z) :
    ∀ (W : B) (r : ((f.comp g).L.obj
      ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V))).obj.obj (op W)),
      a.hom.app (op W) r = evaluateDirectImageSection (F := F) (f.comp g) r z := by
  obtain ⟨e, he⟩ := evaluateDirectImageSection_equiv (f.comp g) F V
  obtain ⟨x, rfl⟩ := e.surjective a
  have hx : x = z := by
    apply evaluateDirectImageSection_ext (F := g.R.obj F) f
    intro U p
    apply evaluateDirectImageSection_ext (F := F) g
    intro W q
    rw [← evaluateDirectImageSection_comp f g p q x, ← evaluateDirectImageSection_comp f g p q z,
      ← he]
    exact h U W p q
  subst x
  exact he z

end Geometric
end HodgeAtoms.Stack
