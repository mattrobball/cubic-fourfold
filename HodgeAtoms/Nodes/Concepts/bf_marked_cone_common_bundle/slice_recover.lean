module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_counit
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.ringed_topos_iso_of_sectionwise
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_flat_realization_from_etale.slice_section_comparison
public section
open CategoryTheory CategoryTheory.Sheaf CategoryTheory.Limits Opposite
namespace HodgeAtoms.Stack
universe w
variable {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D} {U : C}
    (f g : GeometricMorphism (J.over U) K)
    (a : J.overPullback (Type w) U ⋙ f.L ≅ J.overPullback (Type w) U ⋙ g.L)
set_option backward.isDefEq.respectTransparency false in
/-- A map out of an inverse image sheaf is determined by its composites with the inverse
image maps induced by all maps out of sheafified representables on the slice site. -/
theorem markedSliceRecover (X : Sheaf (J.over U) (Type w)) (Y : Sheaf K (Type w))
    (l r : f.L.obj X ⟶ Y)
    (h : ∀ B : Over U, ∀ k : (presheafToSheaf (J.over U) (Type w)).obj (yoneda.obj B) ⟶ X,
      f.L.map k ≫ l = f.L.map k ≫ r) : l = r := by
  apply (f.adj.homEquiv X Y).injective
  ext ⟨B⟩ x
  let φ : yoneda.obj B ⟶ (sheafToPresheaf (J.over U) (Type w)).obj X :=
    yonedaEquiv.symm x
  let k : (presheafToSheaf (J.over U) (Type w)).obj (yoneda.obj B) ⟶ X :=
    ((sheafificationAdjunction (J.over U) (Type w)).homEquiv (yoneda.obj B) X).symm φ
  have hkφ : ((sheafificationAdjunction (J.over U) (Type w)).homEquiv (yoneda.obj B) X) k = φ :=
    Equiv.apply_symm_apply _ φ
  have hxφ : yonedaEquiv φ = x := Equiv.apply_symm_apply _ x
  have hk : k ≫ (f.adj.homEquiv X Y) l = k ≫ (f.adj.homEquiv X Y) r := by
    rw [← f.adj.homEquiv_naturality_left k l, ← f.adj.homEquiv_naturality_left k r, h B k]
  have key : ∀ m : X ⟶ f.R.obj Y,
      yonedaEquiv (((sheafificationAdjunction (J.over U) (Type w)).homEquiv (yoneda.obj B)
        (f.R.obj Y)) (k ≫ m)) = m.hom.app (op B) x := by
    intro m
    have e1 : ((sheafificationAdjunction (J.over U) (Type w)).homEquiv (yoneda.obj B)
        (f.R.obj Y)) (k ≫ m)
        = φ ≫ (sheafToPresheaf (J.over U) (Type w)).map m := by
      rw [Adjunction.homEquiv_naturality_right]
      exact congrArg (fun z => z ≫ (sheafToPresheaf (J.over U) (Type w)).map m) hkφ
    rw [e1, yonedaEquiv_comp, hxφ]
    rfl
  change (ConcreteCategory.hom (((f.adj.homEquiv X Y) l).hom.app (op B))) x =
    (ConcreteCategory.hom (((f.adj.homEquiv X Y) r).hom.app (op B))) x
  rw [← key ((f.adj.homEquiv X Y) l), ← key ((f.adj.homEquiv X Y) r)]
  exact congrArg (fun z => yonedaEquiv
    (((sheafificationAdjunction (J.over U) (Type w)).homEquiv (yoneda.obj B) (f.R.obj Y)) z)) hk
end HodgeAtoms.Stack
