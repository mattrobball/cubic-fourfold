module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_counit
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.ringed_topos_iso_of_sectionwise
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_flat_realization_from_etale.slice_section_comparison
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.reindex_point
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.isNormalizedSliceRestriction.point_value
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.slice_fiber
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.slice_natural
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.slice_factor
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.slice_recover
public section
open CategoryTheory CategoryTheory.Sheaf CategoryTheory.Limits Opposite
namespace HodgeAtoms.Stack
universe w
variable {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D} {U : C}
    (f g : GeometricMorphism (J.over U) K)
    (a : J.overPullback (Type w) U ⋙ f.L ≅ J.overPullback (Type w) U ⋙ g.L)
set_option backward.isDefEq.respectTransparency false in
theorem markedSliceGeometric
    (t : ⊤_ (Sheaf (J.over U) (Type w)) ⟶
      (J.overPullback (Type w) U).obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))
    (ht : ∀ (A : Over U) x, (t.hom.app (op A)) x =
      ((sheafificationAdjunction J (Type w)).unit.app (yoneda.obj U)).app (op A.left) A.hom)
    (eT : f.L.obj (⊤_ _) ≅ g.L.obj (⊤_ _))
    (ha : f.L.map t ≫ a.hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) =
      eT.hom ≫ g.L.map t) :
    ∃ e : GeometricMorphism.Iso f g, ∀ X : Sheaf J (Type w),
      e.alpha.hom.app ((J.overPullback (Type w) U).obj X) = a.hom.app X := by
  have h := markedSliceFiber f g a t ht eT ha
  choose i hi using fun B => (h B).2
  obtain ⟨e, he⟩ := markedSliceNatural f g a i (fun B => (h B).1) hi
  refine ⟨e, fun X => markedSliceRecover f _ _ _ _ ?_⟩
  intro B l
  obtain ⟨k, rfl⟩ := markedSliceFactor B X l
  let p := chartSliceYonedaProjection J B
  let R := J.overPullback (Type w) U
  have hn : f.L.map (R.map k) ≫ a.hom.app X = a.hom.app _ ≫ g.L.map (R.map k) :=
    a.hom.naturality k
  rw [e.alpha.hom.naturality, he, g.L.map_comp, f.L.map_comp, ← Category.assoc, hi,
    Category.assoc, Category.assoc, hn]
end HodgeAtoms.Stack
