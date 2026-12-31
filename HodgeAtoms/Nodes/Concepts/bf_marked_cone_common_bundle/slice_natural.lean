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
theorem markedSliceNatural
    (i : ∀ B : Over U, f.L.obj ((presheafToSheaf (J.over U) (Type w)).obj (yoneda.obj B)) ≅
      g.L.obj ((presheafToSheaf (J.over U) (Type w)).obj (yoneda.obj B)))
    (hm : ∀ B : Over U, Mono (g.L.map (chartSliceYonedaProjection J B)))
    (hi : ∀ B, (i B).hom ≫ g.L.map (chartSliceYonedaProjection J B) =
      f.L.map (chartSliceYonedaProjection J B) ≫
        a.hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj B.left))) :
    ∃ e : GeometricMorphism.Iso f g, ∀ B : Over U,
      e.alpha.hom.app ((presheafToSheaf (J.over U) (Type w)).obj (yoneda.obj B)) = (i B).hom := by
  have hnat : ∀ {B' B : Over U} (k : B' ⟶ B),
      (yoneda ⋙ presheafToSheaf (J.over U) (Type w) ⋙ f.L).map k ≫ (i B).hom =
        (i B').hom ≫ (yoneda ⋙ presheafToSheaf (J.over U) (Type w) ⋙ g.L).map k := by
    intro B' B k
    simp only [Functor.comp_map]
    haveI := hm B
    refine (cancel_mono (g.L.map (chartSliceYonedaProjection J B))).mp ?_
    have ha := a.hom.naturality ((presheafToSheaf J (Type w)).map (yoneda.map k.left))
    simp only [Functor.comp_map] at ha
    calc (f.L.map ((presheafToSheaf (J.over U) (Type w)).map (yoneda.map k)) ≫ (i B).hom) ≫
          g.L.map (chartSliceYonedaProjection J B)
        = f.L.map ((presheafToSheaf (J.over U) (Type w)).map (yoneda.map k)) ≫
            ((i B).hom ≫ g.L.map (chartSliceYonedaProjection J B)) :=
          Category.assoc _ _ _
      _ = f.L.map ((presheafToSheaf (J.over U) (Type w)).map (yoneda.map k)) ≫
            (f.L.map (chartSliceYonedaProjection J B) ≫
              a.hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj B.left))) := by
          rw [hi B]
      _ = (f.L.map ((presheafToSheaf (J.over U) (Type w)).map (yoneda.map k)) ≫
            f.L.map (chartSliceYonedaProjection J B)) ≫
            a.hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj B.left)) :=
          (Category.assoc _ _ _).symm
      _ = f.L.map ((presheafToSheaf (J.over U) (Type w)).map (yoneda.map k) ≫
            chartSliceYonedaProjection J B) ≫
            a.hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj B.left)) := by
          rw [← Functor.map_comp]
      _ = f.L.map (chartSliceYonedaProjection J B' ≫
            (J.overPullback (Type w) U).map
              ((presheafToSheaf J (Type w)).map (yoneda.map k.left))) ≫
            a.hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj B.left)) := by
          rw [chartSliceYonedaProjection_natural J k]
      _ = (f.L.map (chartSliceYonedaProjection J B') ≫
            f.L.map ((J.overPullback (Type w) U).map
              ((presheafToSheaf J (Type w)).map (yoneda.map k.left)))) ≫
            a.hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj B.left)) := by
          rw [Functor.map_comp]
      _ = f.L.map (chartSliceYonedaProjection J B') ≫
            (f.L.map ((J.overPullback (Type w) U).map
                ((presheafToSheaf J (Type w)).map (yoneda.map k.left))) ≫
              a.hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj B.left))) :=
          Category.assoc _ _ _
      _ = f.L.map (chartSliceYonedaProjection J B') ≫
            (a.hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj B'.left)) ≫
              g.L.map ((J.overPullback (Type w) U).map
                ((presheafToSheaf J (Type w)).map (yoneda.map k.left)))) := by
          rw [ha]
      _ = (f.L.map (chartSliceYonedaProjection J B') ≫
            a.hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj B'.left))) ≫
            g.L.map ((J.overPullback (Type w) U).map
              ((presheafToSheaf J (Type w)).map (yoneda.map k.left))) :=
          (Category.assoc _ _ _).symm
      _ = ((i B').hom ≫ g.L.map (chartSliceYonedaProjection J B')) ≫
            g.L.map ((J.overPullback (Type w) U).map
              ((presheafToSheaf J (Type w)).map (yoneda.map k.left))) := by
          rw [← hi B']
      _ = (i B').hom ≫ (g.L.map (chartSliceYonedaProjection J B') ≫
            g.L.map ((J.overPullback (Type w) U).map
              ((presheafToSheaf J (Type w)).map (yoneda.map k.left)))) :=
          Category.assoc _ _ _
      _ = (i B').hom ≫ g.L.map (chartSliceYonedaProjection J B' ≫
            (J.overPullback (Type w) U).map
              ((presheafToSheaf J (Type w)).map (yoneda.map k.left))) := by
          rw [← Functor.map_comp]
      _ = (i B').hom ≫ g.L.map ((presheafToSheaf (J.over U) (Type w)).map (yoneda.map k) ≫
            chartSliceYonedaProjection J B) := by
          rw [← chartSliceYonedaProjection_natural J k]
      _ = ((i B').hom ≫ g.L.map ((presheafToSheaf (J.over U) (Type w)).map (yoneda.map k))) ≫
            g.L.map (chartSliceYonedaProjection J B) := by
          rw [Functor.map_comp, Category.assoc]
  obtain ⟨e, he⟩ := geometricIso_of_representables f g (NatIso.ofComponents i hnat)
  exact ⟨e, fun B => by simp only [he B, NatIso.ofComponents_hom_app]⟩
end HodgeAtoms.Stack
