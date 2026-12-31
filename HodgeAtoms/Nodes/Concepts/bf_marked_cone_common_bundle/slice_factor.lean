module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_counit
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.ringed_topos_iso_of_sectionwise
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_flat_realization_from_etale.slice_section_comparison
public section
open CategoryTheory CategoryTheory.Sheaf CategoryTheory.Limits Opposite
namespace HodgeAtoms.Stack
universe w
variable {C : Type w} [SmallCategory C]
    {J : GrothendieckTopology C} {U : C}

/-- A morphism from a represented sheaf on the slice over `U` to the restriction of a sheaf
factors through the chart slice projection and the restriction of a morphism from the
sheafified representable of the underlying object. -/
theorem markedSliceFactor (B : Over U) (X : Sheaf J (Type w))
    (l : (presheafToSheaf (J.over U) (Type w)).obj (yoneda.obj B) ⟶
      (J.overPullback (Type w) U).obj X) :
    ∃ k : (presheafToSheaf J (Type w)).obj (yoneda.obj B.left) ⟶ X,
      l = chartSliceYonedaProjection J B ≫ (J.overPullback (Type w) U).map k := by
  let x₀ := yonedaEquiv ((sheafificationAdjunction (J.over U) (Type w)).homEquiv _ _ l)
  let x : X.obj.obj (op B.left) := x₀
  let k : (presheafToSheaf J (Type w)).obj (yoneda.obj B.left) ⟶ X :=
    ((sheafificationAdjunction J (Type w)).homEquiv _ _).symm (yonedaEquiv.symm x)
  refine ⟨k, ?_⟩
  have hk : k.hom.app (op B.left)
        (((sheafificationAdjunction J (Type w)).unit.app (yoneda.obj B.left)).app
          (op B.left) (𝟙 B.left)) = x := by
    have h1 : ((sheafificationAdjunction J (Type w)).homEquiv _ _) k =
        yonedaEquiv.symm x :=
      Equiv.apply_symm_apply _ _
    have h2 : yonedaEquiv (((sheafificationAdjunction J (Type w)).homEquiv _ _) k) = x := by
      rw [h1]
      exact Equiv.apply_symm_apply _ _
    rw [Adjunction.homEquiv_unit, yonedaEquiv_comp] at h2
    exact h2
  refine ((sheafificationAdjunction (J.over U) (Type w)).homEquiv _ _).injective ?_
  refine yonedaEquiv.injective ?_
  have hev := chartSliceYonedaProjection_eval J B
  have hR : yonedaEquiv
        (((sheafificationAdjunction (J.over U) (Type w)).homEquiv _ _)
          (chartSliceYonedaProjection J B ≫ (J.overPullback (Type w) U).map k)) = x := by
    rw [Adjunction.homEquiv_unit, yonedaEquiv_comp]
    have h3 : ((sheafToPresheaf (J.over U) (Type w)).map
          (chartSliceYonedaProjection J B ≫ (J.overPullback (Type w) U).map k)).app (op B)
          (yonedaEquiv ((sheafificationAdjunction (J.over U) (Type w)).unit.app
            (yoneda.obj B))) =
        k.hom.app (op B.left)
          (((sheafificationAdjunction J (Type w)).unit.app (yoneda.obj B.left)).app
            (op B.left) (𝟙 B.left)) := by
      have h4 : ((sheafToPresheaf (J.over U) (Type w)).map
            (chartSliceYonedaProjection J B ≫ (J.overPullback (Type w) U).map k)).app (op B)
            (((sheafificationAdjunction (J.over U) (Type w)).unit.app (yoneda.obj B)).app
              (op B) (𝟙 B)) =
          ((J.overPullback (Type w) U).map k).hom.app (op B)
            ((chartSliceYonedaProjection J B).hom.app (op B)
              (((sheafificationAdjunction (J.over U) (Type w)).unit.app
                (yoneda.obj B)).app (op B) (𝟙 B))) := rfl
      rw [hev] at h4
      exact h4
    rw [h3]
    exact hk
  refine Eq.trans ?_ hR.symm
  rfl
end HodgeAtoms.Stack
