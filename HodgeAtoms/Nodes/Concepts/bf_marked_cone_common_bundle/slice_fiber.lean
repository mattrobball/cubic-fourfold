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
/-- The chart projection remains a monomorphism after a geometric morphism,
and its two images under isomorphic geometric morphisms are isomorphic
compatibly with the comparison on the base. Step of
`HodgeAtoms.Stack.markedChartSectionsCompare`. -/
theorem markedSliceFiber
    (t : ⊤_ (Sheaf (J.over U) (Type w)) ⟶
      (J.overPullback (Type w) U).obj ((presheafToSheaf J (Type w)).obj (yoneda.obj U)))
    (ht : ∀ (A : Over U) x, (t.hom.app (op A)) x =
      ((sheafificationAdjunction J (Type w)).unit.app (yoneda.obj U)).app (op A.left) A.hom)
    (eT : f.L.obj (⊤_ _) ≅ g.L.obj (⊤_ _))
    (ha : f.L.map t ≫ a.hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U)) =
      eT.hom ≫ g.L.map t)
    (B : Over U) :
    let T := (presheafToSheaf (J.over U) (Type w)).obj (yoneda.obj B)
    Mono (g.L.map (chartSliceYonedaProjection J B)) ∧
    ∃ i : f.L.obj T ≅ g.L.obj T, i.hom ≫ g.L.map (chartSliceYonedaProjection J B) =
      f.L.map (chartSliceYonedaProjection J B) ≫
        a.hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj B.left)) := by
  show Mono (g.L.map (chartSliceYonedaProjection J B)) ∧
    ∃ i : f.L.obj ((presheafToSheaf (J.over U) (Type w)).obj (yoneda.obj B)) ≅
        g.L.obj ((presheafToSheaf (J.over U) (Type w)).obj (yoneda.obj B)),
      i.hom ≫ g.L.map (chartSliceYonedaProjection J B) =
        f.L.map (chartSliceYonedaProjection J B) ≫
          a.hom.app ((presheafToSheaf J (Type w)).obj (yoneda.obj B.left))
  have pb0 := chartSliceYonedaProjection_isPullback J B t ht
  have : PreservesFiniteLimits f.L := f.preservesFiniteLimits
  have pbF := pb0.map f.L
  have : PreservesFiniteLimits g.L := g.preservesFiniteLimits
  have pbG := pb0.map g.L
  have htmono : Mono t := by
    refine ⟨?_⟩
    intro Z h₁ h₂ _
    exact terminal.hom_ext h₁ h₂
  have hmonoG : Mono (g.L.map (chartSliceYonedaProjection J B)) := by
    have := htmono
    have : Mono (chartSliceYonedaProjection J B) := pb0.mono_fst_of_mono
    infer_instance
  have commf : f.L.map ((J.overPullback (Type w) U).map
        ((presheafToSheaf J (Type w)).map (yoneda.map B.hom))) ≫
        (a.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).hom =
      (a.app ((presheafToSheaf J (Type w)).obj (yoneda.obj B.left))).hom ≫
        g.L.map ((J.overPullback (Type w) U).map
          ((presheafToSheaf J (Type w)).map (yoneda.map B.hom))) :=
    a.hom.naturality _
  have commg : f.L.map t ≫
        (a.app ((presheafToSheaf J (Type w)).obj (yoneda.obj U))).hom =
      eT.hom ≫ g.L.map t := ha
  have pbF' : IsPullback
      (f.L.map (chartSliceYonedaProjection J B) ≫
        (a.app ((presheafToSheaf J (Type w)).obj (yoneda.obj B.left))).hom)
      (f.L.map (terminal.from _) ≫ eT.hom)
      (g.L.map ((J.overPullback (Type w) U).map
        ((presheafToSheaf J (Type w)).map (yoneda.map B.hom))))
      (g.L.map t) :=
    pbF.of_iso (Iso.refl _) (a.app _) eT (a.app _) (by simp) (by simp) commf commg
  refine ⟨hmonoG, pbF'.isoIsPullback _ _ pbG, ?_⟩
  exact pbF'.isoIsPullback_hom_fst _ _ pbG
end HodgeAtoms.Stack
