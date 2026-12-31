module
import TauCeti.Algebra.Homology.DerivedCategory.TStructure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.truncation_base_change.api
public import HodgeAtoms.Nodes.def.stack_layer.representable_with.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_pointed_action_pullback_public.pullbackStackOver
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison.scheme_stack_map_representable_flat
public import HodgeAtoms.Nodes.def.stack_layer.scheme_stack.pullback_square
public import HodgeAtoms.Nodes.def.stack_layer.trivial_action_quotient_projection_public.fibrewise_equiv.comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stack_cotangent_flat_base_change.comparison_iso
public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms

/-- In a square over an invertible cotangent comparison, the map to
the conormal module is epic, as seen by degree minus one homology. -/
theorem coneSpecialization_restrictedEpi
    {C : Type*} [Category C] [Abelian C] [HasDerivedCategory C]
    {X Y : DerivedCategory C} {M N : C}
    (d : (DerivedCategory.TStructure.t.truncGE (-1)).obj Y ≅
      ((DerivedCategory.singleFunctor C 0).obj N)⟦(1 : ℤ)⟧)
    (a : X ⟶ Y) [IsIso a] (i : M ⟶ N)
    (t : X ⟶ (DerivedCategory.singleFunctor C (-1)).obj M)
    (h : a ≫ conormalTruncationMap d = t ≫ (DerivedCategory.singleFunctor C (-1)).map i) :
    Epi i := by
  let H := DerivedCategory.homologyFunctor C (-1)
  let S := DerivedCategory.singleFunctorCompHomologyFunctorIso C (-1)
  have hd : IsIso (H.map (conormalTruncationMap d)) := by
    rw [conormalTruncationMap_def, H.map_comp, H.map_comp]
    have := DerivedCategory.isIso_homologyFunctor_map_truncGEπ_app Y (le_refl (-1 : ℤ))
    infer_instance
  have hi : Epi ((H.map t ≫ S.hom.app M) ≫ i) := by
    have hn := S.hom.naturality i
    simp only [CategoryTheory.Functor.id_map, CategoryTheory.Functor.comp_map] at hn
    rw [Category.assoc, ← hn, ← Category.assoc, ← H.map_comp, ← h, H.map_comp]
    infer_instance
  exact epi_of_epi (H.map t ≫ S.hom.app M) i

/-- Flat restriction to a Cartesian chart induces an isomorphism on
the full relative cotangent objects for any presentations. -/
theorem coneSpecialization_chartDescentIso {U U' P P' : Scheme.{0}}
    {i : U ⟶ P} {i' : U' ⟶ P'} {h : U' ⟶ U} {r : P' ⟶ P} [Flat r]
    (pb : IsPullback i' h r i)
    (hU : IsDeligneMumford (schemeStack U)) (hU' : IsDeligneMumford (schemeStack U'))
    (hP : IsAlgebraicStack (schemeStack P)) (hP' : IsAlgebraicStack (schemeStack P'))
    (a : (show (schemeStack U').toSchPseudofunctor ⟶ (schemeStack U).toSchPseudofunctor from schemeStackMap h) ≫
        (show (schemeStack U).toSchPseudofunctor ⟶ (schemeStack P).toSchPseudofunctor from schemeStackMap i) ≅
      (show (schemeStack U').toSchPseudofunctor ⟶ (schemeStack P').toSchPseudofunctor from schemeStackMap i') ≫
        (show (schemeStack P').toSchPseudofunctor ⟶ (schemeStack P).toSchPseudofunctor from schemeStackMap r))
    (A : RelativeDmCotangentPresentation (schemeStackMap i))
    (B : RelativeDmCotangentPresentation (schemeStackMap i'))
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing (schemeStack U).toSchPseudofunctor)))]
    [HasDerivedCategory.{1} (SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing (schemeStack U').toSchPseudofunctor)))] :
    IsIso (RelativeDmCotangentDescent hU hU' hP hP' (schemeStackMap i)
      (schemeStackMap i') (schemeStackMap h) (schemeStackMap r) a A B).val := by
  have hf := schemeStackMap_representableFlat r
  have hr : IsRepresentableWith (fun _ _ _ => True) (schemeStackMap r) := by
    have hu := (isRepresentableWith_iff _).mp hf
    exact (isRepresentableWith_iff _).mpr ⟨hu.1,hu.2.1,fun T t => ⟨(hu.2.2 T t).choose,trivial⟩⟩
  obtain ⟨sq⟩ := nonempty_twoCartesianSquareAt_schemeStackMap pb.flip
  have hc : sq.comm = a := by
    apply Iso.ext
    ext V x
    exact Stack.schemeStack_hom_subsingleton V _ _ _ _
  refine stackCotangentFlatBaseChange_comparison_iso hU hU' hP hP' _ _ _ hr _ a
    (.inr hf) (fun T => ?_) A B _ _
  have ht := isEquivalence_of_twoCartesianSquareAt a sq hc (op T)
  have he : Pseudofunctor.StrongTrans.isoApp a ⟨op T⟩ =
      ⟨a.hom.as.app ⟨op T⟩, a.inv.as.app ⟨op T⟩,
       congrArg (fun m => m.as.app ⟨op T⟩) a.hom_inv_id,
       congrArg (fun m => m.as.app ⟨op T⟩) a.inv_hom_id⟩ := by
    apply Iso.ext
    exact Pseudofunctor.StrongTrans.isoApp_hom _ _
  rw [he] at ht
  exact ht
end HodgeAtoms
