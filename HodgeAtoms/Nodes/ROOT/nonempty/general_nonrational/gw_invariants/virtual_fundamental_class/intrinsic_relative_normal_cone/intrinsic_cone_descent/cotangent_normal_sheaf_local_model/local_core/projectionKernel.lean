module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.truncation_base_change.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.homologyToSingleAddEquiv.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.conormal_hom_ext
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.cotangent_map_cycle_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.cotangent_conormal_homology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.relative_cech_augmentation_pullback_face_cartesian.point_ext
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.derivedPullbackTopHomologyMap.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.pullback_top_homology
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
import TauCeti.Algebra.Homology.DerivedCategory.TStructure
public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite HomologicalComplex
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack.CotangentLocal

universe u
variable {C D : Type (u + 1)} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
  [HasSheafify J AddCommGrpCat.{u + 1}] [J.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
  [HasSheafify K AddCommGrpCat.{u + 1}] [K.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
  {A B : Sheaf J CommRingCat.{u + 1}} {A' B' : Sheaf K CommRingCat.{u + 1}}
  (φ : A ⟶ B) (φ' : A' ⟶ B') (g : RingedToposMorphism B B')

variable [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf B))]
  [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf B'))]

/-- A coefficient square on the derived closed projections determines the images of pulled ideal sections. -/
theorem conormalProjection_kernelSections
    (a : (ringedInverseImage g.geometric).obj A ⟶ A')
    (comm : (ringedInverseImage g.geometric).map φ ≫ g.structureMap = a ≫ φ')
    {e : (DerivedCategory.TStructure.t.truncGE (-1)).obj
        (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap φ)) ≅
      ((DerivedCategory.singleFunctor _ 0).obj (cotangentKernelInQuotientRing φ))⟦(1 : ℤ)⟧}
    {e' : (DerivedCategory.TStructure.t.truncGE (-1)).obj
        (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap φ')) ≅
      ((DerivedCategory.singleFunctor _ 0).obj (cotangentKernelInQuotientRing φ'))⟦(1 : ℤ)⟧}
    (he : isCotangentConormalTruncation φ e) (he' : isCotangentConormalTruncation φ' e') 
    {M : SheafOfModules.{u+1} (ringCatSheaf B)}
    {M' : SheafOfModules.{u+1} (ringCatSheaf B')}
    (i : cotangentKernelInQuotientRing φ ≅ M) (i' : cotangentKernelInQuotientRing φ' ≅ M')
    (k : (modulePullback B B' g).obj M ⟶ M')
    (hk : ringedToposCotangentMap φ φ' g a comm ≫ conormalTruncationMap e' ≫
        (DerivedCategory.singleFunctor _ (-1)).map i'.hom =
      (ringedToposTotalLeftPullback B B' g).map (conormalTruncationMap e) ≫
        ringedToposSinglePullbackComparison g (-1) _ ≫
        (DerivedCategory.singleFunctor _ (-1)).map ((modulePullback B B' g).map i.hom ≫ k))
    {V : C} {U : D} (p : (g.geometric.L.obj
      ((presheafToSheaf J (Type (u+1))).obj (yoneda.obj V))).obj.obj (op U))
    (s : (cotangentKernelInSourceRing φ).val.obj (op V)) :
    ∃ s' : (cotangentKernelInSourceRing φ').val.obj (op U),
      cotangentKernelSectionValue φ' s' =
        cotangentPulledBackRingSections g.geometric a p (cotangentKernelSectionValue φ s) ∧
      (k.val.app (op U)).hom (modulePullbackPointValue g M p
        ((i.hom.val.app (op V)).hom (cotangentKernelSectionClass φ s))) =
        (i'.hom.val.app (op U)).hom (cotangentKernelSectionClass φ' s') := by
  have hz : φ'.hom.app (op U)
      (cotangentPulledBackRingSections g.geometric a p (cotangentKernelSectionValue φ s)) = 0 := by
    have h := congrArg (fun r => r (cotangentKernelSectionValue φ s))
      (cotangentPulledBackRingSections_square g.geometric φ φ' a g.structureMap comm p)
    exact h.trans ((congrArg (cotangentPulledBackRingSections g.geometric g.structureMap p)
      (map_cotangentKernelSectionValue φ s)).trans (map_zero _))

  obtain ⟨s', hs⟩ := exists_kernelSection_of_eq_zero φ' _ hz
  refine ⟨s', hs, ?_⟩
  obtain ⟨c, hc, eq⟩ := exists_conormalTruncationMap_baseChange φ φ' g a comm he he'
  have hK := isLE_of_conormalTruncation e
  have hF := (derivedPullbackTopHomology_isIso g _ (-1) hK).choose
  have hi : IsIso (homologyToSingleAddEquiv _ (-1) hK _ (conormalTruncationMap e)) := by
    rw [homologyToSingleAddEquiv_apply, conormalTruncationMap_def, Functor.map_comp, Functor.map_comp]
    have : IsIso ((DerivedCategory.homologyFunctor _ (-1)).map
        ((DerivedCategory.TStructure.t.truncGEπ (-1)).app
          (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap.{u+1} φ)))) :=
      DerivedCategory.isIso_homologyFunctor_map_truncGEπ_app _ le_rfl
    infer_instance
  rw [← Category.assoc, eq, Category.assoc, Category.assoc, ← Functor.map_comp,
      ← Category.assoc, ← Category.assoc _ (ringedToposSinglePullbackComparison _ _ _) _] at hk
  have heq := congrArg (homologyToSingleAddEquiv _ (-1) hF _) hk
  rw [homologyToSingleAddEquiv_comp_single, homologyToSingleAddEquiv_comp_single,
    homologyToSingleAddEquiv_pullback g (-1) hK hF] at heq
  have h : c ≫ i'.hom = (modulePullback B B' g).map i.hom ≫ k := (cancel_epi _).mp heq
  rw [← modulePullbackPointValue_naturality, ← hc V U p s s' hs]
  exact congrArg (fun l => (l.val.app (op U)).hom
    (modulePullbackPointValue g _ p (cotangentKernelSectionClass φ s))) h.symm
end HodgeAtoms.Stack.CotangentLocal
