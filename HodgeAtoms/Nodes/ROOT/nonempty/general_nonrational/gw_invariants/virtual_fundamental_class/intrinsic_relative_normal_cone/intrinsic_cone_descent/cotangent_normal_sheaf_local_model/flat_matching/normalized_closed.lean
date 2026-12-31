module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.truncation_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.truncation_base_change.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.derivedPullbackTopHomologyMap.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.pullback_top_homology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.homologyToSingleAddEquiv.api
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
import TauCeti.Algebra.Homology.DerivedCategory.TStructure
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.truncation.normalized
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.kernel_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.relative_cech_augmentation_pullback_face_cartesian.point_ext
public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite HomologicalComplex
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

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

theorem exists_normalizedClosedEndpoint
    (a : (ringedInverseImage g.geometric).obj A ⟶ A')
    (comm : (ringedInverseImage g.geometric).map φ ≫ g.structureMap = a ≫ φ')
    {e : (DerivedCategory.TStructure.t.truncGE (-1)).obj
        (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap φ)) ≅
      ((DerivedCategory.singleFunctor _ 0).obj (cotangentKernelInQuotientRing φ))⟦(1 : ℤ)⟧}
    [IsIso (ringedToposCotangentMap φ φ' g a comm)]
    (he : isCotangentConormalTruncation φ e) (hs : Sheaf.IsLocallySurjective φ')
    {M : SheafOfModules.{u + 1} (ringCatSheaf B)}
    (m : cotangentKernelInQuotientRing φ ≅ M)
    (closed : (DerivedCategory.TStructure.t.truncGE (-1)).obj
        (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap φ)) ≅
      ((DerivedCategory.singleFunctor _ 0).obj M)⟦(1 : ℤ)⟧)
    (hm : closed.hom = e.hom ≫ ((DerivedCategory.singleFunctor _ 0).map m.hom)⟦(1 : ℤ)⟧') :
    ∃ (e' : (DerivedCategory.TStructure.t.truncGE (-1)).obj
        (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap φ')) ≅
      ((DerivedCategory.singleFunctor _ 0).obj (cotangentKernelInQuotientRing φ'))⟦(1 : ℤ)⟧)
      (k : cotangentKernelInQuotientRing φ' ≅ (modulePullback B B' g).obj M),
      isCotangentConormalTruncation φ' e' ∧
      (∀ (V : C) (U : D) (p : (g.geometric.L.obj
          ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V))).obj.obj (op U))
        (s : (cotangentKernelInSourceRing φ).val.obj (op V))
        (s' : (cotangentKernelInSourceRing φ').val.obj (op U)),
        cotangentKernelSectionValue φ' s' =
            cotangentPulledBackRingSections g.geometric a p (cotangentKernelSectionValue φ s) →
          (k.hom.val.app (op U)).hom (cotangentKernelSectionClass φ' s') =
            modulePullbackPointValue g _ p ((m.hom.val.app (op V)).hom (cotangentKernelSectionClass φ s))) ∧
      ringedToposCotangentMap φ φ' g a comm ≫
        (DerivedCategory.TStructure.t.truncGEπ (-1)).app _ ≫ e'.hom ≫
        ((DerivedCategory.singleFunctor _ 0).map k.hom)⟦(1 : ℤ)⟧' ≫
        ((DerivedCategory.singleFunctors _).shiftIso 1 (-1) 0 (by simp)).hom.app
          ((modulePullback B B' g).obj M) =
      (ringedToposTotalLeftPullback B B' g).map (conormalTruncationMap closed) ≫
        ringedToposSinglePullbackComparison g (-1) M := by
  obtain ⟨e', he'⟩ := cotangentConormalTruncation_of_surj φ' hs
  obtain ⟨c, hc, hsq⟩ := exists_conormalKernelIso_of_cotangentMap φ φ' g a comm he he'
  let k := c.symm ≪≫ (modulePullback B B' g).mapIso m
  have ck : c.hom ≫ k.hom = (modulePullback B B' g).map m.hom := by simp [k]
  refine ⟨e', k, he', ?_, ?_⟩
  · intro V U p s s' h
    rw [← hc V U p s s' h]
    refine Eq.trans ?_ (modulePullbackPointValue_naturality g m.hom p
      (cotangentKernelSectionClass φ s))
    exact congrArg (fun z => (z.val.app (op U)).hom
      (modulePullbackPointValue g _ p (cotangentKernelSectionClass φ s))) ck
  · have hclosed := conormalTruncationMap_of_iso e closed (𝟙 _) m.hom (by simpa using hm)
    rw [Category.id_comp] at hclosed
    have hn := ((DerivedCategory.singleFunctors _).shiftIso 1 (-1) 0 (by simp)).hom.naturality k.hom
    dsimp only [Functor.comp_map] at hn
    erw [hn]
    rw [← Category.assoc e'.hom, ← Category.assoc ((DerivedCategory.TStructure.t.truncGEπ (-1)).app _)]
    erw [← conormalTruncationMap_def e']
    change ringedToposCotangentMap φ φ' g a comm ≫ conormalTruncationMap e' ≫
      (DerivedCategory.singleFunctor _ (-1)).map k.hom = _
    rw [← Category.assoc, hsq, hclosed, Functor.map_comp]
    simp only [Category.assoc]
    rw [singleComparison_naturality g (-1) m.hom, ← Functor.map_comp, ck]

end HodgeAtoms.Stack
