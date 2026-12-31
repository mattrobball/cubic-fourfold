module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_morphism.api

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.relative_obstruction_base_change_compatibility
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.BehrendFantechiConeWitness
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.quotientPart
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_pullbackMap
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.conormal_frame
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_point_sieve.chart_square
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.f_side_presentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_etalePullbackComparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stackFiniteLocallyFree_etalePullbackComparison_basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_to_etale_pullback_iso
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.basic_section_pullback
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_square_points.api
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.dual_terms_etale.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.relative_cech_identity_chart_comparison.chart_function_linear
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.relative_cech_augmentation_pullback_face_cartesian.point_ext
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.evaluateSheafDualSection.point_value
public section

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces MonoidalCategory
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)
open HomologicalComplex

namespace HodgeAtoms.Stack

set_option quotPrecheck false in
local notation "Mod(" X ")" => SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing X))

attribute [local instance] smallEtaleHasDerivedCategory etaleSite_hasPullbacks

variable {X S : StackInGroupoids.{0}} {p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
  {X' S' : StackInGroupoids.{0}} {p' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
  {g : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor} {i : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
  {e : g ≫ p ≅ p' ≫ i}

/-- A single compatible section pulls back with its prescribed chart value
and the dual pairing is transported by the map of rings. -/
theorem EmbeddingChartMorphism.chartDualSection_pullback (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    {K : DerivedCategory Mod(X.toSchPseudofunctor)} (P : GlobalTwoTermPresentation X hX K)
    (N : StackFiniteLocallyFreeModule X)
    (dualIso : (SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj
      (stackFiniteLocallyFree_toEtale N) ≅ P.neg.dual)
    {W : RelativeConeEmbeddingChart p} {W' : RelativeConeEmbeddingChart p'}
    (sq : EmbeddingChartMorphism (g := g) (i := i) e W W')
    (t : ModuleCat.sectionsSubmodule (etaleSectionsFunctor N.carrier (normalSheafChartEtaleObject W).object)) :
  let Z₁ := (normalSheafChartEtaleObject W).object
  let Z₂ := (normalSheafChartEtaleObject W').object
  let u : (sectionPairPresheaf g Z₁ hX hX').obj (op Z₂) :=
    ⟨AlgSpace.ofScheme.map sq.h, Bicategory.whiskerRightIso (B := SchPseudofunctor.{0})
      (eqToIso (schemeStackMap_def sq.h).symm) W.toSource ≪≫ sq.c₁.symm⟩
  let Y₂ := (Sheaf.modulePullback _ _ (inducedEtaleRingedToposMorphism g hX hX')).obj P.neg
  let N₂ := stackFiniteLocallyFree_pullback g N
  let dual₂ := dualTermIso hX hX' g N P.neg P.neg_locallyFree dualIso
  let φ := inducedEtaleRingedToposMorphism g hX hX'
  let q := (sectionPairsToEtaleInverseImage hX hX' g Z₁).hom.app (op Z₂) u
  let c := cotangentPulledBackRingSections φ.geometric φ.structureMap q
  ∃ t' : ModuleCat.sectionsSubmodule (etaleSectionsFunctor N₂.carrier Z₂),
    t'.1 (Functor.elementsMk Z₂.V.obj (op W'.U) (𝟙 W'.U)) =
      N.carrier.val.map sq.pointMap.op (t.1 (Functor.elementsMk Z₁.V.obj (op W.U) (𝟙 W.U))) ∧
    ∀ y : P.neg.val.obj (op Z₁),
      evaluateSheafDualSection _ Y₂ Z₂ (etaleSectionPullbackPub g hX hX' P.neg Z₁ Z₂ u y)
        (dual₂.hom.val.app (op Z₂) (stackFiniteLocallyFree_toEtaleSection N₂ (op Z₂) t')) =
      c (evaluateSheafDualSection _ P.neg Z₁ y
        (dualIso.hom.val.app (op Z₁) (stackFiniteLocallyFree_toEtaleSection N (op Z₁) t))) := by
  intro Z₁ Z₂ u Y₂ N₂ dual₂ φ q c
  let t' : ModuleCat.sectionsSubmodule (etaleSectionsFunctor N₂.carrier Z₂) :=
    stackFiniteLocallyFree_etalePullbackSection g hX hX' N Z₁ t Z₂ u
  refine ⟨t', ?_, ?_⟩
  · let j₁ : Z₁.V.obj.Elements := Functor.elementsMk Z₁.V.obj (op W.U) (𝟙 W.U)
    let j₂ : Z₂.V.obj.Elements := Functor.elementsMk Z₂.V.obj (op W'.U) (𝟙 W'.U)
    let j₁' : Z₁.V.obj.Elements := (NatTrans.mapElements u.1.hom).obj j₂
    let a_j : (Pseudofunctor.CoGrothendieck.map g).obj (etaleElemToCoGroth Z₂ j₂) ⟶
        etaleElemToCoGroth Z₁ j₁' :=
      { base := 𝟙 j₂.1.unop
        fiber := (u.2.inv.as.app ⟨j₂.1⟩).toNatTrans.app (ULift.up (Discrete.mk j₂.2)) ≫
          (X.toSchPseudofunctor.mapId ⟨j₂.1⟩).inv.toNatTrans.app _ }
    let α : j₁ ⟶ j₁' := ⟨sq.h.op, (Category.comp_id sq.h).trans (Category.id_comp sq.h).symm⟩
    have ht' : t'.1 j₂ = N.carrier.val.presheaf.map a_j.op (t.1 j₁') :=
      stackFiniteLocallyFree_etalePullbackSection_apply g hX hX' N Z₁ t Z₂ u j₂
    have htα : t.1 j₁' = N.carrier.val.presheaf.map (etaleElemHomToCoGroth Z₁ α).op (t.1 j₁) := by
      have h2 : (ConcreteCategory.hom ((etaleSectionsFunctor N.carrier Z₁ ⋙
          CategoryTheory.forget _).map α)) (t.1 j₁) = t.1 j₁' := t.2 α
      exact h2.symm
    have hcomp : a_j ≫ etaleElemHomToCoGroth Z₁ α = sq.pointMap := by
      obtain ⟨β, hsq⟩ := sq.pointMap_as_pair
      have huniq : ∀ (y : (schemeStack W.U).toSchPseudofunctor.CoGrothendieck)
          (v₁ v₂ : y ⟶ ⟨W.U, ULift.up (Discrete.mk (𝟙 W.U))⟩), v₁ = v₂ := by
        intro y v₁ v₂
        have hb : v₁.base = v₂.base := by
          have hv₁ : y.fiber.down.as = v₁.base ≫ 𝟙 W.U := Discrete.eq_of_hom v₁.fiber
          have hv₂ : y.fiber.down.as = v₂.base ≫ 𝟙 W.U := Discrete.eq_of_hom v₂.fiber
          exact (Category.comp_id v₁.base).symm.trans
            (hv₁.symm.trans (hv₂.trans (Category.comp_id v₂.base)))
        refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ hb ?_
        exact Subsingleton.elim (α := y.fiber.down ⟶ Discrete.mk (v₁.base ≫ 𝟙 W.U)) _ _
      have hwhisker : ∀ {h₁ h₂ : (schemeStack W'.U).toSchPseudofunctor ⟶
            (schemeStack W.U).toSchPseudofunctor}
          (hh : h₁ = h₂)
          (c : ((show (schemeStack W'.U).toSchPseudofunctor ⟶ X'.toSchPseudofunctor from
              W'.toSource) ≫ g) ≅
            (h₂ ≫ (show (schemeStack W.U).toSchPseudofunctor ⟶ X.toSchPseudofunctor from
              W.toSource)))
          (β' : (⟨W'.U, (h₂.app ⟨op W'.U⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 W'.U)))⟩ :
              (schemeStack W.U).toSchPseudofunctor.CoGrothendieck) ⟶
              ⟨W.U, ULift.up (Discrete.mk (𝟙 W.U))⟩)
          (fα : (⟨W'.U, (h₁.app ⟨op W'.U⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 W'.U)))⟩ :
              (schemeStack W.U).toSchPseudofunctor.CoGrothendieck) ⟶
              ⟨W.U, ULift.up (Discrete.mk (𝟙 W.U))⟩),
          ({ base := 𝟙 W'.U
             fiber := (((Bicategory.whiskerRightIso (B := SchPseudofunctor.{0})
                (eqToIso hh) W.toSource ≪≫ c.symm).inv.as.app ⟨op W'.U⟩).toNatTrans.app
                  (ULift.up (Discrete.mk (𝟙 W'.U)))) ≫
                (X.toSchPseudofunctor.mapId ⟨op W'.U⟩).inv.toNatTrans.app _ } :
            (Pseudofunctor.CoGrothendieck.map g).obj W'.point ⟶
              (Pseudofunctor.CoGrothendieck.map W.toSource).obj
                ⟨W'.U, (h₁.app ⟨op W'.U⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 W'.U)))⟩) ≫
            (Pseudofunctor.CoGrothendieck.map W.toSource).map fα =
          (Pseudofunctor.CoGrothendieck.ι X.toSchPseudofunctor W'.U).map
            ((c.hom.as.app ⟨op W'.U⟩).toNatTrans.app (ULift.up (Discrete.mk (𝟙 W'.U)))) ≫
            (Pseudofunctor.CoGrothendieck.map W.toSource).map β' := by
        intro h₁ h₂ hh c β' fα
        cases hh
        rw [huniq _ fα β']
        congr 1
        refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
        simp [Bicategory.whiskerRightIso]
        erw [eqToHom_refl, Category.comp_id]
        rfl
      exact (hwhisker (h₁ := Pseudofunctor.ofPresheafMap (yoneda.map sq.h))
          (h₂ := HodgeAtoms.schemeStackMap sq.h)
          (schemeStackMap_def sq.h).symm sq.c₁ β
          ⟨sq.h, homOfEq Z₁.V.obj α.2.symm⟩).trans hsq.symm
    rw [ht', htα]
    have hmap : N.carrier.val.presheaf.map a_j.op
        (N.carrier.val.presheaf.map (etaleElemHomToCoGroth Z₁ α).op (t.1 j₁)) =
        N.carrier.val.presheaf.map (a_j ≫ etaleElemHomToCoGroth Z₁ α).op (t.1 j₁) := by
      exact (PresheafOfModules.map_comp_apply N.carrier.val (etaleElemHomToCoGroth Z₁ α).op
        a_j.op (t.1 j₁)).symm
    rw [hmap, hcomp]
    rfl
  · intro y
    let M := (SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj
      (stackFiniteLocallyFree_toEtale N)
    let T := Sheaf.modulePullback (structureSheafCommRing X.toSchPseudofunctor)
      (structureSheafCommRing X'.toSchPseudofunctor) φ
    let _ : T.Monoidal := Sheaf.modulePullbackMonoidal
      (structureSheafCommRing X.toSchPseudofunctor)
      (structureSheafCommRing X'.toSchPseudofunctor) φ
    have _ : IsIso (stackFiniteLocallyFree_etalePullbackComparison g hX hX' N) :=
      stackFiniteLocallyFree_etalePullbackComparison_iso g hX hX' N
    have hdual : dual₂.hom =
        CategoryTheory.inv (stackFiniteLocallyFree_etalePullbackComparison g hX hX' N) ≫
          T.map dualIso.hom ≫ monoidalInternalDualComparison T P.neg :=
      dualTermIso_hom hX hX' g N P.neg P.neg_locallyFree dualIso
    have hcomp_basic :
        ((CategoryTheory.inv (stackFiniteLocallyFree_etalePullbackComparison g hX hX' N)).val.app
          (op Z₂)).hom (stackFiniteLocallyFree_toEtaleSection N₂ (op Z₂) t') =
        stackFiniteLocallyFree_etalePullbackBasicSection g hX hX' N Z₁ t Z₂ u := by
      rw [← stackFiniteLocallyFree_etalePullbackComparison_basic g hX hX' N Z₁ t Z₂ u]
      have hinv := congrArg (fun α : T.obj M ⟶ T.obj M =>
        (α.val.app (op Z₂)).hom
          (stackFiniteLocallyFree_etalePullbackBasicSection g hX hX' N Z₁ t Z₂ u))
        (IsIso.hom_inv_id (stackFiniteLocallyFree_etalePullbackComparison g hX hX' N))
      rw [SheafOfModules.comp_val, PresheafOfModules.comp_app, ModuleCat.hom_comp,
        SheafOfModules.id_val, PresheafOfModules.id_app, ModuleCat.hom_id] at hinv
      exact hinv
    have hbasic_eq :
        stackFiniteLocallyFree_etalePullbackBasicSection g hX hX' N Z₁ t Z₂ u =
        modulePullbackPointValue φ M q
          (show M.val.obj (op Z₁) from stackFiniteLocallyFree_toEtaleSection N (op Z₁) t) :=
      (stackFiniteLocallyFree_etalePullbackBasicSection_eq_etaleSectionPullbackPub g hX hX' N Z₁ t Z₂ u).trans
        (etaleSectionPullbackPub_eq_pointValue g hX hX' M Z₁ Z₂ u
          (show M.val.obj (op Z₁) from stackFiniteLocallyFree_toEtaleSection N (op Z₁) t))
    have happ :
        (dual₂.hom.val.app (op Z₂)).hom (stackFiniteLocallyFree_toEtaleSection N₂ (op Z₂) t') =
        ((monoidalInternalDualComparison T P.neg).val.app (op Z₂)).hom
          (modulePullbackPointValue φ P.neg.dual q
            ((dualIso.hom.val.app (op Z₁)).hom
              (show M.val.obj (op Z₁) from stackFiniteLocallyFree_toEtaleSection N (op Z₁) t))) := by
      have hcomp3 : ∀ {A B C D : SheafOfModules.{1}
            (ringCatSheaf (structureSheafCommRing X'.toSchPseudofunctor))}
          (f : A ⟶ B) (k : B ⟶ C) (l : C ⟶ D) (x : A.val.obj (op Z₂)),
          ((f ≫ k ≫ l).val.app (op Z₂)).hom x =
            (l.val.app (op Z₂)).hom ((k.val.app (op Z₂)).hom ((f.val.app (op Z₂)).hom x)) := by
        intro A B C D f k l x
        rfl
      have hstep1 :=
        (congrArg (fun α => (α.val.app (op Z₂)).hom (stackFiniteLocallyFree_toEtaleSection N₂ (op Z₂) t'))
          hdual).trans (hcomp3 _ _ _ _)
      refine hstep1.trans ?_
      rw [hcomp_basic, hbasic_eq]
      exact congrArg ((monoidalInternalDualComparison T P.neg).val.app (op Z₂)).hom
        (modulePullbackPointValue_naturality φ dualIso.hom q
          (show M.val.obj (op Z₁) from stackFiniteLocallyFree_toEtaleSection N (op Z₁) t))
    have hy : etaleSectionPullbackPub g hX hX' P.neg Z₁ Z₂ u y =
        modulePullbackPointValue φ P.neg q y :=
      etaleSectionPullbackPub_eq_pointValue g hX hX' P.neg Z₁ Z₂ u y
    rw [hy, happ]
    exact evaluateSheafDualSection_pointValue φ P.neg q y
      ((dualIso.hom.val.app (op Z₁)).hom
        (show M.val.obj (op Z₁) from stackFiniteLocallyFree_toEtaleSection N (op Z₁) t))

end HodgeAtoms.Stack
