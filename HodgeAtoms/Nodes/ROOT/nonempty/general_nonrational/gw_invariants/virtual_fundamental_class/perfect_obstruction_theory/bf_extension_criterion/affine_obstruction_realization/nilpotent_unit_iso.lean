module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_etale_ring_equiv
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.chart_etale_object_data
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.comparison_functor
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.split_etale_ideal.section_pair_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.split_etale_ideal.inverse_image_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.split_etale_ideal.direct_image_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_inverse_direct_adjunction.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_scheme_chart_dense_subsite
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.comparison_dense_subsite_public.schemeEtaleComparison_denseSubsite
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.comparison_functor.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_presheaf_restriction.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_functor.api
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.TopologicalInvarianceThickening
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.TopologicalInvarianceCohomology
import StacksFrontier.CategoryTheory.Sites.Topos.ToposReplacement
import TauCeti.AlgebraicGeometry.Sites.Etale.Pullback
import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation.api
import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation.api.representedGlobalSectionsEvaluation_transport
import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.inverse_image_sections_locally_pulled_back
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.square_zero_etale_kernel
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.scheme_etale_case_finite_interval_single.direct_image_eval

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open CategoryTheory.Sheaf
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false in
local notation "SchemeDM" T:max =>
  algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)

set_option quotPrecheck false in
local notation "Jet" T:max => etaleTopology (StackInGroupoids.toSchPseudofunctor (schemeStack T))

/-- For a surjective closed immersion of schemes, the unit of the
inverse-image/direct-image adjunction of the induced morphism of étale topoi is an
isomorphism on every sheaf of rings. Retraction-free form of
`thickening_ringedInverseImage_unit_isIso`: the base change functor is a dense subsite of
the étale site by topological invariance, so restriction of sheaves along it is an
equivalence. -/
theorem thickening_ringedInverseImage_unit_isIso_of_surjective {S S' : Scheme.{u}} (i : S ⟶ S')
    [IsClosedImmersion i] (hi : Function.Surjective i.base)
    (A : Sheaf (Jet S') CommRingCat.{u + 1}) :
    IsIso ((RingedToposMorphism.ringedInverseDirectAdjunction
      (inducedEtaleGeometricMorphism (schemeStackMap i) (SchemeDM S') (SchemeDM S))).unit.app
        A) := by
  haveI hUH := Stacks.Etale.universalHomeomorphism_of_isClosedImmersion_of_surjective i hi
  haveI : (Scheme.Hom.smallEtaleBaseChange i).IsDenseSubsite S'.smallEtaleTopology
      S.smallEtaleTopology :=
    Stacks.EtaleCohomology.isDenseSubsite_of_universalHomeomorphism i
  let geom := inducedEtaleGeometricMorphism (schemeStackMap i) (SchemeDM S') (SchemeDM S)
  let F : (T : Scheme.{u}) → T.Etale ⥤
      AlgebraicSpaceEtaleObject (schemeStack T).toSchPseudofunctor := fun T =>
    schemeEtaleComparisonFunctor T ⋙ inducedFunctor
      (fun Q : SchemeChartEtaleObjectData (schemeStack T).toSchPseudofunctor => Q.object)
  have hdense : ∀ T : Scheme.{u}, (F T).IsDenseSubsite T.smallEtaleTopology (Jet T) := by
    intro T
    have : (schemeEtaleComparisonFunctor T).IsDenseSubsite T.smallEtaleTopology
        (schemeObjectSite (schemeStack T).toSchPseudofunctor) :=
      schemeEtaleComparison_denseSubsite T
    have : (inducedFunctor
        (fun Q : SchemeChartEtaleObjectData (schemeStack T).toSchPseudofunctor =>
          Q.object)).IsDenseSubsite (schemeObjectSite (schemeStack T).toSchPseudofunctor)
        (Jet T) :=
      schemeChartsDense (AlgSpace.ofScheme.obj T)
    exact Stacks.CategoryTheory.Functor.isDenseSubsite_comp T.smallEtaleTopology
      (schemeObjectSite (schemeStack T).toSchPseudofunctor) (Jet T)
      (schemeEtaleComparisonFunctor T)
      (inducedFunctor (fun Q : SchemeChartEtaleObjectData (schemeStack T).toSchPseudofunctor =>
        Q.object))
  have := hdense S
  have := hdense S'
  have : (F S).IsContinuous S.smallEtaleTopology (Jet S) :=
    inferInstance
  have : (F S').IsContinuous S'.smallEtaleTopology (Jet S') :=
    inferInstance
  have hF : ((F S).sheafPushforwardContinuous (Type (u + 1)) S.smallEtaleTopology
      (Jet S)).IsEquivalence := inferInstance
  have hF' : ((F S').sheafPushforwardContinuous (Type (u + 1)) S'.smallEtaleTopology
      (Jet S')).IsEquivalence := inferInstance
  -- evaluation at universal section pairs identifies direct image with base change
  have hR : geom.R.IsEquivalence := by
    obtain ⟨pt, hpt, -, hbij⟩ :=
      inducedEtaleInverseImage_points (schemeStackMap i) (SchemeDM S') (SchemeDM S)
    have hs : ∀ E : S'.Etale, ∃ s : (sectionPairPresheaf (schemeStackMap i) ((F S').obj E)
          (SchemeDM S') (SchemeDM S)).obj (op ((F S).obj (i.smallEtaleBaseChange.obj E))),
        s.1 = AlgSpace.ofScheme.map (pullback.fst E.hom i) ∧
          ∀ W : AlgebraicSpaceEtaleObject (schemeStack S).toSchPseudofunctor,
            Function.Bijective (fun a : W ⟶ (F S).obj (i.smallEtaleBaseChange.obj E) =>
              (sectionPairPresheaf (schemeStackMap i) ((F S').obj E) (SchemeDM S')
                (SchemeDM S)).map a.op s) := by
      intro E
      obtain ⟨⟨s, hs⟩, huniv⟩ := schemeChart_sectionPair_universal i E
        (i.smallEtaleBaseChange.obj E) (pullback.fst E.hom i) (IsPullback.of_hasPullback E.hom i)
      exact ⟨s, hs, huniv s hs⟩
    choose s hs hu using hs
    have hp : ∀ {E₁ E₂ : S'.Etale} (k : E₁ ⟶ E₂),
        (geom.L.obj ((presheafToSheaf (Jet S') (Type (u + 1))).obj
            (yoneda.obj ((F S').obj E₂)))).obj.map
            ((F S).map (i.smallEtaleBaseChange.map k)).op (pt _ _ (s E₂)) =
          (geom.L.map ((presheafToSheaf (Jet S') (Type (u + 1))).map
            (yoneda.map ((F S').map k)))).hom.app
              (op ((F S).obj (i.smallEtaleBaseChange.obj E₁))) (pt _ _ (s E₁)) := by
      intro E₁ E₂ k
      have hpair : (sectionPairPresheaf (schemeStackMap i) ((F S').obj E₂) (SchemeDM S')
            (SchemeDM S)).map ((F S).map (i.smallEtaleBaseChange.map k)).op (s E₂) =
          ((sectionPairFunctor (schemeStackMap i) (SchemeDM S') (SchemeDM S)).map
            ((F S').map k)).hom.app _ (s E₁) := by
        refine schemeSectionPair_ext i _ _ _ _ ?_
        refine (sectionPairPresheaf_map_fst _ _ _ _ _ _).trans
          (Eq.trans ?_ (sectionPairFunctor_map_fst _ _ _ _ _ _).symm)
        rw [hs, hs]
        change AlgSpace.ofScheme.map (i.smallEtaleBaseChange.map k).left ≫
            AlgSpace.ofScheme.map (pullback.fst E₂.hom i) =
          AlgSpace.ofScheme.map (pullback.fst E₁.hom i) ≫ AlgSpace.ofScheme.map k.left
        exact (AlgSpace.ofScheme.map_comp _ _).symm.trans
          ((congrArg AlgSpace.ofScheme.map (i.smallEtaleBaseChange_map_left_fst k)).trans
            (AlgSpace.ofScheme.map_comp _ _))
      exact hpt _ _ _ _ ((F S').map k) ((F S).map (i.smallEtaleBaseChange.map k))
        (s E₂) (s E₁) hpair
    exact geometricMorphism_directImage_isEquivalence_of_points
      (J₀ := S'.smallEtaleTopology) (K₀ := S.smallEtaleTopology) geom (F S') (F S)
      i.smallEtaleBaseChange (fun E => pt _ _ (s E)) hp (fun E G => hbij _ _ (s E) (hu E) G)
  -- the unit of an adjunction with invertible right adjoint is invertible
  have : geom.L.IsEquivalence := geom.adj.isEquivalence_left_of_isEquivalence_right
  have : IsIso ((sheafCompose (Jet S') (forget CommRingCat.{u + 1})).map
      ((RingedToposMorphism.ringedInverseDirectAdjunction geom).unit.app A)) := by
    rw [RingedToposMorphism.ringedInverseDirectAdjunction_unit_forget]
    have := geom.adj.unit_isIso_of_L_fully_faithful
    exact NatIso.isIso_app_of_isIso _ _
  exact isIso_of_reflects_iso _ (sheafCompose (Jet S') (forget CommRingCat.{u + 1}))


set_option quotPrecheck false in
local notation "Morph" i:max =>
  inducedEtaleRingedToposMorphism (schemeStackMap i) (SchemeDM _) (SchemeDM _)

set_option quotPrecheck false in
local notation "Struct" T:max => structureSheafCommRing (schemeStack T).toSchPseudofunctor

/-- For a surjective closed immersion of schemes, the inverse-image
structure sheaf on the chart of a cartesian square of étale charts is the ring of
functions of the thickened chart, compatibly with the structure map and naturally in the
square. Retraction-free form of `thickening_chartRingEquiv`. -/
theorem thickening_chartRingEquiv_of_surjective {S S' : Scheme.{u}} (i : S ⟶ S')
    [IsClosedImmersion i] (hi : Function.Surjective i.base) :
    ∃ r : ∀ (A' A : Scheme.{u}) (u' : A' ⟶ S') (v : A ⟶ S) [Etale u'] [Etale v] (c : A ⟶ A'),
        IsPullback c v u' i →
        (Γ(A', ⊤) ≃+*
          ((ringedInverseImage (Morph i).geometric).obj (Struct S')).obj.obj
            (op (schemeEtaleObj S v))),
      (∀ (A' A : Scheme.{u}) (u' : A' ⟶ S') (v : A ⟶ S) [Etale u'] [Etale v] (c : A ⟶ A')
          (h : IsPullback c v u' i) (a : Γ(A', ⊤)),
        (Morph i).structureMap.hom.app (op (schemeEtaleObj S v)) (r A' A u' v c h a) =
          schemeEtaleRingEquiv S v (c.appTop a)) ∧
      ∀ (A'₁ A₁ : Scheme.{u}) (u'₁ : A'₁ ⟶ S') (v₁ : A₁ ⟶ S) [Etale u'₁] [Etale v₁]
        (c₁ : A₁ ⟶ A'₁) (h₁ : IsPullback c₁ v₁ u'₁ i)
        (A'₂ A₂ : Scheme.{u}) (u'₂ : A'₂ ⟶ S') (v₂ : A₂ ⟶ S) [Etale u'₂] [Etale v₂]
        (c₂ : A₂ ⟶ A'₂) (h₂ : IsPullback c₂ v₂ u'₂ i)
        (k' : Scheme.Etale.mk u'₁ ⟶ Scheme.Etale.mk u'₂)
        (k : Scheme.Etale.mk v₁ ⟶ Scheme.Etale.mk v₂), c₁ ≫ k'.left = k.left ≫ c₂ →
        ∀ a : Γ(A'₂, ⊤),
          ((ringedInverseImage (Morph i).geometric).obj (Struct S')).obj.map
              ((inducedFunctor (fun Q : SchemeChartEtaleObjectData
                  (schemeStack S).toSchPseudofunctor => Q.object)).map
                ((schemeEtaleComparisonFunctor S).map k)).op
              (r A'₂ A₂ u'₂ v₂ c₂ h₂ a) =
            r A'₁ A₁ u'₁ v₁ c₁ h₁ (k'.left.appTop a) := by
  let geom := inducedEtaleGeometricMorphism (schemeStackMap i) (SchemeDM S') (SchemeDM S)
  obtain ⟨pt, hpt, hβ, hbij⟩ :=
    inducedEtaleInverseImage_points (schemeStackMap i) (SchemeDM S') (SchemeDM S)
  have hunit := thickening_ringedInverseImage_unit_isIso_of_surjective i hi (Struct S')
  let adj := RingedToposMorphism.ringedInverseDirectAdjunction geom
  -- the universal section pair of a cartesian square
  have hs : ∀ (A' A : Scheme.{u}) (u' : A' ⟶ S') (v : A ⟶ S) [Etale u'] [Etale v] (c : A ⟶ A'),
      IsPullback c v u' i →
      ∃ s : (sectionPairPresheaf (schemeStackMap i) (schemeEtaleObj S' u') (SchemeDM S')
          (SchemeDM S)).obj (op (schemeEtaleObj S v)),
        s.1 = AlgSpace.ofScheme.map c ∧
        ∀ W : AlgebraicSpaceEtaleObject (schemeStack S).toSchPseudofunctor,
          Function.Bijective (fun a : W ⟶ schemeEtaleObj S v =>
            (sectionPairPresheaf (schemeStackMap i) (schemeEtaleObj S' u') (SchemeDM S')
              (SchemeDM S)).map a.op s) := by
    intro A' A u' v _ _ c h
    obtain ⟨⟨s, hs⟩, huniv⟩ := schemeChart_sectionPair_universal i (Scheme.Etale.mk u')
      (Scheme.Etale.mk v) c h
    exact ⟨s, hs, huniv s hs⟩
  choose s hs hu using hs
  let p := fun (A' A : Scheme.{u}) (u' : A' ⟶ S') (v : A ⟶ S) [Etale u'] [Etale v] (c : A ⟶ A')
      (h : IsPullback c v u' i) =>
    pt (schemeEtaleObj S' u') (schemeEtaleObj S v) (s A' A u' v c h)
  let res := fun (A' A : Scheme.{u}) (u' : A' ⟶ S') (v : A ⟶ S) [Etale u'] [Etale v] (c : A ⟶ A')
      (h : IsPullback c v u' i) =>
    cotangentPulledBackRingSections geom (A := Struct S') (𝟙 _) (p A' A u' v c h)
  have hres : ∀ (A' A : Scheme.{u}) (u' : A' ⟶ S') (v : A ⟶ S) [Etale u'] [Etale v] (c : A ⟶ A')
      (h : IsPullback c v u' i) (x : (Struct S').obj.obj (op (schemeEtaleObj S' u'))),
      res A' A u' v c h x =
        evaluateDirectImageSection geom
          (F := (sheafCompose _ (forget CommRingCat.{u + 1})).obj
            ((ringedInverseImage geom).obj (Struct S')))
          (p A' A u' v c h) ((adj.unit.app (Struct S')).hom.app _ x) := by
    intro A' A u' v _ _ c h x
    refine (evaluateDirectImageSection_ring geom (𝟙 _) (p A' A u' v c h) x).symm.trans ?_
    rw [Adjunction.homEquiv_id]
  have hbijres : ∀ (A' A : Scheme.{u}) (u' : A' ⟶ S') (v : A ⟶ S) [Etale u'] [Etale v]
      (c : A ⟶ A') (h : IsPullback c v u' i), Function.Bijective (res A' A u' v c h) := by
    intro A' A u' v _ _ c h
    have hfun : ⇑(res A' A u' v c h) =
        (fun y => evaluateDirectImageSection geom
          (F := (sheafCompose _ (forget CommRingCat.{u + 1})).obj
            ((ringedInverseImage geom).obj (Struct S'))) (p A' A u' v c h) y) ∘
        (fun x => (adj.unit.app (Struct S')).hom.app (op (schemeEtaleObj S' u')) x) :=
      funext fun x => hres A' A u' v c h x
    rw [hfun]
    refine (hbij _ _ (s A' A u' v c h) (hu A' A u' v c h) _).comp ?_
    have : IsIso ((adj.unit.app (Struct S')).hom.app (op (schemeEtaleObj S' u'))) := by
      have : IsIso (adj.unit.app (Struct S')) := hunit
      exact NatIso.isIso_app_of_isIso ((sheafToPresheaf _ _).map (adj.unit.app (Struct S'))) _
    exact ConcreteCategory.bijective_of_isIso _
  refine ⟨fun A' A u' v _ _ c h => (schemeEtaleRingEquiv S' u').trans
    (RingEquiv.ofBijective (res A' A u' v c h) (hbijres A' A u' v c h)), ?_, ?_⟩
  · intro A' A u' v _ _ c h a
    change (Morph i).structureMap.hom.app _ (res A' A u' v c h (schemeEtaleRingEquiv S' u' a)) = _
    have h2 := (ringedInverseImage_sections_locally_pulledBack geom (Struct S')).2
      (Morph i).structureMap (p A' A u' v c h) (schemeEtaleRingEquiv S' u' a)
    refine h2.symm.trans ?_
    refine (evaluateDirectImageSection_ring geom (Morph i).structureMap (p A' A u' v c h)
      _).symm.trans ?_
    have hstr : adj.homEquiv _ _ (Morph i).structureMap =
        structureSheafRingMap (schemeStackMap i) (SchemeDM S') (SchemeDM S) :=
      Equiv.apply_symm_apply _ _
    rw [hstr, schemeEtaleRingEquiv_apply, schemeEtaleRingEquiv_apply]
    refine (hβ _ _ (s A' A u' v c h) _).trans (congrArg _ ?_)
    rw [hs, AlgSpace.ofScheme_map_hom]
    exact representedGlobalSectionsEvaluation_transport _ _ c a
  · intro A'₁ A₁ u'₁ v₁ _ _ c₁ h₁ A'₂ A₂ u'₂ v₂ _ _ c₂ h₂ k' k hk a
    let F := fun T : Scheme.{u} => schemeEtaleComparisonFunctor T ⋙ inducedFunctor
      (fun Q : SchemeChartEtaleObjectData (schemeStack T).toSchPseudofunctor => Q.object)
    have hpair : (sectionPairPresheaf (schemeStackMap i) (schemeEtaleObj S' u'₂) (SchemeDM S')
          (SchemeDM S)).map ((F S).map k).op (s A'₂ A₂ u'₂ v₂ c₂ h₂) =
        ((sectionPairFunctor (schemeStackMap i) (SchemeDM S') (SchemeDM S)).map
          ((F S').map k')).hom.app (op (schemeEtaleObj S v₁)) (s A'₁ A₁ u'₁ v₁ c₁ h₁) := by
      refine schemeSectionPair_ext i _ _ _ _ ?_
      refine (sectionPairPresheaf_map_fst _ _ _ _ _ _).trans
        (Eq.trans ?_ (sectionPairFunctor_map_fst _ _ _ _ _ _).symm)
      rw [hs, hs]
      exact (AlgSpace.ofScheme.map_comp _ _).symm.trans
        ((congrArg AlgSpace.ofScheme.map hk.symm).trans (AlgSpace.ofScheme.map_comp _ _))
    have h1 := hpt _ _ _ _ ((F S').map k') ((F S).map k) (s A'₂ A₂ u'₂ v₂ c₂ h₂)
      (s A'₁ A₁ u'₁ v₁ c₁ h₁) hpair
    have h2 : (Struct S').obj.map ((F S').map k').op (schemeEtaleRingEquiv S' u'₂ a) =
        schemeEtaleRingEquiv S' u'₁ (k'.left.appTop a) :=
      schemeEtaleRingEquiv_restrict ((F S').map k') k'.left
        (schemeEtaleComparisonFunctor_map_φ S' k') a
    have h3 := cotangentPulledBackRingSections_id_map_restrict (J := etaleTopology _)
      (K := etaleTopology _) geom (A := Struct S') ((F S).map k) ((F S').map k')
      (p A'₂ A₂ u'₂ v₂ c₂ h₂) (p A'₁ A₁ u'₁ v₁ c₁ h₁) h1 (schemeEtaleRingEquiv S' u'₂ a)
    exact h3.trans (congrArg (res A'₁ A₁ u'₁ v₁ c₁ h₁) h2)

end HodgeAtoms.Stack
