module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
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
import StacksFrontier.CategoryTheory.Sites.Topos.ToposReplacement
import TauCeti.AlgebraicGeometry.Sites.Etale.Pullback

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

/-- For a surjective closed immersion of schemes admitting a retraction, the unit of
the inverse-image/direct-image adjunction of the induced morphism of étale topoi is an
isomorphism on every sheaf of rings. -/
theorem thickening_ringedInverseImage_unit_isIso {S S' : Scheme.{u}} (i : S ⟶ S')
    [IsClosedImmersion i] (hi : Function.Surjective i.base) (ρ : S' ⟶ S) (hρ : i ≫ ρ = 𝟙 S)
    (A : Sheaf (Jet S') CommRingCat.{u + 1}) :
    IsIso ((RingedToposMorphism.ringedInverseDirectAdjunction
      (inducedEtaleGeometricMorphism (schemeStackMap i) (SchemeDM S') (SchemeDM S))).unit.app
        A) := by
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
  -- base change along the thickening is an equivalence of étale sites
  have hpush : (i.smallEtalePushforward (Type (u + 1))).IsEquivalence := by
    let b := i.smallEtaleBaseChange
    let q := ρ.smallEtaleBaseChange
    have hb : b.IsEquivalence :=
      Stacks.Etale.etalePullback_isEquivalence_of_surjective_isClosedImmersion i hi
    have e₁ : q ⋙ b ≅ 𝟭 S.Etale :=
      (Scheme.Hom.smallEtaleBaseChangeComp i ρ (𝟙 S) hρ.symm).symm ≪≫
        Scheme.Hom.smallEtaleBaseChangeId S
    have e₂ : b ⋙ q ≅ 𝟭 S'.Etale :=
      (Functor.rightUnitor _).symm ≪≫
        Functor.isoWhiskerLeft (b ⋙ q) b.asEquivalence.unitIso ≪≫
        Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft b ((Functor.associator _ _ _).symm ≪≫
          Functor.isoWhiskerRight e₁ b.asEquivalence.inverse ≪≫ Functor.leftUnitor _) ≪≫
        b.asEquivalence.unitIso.symm
    exact Functor.IsEquivalence.mk'
      (ρ.smallEtalePushforward (Type (u + 1)))
      (Functor.sheafPushforwardContinuousComp' e₁ (Type (u + 1)) S.smallEtaleTopology
        S'.smallEtaleTopology S.smallEtaleTopology ≪≫
          Functor.sheafPushforwardContinuousId _ _).symm
      (Functor.sheafPushforwardContinuousComp' e₂ (Type (u + 1)) S'.smallEtaleTopology
        S.smallEtaleTopology S'.smallEtaleTopology ≪≫
          Functor.sheafPushforwardContinuousId _ _)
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

end HodgeAtoms.Stack
