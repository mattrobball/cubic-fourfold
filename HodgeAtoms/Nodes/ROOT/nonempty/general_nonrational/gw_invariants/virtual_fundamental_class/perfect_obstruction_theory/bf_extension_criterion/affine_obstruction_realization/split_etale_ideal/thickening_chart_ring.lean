module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_etale_ring_equiv
import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation.api
import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation.api.representedGlobalSectionsEvaluation_transport
import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.split_etale_ideal.section_pair_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.split_etale_ideal.inverse_image_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.split_etale_ideal.thickening_unit_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.inverse_image_sections_locally_pulled_back
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.square_zero_etale_kernel
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections.api
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.comparison_functor.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_presheaf_restriction.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_functor.api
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
local notation "Morph" i:max =>
  inducedEtaleRingedToposMorphism (schemeStackMap i) (SchemeDM _) (SchemeDM _)

set_option quotPrecheck false in
local notation "Struct" T:max => structureSheafCommRing (schemeStack T).toSchPseudofunctor

/-- For a surjective closed immersion of schemes with a retraction, the inverse-image
structure sheaf on the chart of a cartesian square of étale charts is the ring of
functions of the thickened chart, compatibly with the structure map and naturally in the
square. -/
theorem thickening_chartRingEquiv {S S' : Scheme.{u}} (i : S ⟶ S')
    [IsClosedImmersion i] (hi : Function.Surjective i.base) (ρ : S' ⟶ S) (hρ : i ≫ ρ = 𝟙 S) :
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
  have hunit := thickening_ringedInverseImage_unit_isIso i hi ρ hρ (Struct S')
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
