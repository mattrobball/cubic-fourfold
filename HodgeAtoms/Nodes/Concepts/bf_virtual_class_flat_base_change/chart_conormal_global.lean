module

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
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.single_pullback_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_conormal_top
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_conormal_sections
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_square_points.api
public section

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces MonoidalCategory
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)
open HomologicalComplex

namespace HodgeAtoms.Stack
attribute [-instance] instHasWeakSheafifyAddCommGrpCat_hodgeAtoms
attribute [local instance high] CategoryTheory.Limits.hasFiniteLimits_of_hasCountableLimits


set_option quotPrecheck false in
local notation "Mod(" X ")" => SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing X))

attribute [local instance] smallEtaleHasDerivedCategory etaleSite_hasPullbacks

variable {X S : StackInGroupoids.{0}} {p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
  {X' S' : StackInGroupoids.{0}} {p' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
  {g : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor} {i : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
  {e : g ≫ p ≅ p' ≫ i}


set_option backward.isDefEq.respectTransparency true
attribute [local irreducible] inducedEtaleRingedToposMorphism Sheaf.modulePullback
open HodgeAtoms.SchemeEtaleZariski
universe u

theorem chartConormalMate_top_pair {U V : Scheme.{u}} (h : V ⟶ U) :
  letI hU : IsDeligneMumford (schemeStack U) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U)
  letI trivialChart := ((schemeEtaleComparisonFunctor U).obj (Scheme.Etale.mk (𝟙 U))).object
  letI opensSite := zariskiRestrictionSiteFunctor (schemeStack U).toSchPseudofunctor U trivialChart.v trivialChart.isEtale
  letI opens : U.Opens ≌ AsSmall.{u + 1} U.Opens := AsSmall.equiv
  letI eps := SchemeEtaleZariski.etaleZariskiRingedToposMorphism U
  letI uD := eqToIso (Sheaf.moduleDirectImage_comp_underlying eps)
  letI hU₂ : IsDeligneMumford (schemeStack V) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj V)
  letI trivialChart₂ := ((schemeEtaleComparisonFunctor V).obj (Scheme.Etale.mk (𝟙 V))).object
  letI opensSite₂ := zariskiRestrictionSiteFunctor (schemeStack V).toSchPseudofunctor V trivialChart₂.v trivialChart₂.isEtale
  letI opens₂ : V.Opens ≌ AsSmall.{u + 1} V.Opens := AsSmall.equiv
  letI eps₂ := SchemeEtaleZariski.etaleZariskiRingedToposMorphism V
  letI uD₂ := eqToIso (Sheaf.moduleDirectImage_comp_underlying eps₂)
  letI G := inducedEtaleRingedToposMorphism (schemeStackMap h) hU hU₂
  letI H := Sheaf.modulePullback.{u + 1} _ _ G
  ∀ (M : SheafOfModules.{u+1} (ringCatSheaf (structureSheafCommRing (schemeStack U).toSchPseudofunctor)))
    (M₂ : SheafOfModules.{u+1} (ringCatSheaf (structureSheafCommRing (schemeStack V).toSchPseudofunctor)))
    (c : H.obj M ⟶ M₂)
    (x : (schemeEtaleZariskiModulePresheaf U M).obj (op ⊤))
    (y : (schemeEtaleZariskiModulePresheaf V M₂).obj (op ⊤))
    (v : (sectionPairPresheaf (schemeStackMap h) (opensSite.obj ⊤) hU hU₂).obj (op (opensSite₂.obj ⊤))),
    chartMateSection h ((Sheaf.modulePullbackDirectImageAdjunction _ _ G).homEquiv M M₂ c) ⊤ x = y →
    c.val.app (op (opensSite₂.obj ⊤)) (etaleSectionPullbackPub (schemeStackMap h) hU hU₂ M
      (opensSite.obj ⊤) (opensSite₂.obj ⊤) v
      ((uD.hom.app M).hom.app (op (opens.functor.obj ⊤)) x)) =
      (uD₂.hom.app M₂).hom.app (op (opens₂.functor.obj ⊤)) y := by
  refine fun M M₂ c x y v he => ?_
  have ht := chartConormalMate_top h M M₂ c x y v he
  dsimp (config := { beta := false, iota := false, proj := false }) only at ht
  with_reducible exact ht




theorem chartConormalMate_model
    {W : RelativeConeEmbeddingChart p} {W' : RelativeConeEmbeddingChart p'}
    {ambient : (W'.P ⟶ W.P) → Prop}
    (sq : RelativeChartSquare (g := g) (i := i) e W W' ambient) :
  letI hU : IsDeligneMumford (schemeStack W.U) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj W.U)
  letI hU₂ : IsDeligneMumford (schemeStack W'.U) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj W'.U)
  letI G := inducedEtaleRingedToposMorphism (schemeStackMap sq.h) hU hU₂
  letI H := Sheaf.modulePullback.{1} _ _ G
  ∀ (M : Mod((schemeStack W.U).toSchPseudofunctor))
    (modelM : uliftModulePresheaf.{1} W.U.ringCatSheaf.obj ((Scheme.Modules.pullback W.i).obj W.i.ker.sheaf).val ≅
      schemeEtaleZariskiModulePresheaf W.U M)
    (M₂ : Mod((schemeStack W'.U).toSchPseudofunctor))
    (modelM₂ : uliftModulePresheaf.{1} W'.U.ringCatSheaf.obj ((Scheme.Modules.pullback W'.i).obj W'.i.ker.sheaf).val ≅
      schemeEtaleZariskiModulePresheaf W'.U M₂)
    (c : H.obj M ⟶ M₂),
    letI m := (Sheaf.modulePullbackDirectImageAdjunction _ _ G).homEquiv M M₂ c
    (∀ (V : W.P.Opens) (x : Γ(W.i.ker.sheaf, V)) (x' : Γ(W'.i.ker.sheaf, sq.r ⁻¹ᵁ V)),
      Scheme.Modules.Hom.app W'.i.ker.sheafι (sq.r ⁻¹ᵁ V) x' =
        sq.r.app V (Scheme.Modules.Hom.app W.i.ker.sheafι V x) →
      HEq (modelM₂.hom.app (op (W'.i ⁻¹ᵁ (sq.r ⁻¹ᵁ V))) (ULift.up (W'.i.pullbackSections W'.i.ker.sheaf (sq.r ⁻¹ᵁ V) x')))
        (chartMateSection sq.h m (W.i ⁻¹ᵁ V)
          (modelM.hom.app (op (W.i ⁻¹ᵁ V)) (ULift.up (W.i.pullbackSections W.i.ker.sheaf V x))))) →
    ∀ w : (letI := W.isClosedImmersion; Γ(W.i.conormal.obj, ⊤)),
      chartMateSection sq.h m ⊤ (modelM.hom.app (op ⊤) (ULift.up (letI := W.isClosedImmersion;
          Scheme.Modules.Hom.app W.i.conormalObjIsoPullbackKer.hom ⊤ w))) =
        (modelM₂.hom.app (op ⊤) (ULift.up (letI := W'.isClosedImmersion;
          Scheme.Modules.Hom.app W'.i.conormalObjIsoPullbackKer.hom ⊤ (sq.conormalSection w)))) := by
  refine fun M model M₂ model₂ c hk w => ?_
  have := W.isClosedImmersion
  have := W'.isClosedImmersion
  have hsec := chartConormalMate_sections sq.isPullback model model₂
    ((Sheaf.modulePullbackDirectImageAdjunction _ _ (inducedEtaleRingedToposMorphism
      (schemeStackMap sq.h) (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj W.U))
        (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj W'.U)))).homEquiv M M₂ c) hk w
  have hz := congrArg (fun z => model₂.hom.app (op ⊤) (ULift.up
    (Scheme.Modules.Hom.app W'.i.conormalObjIsoPullbackKer.hom ⊤ z))) (sq.conormalSection_def w).symm
  exact hsec.trans hz

theorem chartConormalMate_global
    {W : RelativeConeEmbeddingChart p} {W' : RelativeConeEmbeddingChart p'}
    {ambient : (W'.P ⟶ W.P) → Prop}
    (sq : RelativeChartSquare (g := g) (i := i) e W W' ambient) :
  letI hU : IsDeligneMumford (schemeStack W.U) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj W.U)
  letI trivialChart := ((schemeEtaleComparisonFunctor W.U).obj (Scheme.Etale.mk (𝟙 W.U))).object
  letI opensSite := zariskiRestrictionSiteFunctor (schemeStack W.U).toSchPseudofunctor W.U trivialChart.v trivialChart.isEtale
  letI opens : W.U.Opens ≌ AsSmall.{1} W.U.Opens := AsSmall.equiv
  letI eps := SchemeEtaleZariski.etaleZariskiRingedToposMorphism W.U
  letI uD := eqToIso (Sheaf.moduleDirectImage_comp_underlying eps)
  letI hU₂ : IsDeligneMumford (schemeStack W'.U) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj W'.U)
  letI trivialChart₂ := ((schemeEtaleComparisonFunctor W'.U).obj (Scheme.Etale.mk (𝟙 W'.U))).object
  letI opensSite₂ := zariskiRestrictionSiteFunctor (schemeStack W'.U).toSchPseudofunctor W'.U trivialChart₂.v trivialChart₂.isEtale
  letI opens₂ : W'.U.Opens ≌ AsSmall.{1} W'.U.Opens := AsSmall.equiv
  letI eps₂ := SchemeEtaleZariski.etaleZariskiRingedToposMorphism W'.U
  letI uD₂ := eqToIso (Sheaf.moduleDirectImage_comp_underlying eps₂)
  letI G := inducedEtaleRingedToposMorphism (schemeStackMap sq.h) hU hU₂
  letI H := Sheaf.modulePullback.{1} _ _ G
  ∀ (M : Mod((schemeStack W.U).toSchPseudofunctor))
    (modelM : uliftModulePresheaf.{1} W.U.ringCatSheaf.obj ((Scheme.Modules.pullback W.i).obj W.i.ker.sheaf).val ≅
      schemeEtaleZariskiModulePresheaf W.U M)
    (M₂ : Mod((schemeStack W'.U).toSchPseudofunctor))
    (modelM₂ : uliftModulePresheaf.{1} W'.U.ringCatSheaf.obj ((Scheme.Modules.pullback W'.i).obj W'.i.ker.sheaf).val ≅
      schemeEtaleZariskiModulePresheaf W'.U M₂)
    (c : H.obj M ⟶ M₂),
    letI m := (Sheaf.modulePullbackDirectImageAdjunction _ _ G).homEquiv M M₂ c
    (∀ (V : W.P.Opens) (x : Γ(W.i.ker.sheaf, V)) (x' : Γ(W'.i.ker.sheaf, sq.r ⁻¹ᵁ V)),
      Scheme.Modules.Hom.app W'.i.ker.sheafι (sq.r ⁻¹ᵁ V) x' =
        sq.r.app V (Scheme.Modules.Hom.app W.i.ker.sheafι V x) →
      HEq (modelM₂.hom.app (op (W'.i ⁻¹ᵁ (sq.r ⁻¹ᵁ V))) (ULift.up (W'.i.pullbackSections W'.i.ker.sheaf (sq.r ⁻¹ᵁ V) x')))
        (chartMateSection sq.h m (W.i ⁻¹ᵁ V)
          (modelM.hom.app (op (W.i ⁻¹ᵁ V)) (ULift.up (W.i.pullbackSections W.i.ker.sheaf V x))))) →
    ∀ (v : (sectionPairPresheaf (schemeStackMap sq.h) (opensSite.obj ⊤) hU hU₂).obj (op (opensSite₂.obj ⊤)))
      (w : letI := W.isClosedImmersion; Γ(W.i.conormal.obj, ⊤)),
      c.val.app (op (opensSite₂.obj ⊤)) (etaleSectionPullbackPub (schemeStackMap sq.h) hU hU₂ M
        (opensSite.obj ⊤) (opensSite₂.obj ⊤) v
        ((uD.hom.app M).hom.app (op (opens.functor.obj ⊤)) (modelM.hom.app (op ⊤) (ULift.up
        (letI := W.isClosedImmersion; Scheme.Modules.Hom.app W.i.conormalObjIsoPullbackKer.hom ⊤ w))))) =
      (uD₂.hom.app M₂).hom.app (op (opens₂.functor.obj ⊤)) (modelM₂.hom.app (op ⊤) (ULift.up
        (letI := W'.isClosedImmersion; Scheme.Modules.Hom.app W'.i.conormalObjIsoPullbackKer.hom ⊤ (sq.conormalSection w)))) := by
  refine fun M model M₂ model₂ c hk v w => ?_
  have := W.isClosedImmersion
  have := W'.isClosedImmersion
  have he := chartConormalMate_model sq M model M₂ model₂ c hk w
  have hz := chartConormalMate_top_pair sq.h M M₂ c
    (model.hom.app (op ⊤) (ULift.up (Scheme.Modules.Hom.app W.i.conormalObjIsoPullbackKer.hom ⊤ w)))
    (model₂.hom.app (op ⊤) (ULift.up (Scheme.Modules.Hom.app W'.i.conormalObjIsoPullbackKer.hom ⊤
      (sq.conormalSection w)))) v he
  with_reducible exact hz

end HodgeAtoms.Stack
