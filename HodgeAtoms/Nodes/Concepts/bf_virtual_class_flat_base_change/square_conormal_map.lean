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
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_conormal_global
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_conormal_generators
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_square_points.api
public section

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces MonoidalCategory
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)
open HomologicalComplex

namespace HodgeAtoms.Stack

-- Match the sheafification instance used to state chartConormalMate_top.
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

theorem exists_chartConormalMate_of_ends
    {W : RelativeConeEmbeddingChart p} {W' : RelativeConeEmbeddingChart p'}
    {ambient : (W'.P ⟶ W.P) → Prop}
    (sq : RelativeChartSquare (g := g) (i := i) e W W' ambient) :
  letI hU : IsDeligneMumford (schemeStack W.U) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj W.U)
  letI hP : IsDeligneMumford (schemeStack W.P) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj W.P)
  letI hU₂ : IsDeligneMumford (schemeStack W'.U) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj W'.U)
  letI hP₂ : IsDeligneMumford (schemeStack W'.P) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj W'.P)
  letI G := inducedEtaleRingedToposMorphism (schemeStackMap sq.h) hU hU₂
  letI H := Sheaf.modulePullback.{1} _ _ G
  ∀ (M : Mod((schemeStack W.U).toSchPseudofunctor))
    (modelM : uliftModulePresheaf.{1} W.U.ringCatSheaf.obj ((Scheme.Modules.pullback W.i).obj W.i.ker.sheaf).val ≅
      schemeEtaleZariskiModulePresheaf W.U M)
    (I : RelativeDmCotangentPresentation (schemeStackMap W.i))
    (closed : (DerivedCategory.TStructure.t.truncGE (-1)).obj (I.cotangentObject hU hP.isAlgebraicStack) ≅
      ((DerivedCategory.singleFunctor _ 0).obj M)⟦(1 : ℤ)⟧)
    (M₂ : Mod((schemeStack W'.U).toSchPseudofunctor))
    (modelM₂ : uliftModulePresheaf.{1} W'.U.ringCatSheaf.obj ((Scheme.Modules.pullback W'.i).obj W'.i.ker.sheaf).val ≅
      schemeEtaleZariskiModulePresheaf W'.U M₂)
    (I₂ : RelativeDmCotangentPresentation (schemeStackMap W'.i))
    (closed₂ : (DerivedCategory.TStructure.t.truncGE (-1)).obj (I₂.cotangentObject hU₂ hP₂.isAlgebraicStack) ≅
      ((DerivedCategory.singleFunctor _ 0).obj M₂)⟦(1 : ℤ)⟧),
    isChartConormalEnd W.i I M modelM closed →
    isChartConormalEnd W'.i I₂ M₂ modelM₂ closed₂ →
    ∃ (c : H.obj M ⟶ M₂)
    (a : (show (schemeStack W'.U).toSchPseudofunctor ⟶ (schemeStack W.U).toSchPseudofunctor from schemeStackMap sq.h) ≫
        (show (schemeStack W.U).toSchPseudofunctor ⟶ (schemeStack W.P).toSchPseudofunctor from schemeStackMap W.i) ≅
      (show (schemeStack W'.U).toSchPseudofunctor ⟶ (schemeStack W'.P).toSchPseudofunctor from schemeStackMap W'.i) ≫
        (show (schemeStack W'.P).toSchPseudofunctor ⟶ (schemeStack W.P).toSchPseudofunctor from schemeStackMap sq.r)),
    (RelativeDmCotangentDescent hU hU₂ hP.isAlgebraicStack hP₂.isAlgebraicStack (schemeStackMap W.i)
      (schemeStackMap W'.i) (schemeStackMap sq.h) (schemeStackMap sq.r) a I I₂).val ≫ conormalTruncationMap closed₂ =
    (dmStackDerivedPullback (schemeStackMap sq.h) hU hU₂).map (conormalTruncationMap closed) ≫
      ringedToposSinglePullbackComparison G (-1) M ≫ (DerivedCategory.singleFunctor _ (-1)).map c ∧
    letI m := (Sheaf.modulePullbackDirectImageAdjunction _ _ G).homEquiv M M₂ c
    ∀ (V : W.P.Opens) (x : Γ(W.i.ker.sheaf, V)) (x' : Γ(W'.i.ker.sheaf, sq.r ⁻¹ᵁ V)),
      Scheme.Modules.Hom.app W'.i.ker.sheafι (sq.r ⁻¹ᵁ V) x' =
        sq.r.app V (Scheme.Modules.Hom.app W.i.ker.sheafι V x) →
      HEq (modelM₂.hom.app (op (W'.i ⁻¹ᵁ (sq.r ⁻¹ᵁ V))) (ULift.up (W'.i.pullbackSections W'.i.ker.sheaf (sq.r ⁻¹ᵁ V) x')))
        (chartMateSection sq.h m (W.i ⁻¹ᵁ V)
          (modelM.hom.app (op (W.i ⁻¹ᵁ V)) (ULift.up (W.i.pullbackSections W.i.ker.sheaf V x)))) := by
  refine fun M model I closed M₂ model₂ I₂ closed₂ h₁ h₂ => ?_
  obtain ⟨rP,k,m,c,t,hE,hk,hm,hpb,hT,hcl⟩ :=
    (isChartConormalEnd_iff W.i I M model closed).mp h₁
  obtain ⟨rP₂,k₂,m₂,c₂,t₂,hE₂,hk₂,hm₂,hpb₂,hT₂,hcl₂⟩ :=
    (isChartConormalEnd_iff W'.i I₂ M₂ model₂ closed₂).mp h₂
  let a := @eqToIso ((schemeStack W'.U).toSchPseudofunctor ⟶ (schemeStack W.P).toSchPseudofunctor)
    Pseudofunctor.StrongTrans.homCategory _ _ (((schemeStackMap_comp_eq sq.h W.i).symm.trans
    (congrArg (fun f => schemeStackMap f) sq.isPullback.w.symm)).trans
    (schemeStackMap_comp_eq W'.i sq.r))
  obtain ⟨b,hb,hd⟩ := exists_conormalEnd_baseChange_kernel (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj W.U)) (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj W'.U)) (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj W.P)).isAlgebraicStack
    (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj W'.P)).isAlgebraicStack I I₂ a closed closed₂ c c₂ t t₂ hT hT₂ hcl hcl₂
  refine ⟨(Sheaf.modulePullback.{1} _ _ (inducedEtaleRingedToposMorphism (schemeStackMap sq.h)
    (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj W.U))
    (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj W'.U)))).map c.inv ≫ b ≫ c₂.hom, a, hd, ?_⟩
  have := W.isClosedImmersion
  have := W'.isClosedImmersion
  have hg := chartConormalMate_generators sq.isPullback.w model model₂
    ((ringedToposIsoSymm (etaleRingedToposCompositionIso (schemeStackMap W.i)
      (schemeStackMap sq.h) (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj W.P)) (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj W.U)) (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj W'.U)))).trans
      ((etaleRingedToposTwoCellIso (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj W.P)) (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj W'.U)) a).trans
        (etaleRingedToposCompositionIso (schemeStackMap sq.r) (schemeStackMap W'.i) (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj W.P)) (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj W'.P)) (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj W'.U)))))
    rP k m c hE hk hm hpb rP₂ k₂ m₂ c₂ hE₂ hk₂ hm₂ hpb₂ b hb
  exact hg

/-- Changing the proof of existence of weak sheafification does not change the
underlying top section. Keep this conversion out of the comparison of linear maps. -/
theorem chartTopSection_instance (U : Scheme.{0})
    (M : Mod((schemeStack U).toSchPseudofunctor))
    (x : (schemeEtaleZariskiModulePresheaf U M).obj (op ⊤))
    (a : HasWeakSheafify (etaleTopology (schemeStack U).toSchPseudofunctor) AddCommGrpCat.{1})
    (b : HasWeakSheafify (AsSmall.equiv.inverse.inducedTopology
      (Opens.grothendieckTopology U) : GrothendieckTopology (AsSmall.{1} U.Opens)) AddCommGrpCat.{1}) :
    letI eps := SchemeEtaleZariski.etaleZariskiRingedToposMorphism U
    letI opens : U.Opens ≌ AsSmall.{1} U.Opens := AsSmall.equiv
    letI uD := eqToIso (Sheaf.moduleDirectImage_comp_underlying eps)
    letI := a
    letI := b
    letI uD' := eqToIso (Sheaf.moduleDirectImage_comp_underlying eps)
    (uD'.hom.app M).hom.app (op (opens.functor.obj ⊤)) x =
      (uD.hom.app M).hom.app (op (opens.functor.obj ⊤)) x := by
  revert a b
  let a₀ : HasWeakSheafify (etaleTopology (schemeStack U).toSchPseudofunctor)
    AddCommGrpCat.{1} := inferInstance
  let b₀ : HasWeakSheafify (AsSmall.equiv.inverse.inducedTopology
    (Opens.grothendieckTopology U) : GrothendieckTopology (AsSmall.{1} U.Opens)) AddCommGrpCat.{1} := inferInstance
  intro a b
  have ea : a₀ = a := Subsingleton.elim _ _
  have eb : b₀ = b := Subsingleton.elim _ _
  cases ea
  cases eb
  rfl

attribute [local instance] instHasWeakSheafifyAddCommGrpCat_hodgeAtoms

/-- Base change on the conormal truncation and its global sections. -/
theorem exists_chartSquareConormalMap (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    {W : RelativeConeEmbeddingChart p} {W' : RelativeConeEmbeddingChart p'}
    {ambient : (W'.P ⟶ W.P) → Prop}
    (sq : RelativeChartSquare (g := g) (i := i) e W W' ambient) :
  let R := structureSheafCommRing X.toSchPseudofunctor
  let Z := (normalSheafChartEtaleObject W).object
  let hU : IsDeligneMumford (schemeStack W.U) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj W.U)
  let hP : IsDeligneMumford (schemeStack W.P) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj W.P)
  let RU := structureSheafCommRing (schemeStack W.U).toSchPseudofunctor
  let η : Sheaf.RingedToposMorphism R RU := inducedEtaleRingedToposMorphism W.toSource hX hU
  let pull : Mod(X.toSchPseudofunctor) ⥤ Mod((schemeStack W.U).toSchPseudofunctor) := Sheaf.modulePullback R RU η
  let D := dmStackDerivedPullback W.toSource hX hU
  letI : pull.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R RU η).choose
  let trivialChart := ((schemeEtaleComparisonFunctor W.U).obj (Scheme.Etale.mk (𝟙 W.U))).object
  let opensSite := zariskiRestrictionSiteFunctor (schemeStack W.U).toSchPseudofunctor W.U trivialChart.v trivialChart.isEtale
  let opens : W.U.Opens ≌ AsSmall.{1} W.U.Opens := AsSmall.equiv
  let eps := SchemeEtaleZariski.etaleZariskiRingedToposMorphism W.U
  let uD := eqToIso (Sheaf.moduleDirectImage_comp_underlying eps)
  let R₂ := structureSheafCommRing X'.toSchPseudofunctor
  let Z₂ := (normalSheafChartEtaleObject W').object
  let hU₂ : IsDeligneMumford (schemeStack W'.U) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj W'.U)
  let hP₂ : IsDeligneMumford (schemeStack W'.P) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj W'.P)
  let RU₂ := structureSheafCommRing (schemeStack W'.U).toSchPseudofunctor
  let η₂ : Sheaf.RingedToposMorphism R₂ RU₂ := inducedEtaleRingedToposMorphism W'.toSource hX' hU₂
  let pull₂ : Mod(X'.toSchPseudofunctor) ⥤ Mod((schemeStack W'.U).toSchPseudofunctor) := Sheaf.modulePullback R₂ RU₂ η₂
  let D₂ := dmStackDerivedPullback W'.toSource hX' hU₂
  letI : pull₂.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R₂ RU₂ η₂).choose
  let trivialChart₂ := ((schemeEtaleComparisonFunctor W'.U).obj (Scheme.Etale.mk (𝟙 W'.U))).object
  let opensSite₂ := zariskiRestrictionSiteFunctor (schemeStack W'.U).toSchPseudofunctor W'.U trivialChart₂.v trivialChart₂.isEtale
  let opens₂ : W'.U.Opens ≌ AsSmall.{1} W'.U.Opens := AsSmall.equiv
  let eps₂ := SchemeEtaleZariski.etaleZariskiRingedToposMorphism W'.U
  let uD₂ := eqToIso (Sheaf.moduleDirectImage_comp_underlying eps₂)
  let G := inducedEtaleRingedToposMorphism (schemeStackMap sq.h) hU hU₂
  let H := Sheaf.modulePullback.{1} _ _ G
  ∀ (M : Mod((schemeStack W.U).toSchPseudofunctor))
    (modelM : uliftModulePresheaf.{1} W.U.ringCatSheaf.obj ((Scheme.Modules.pullback W.i).obj W.i.ker.sheaf).val ≅
      schemeEtaleZariskiModulePresheaf W.U M)
    (I : RelativeDmCotangentPresentation (schemeStackMap W.i))
    (closed : (DerivedCategory.TStructure.t.truncGE (-1)).obj (I.cotangentObject hU hP.isAlgebraicStack) ≅
      ((DerivedCategory.singleFunctor _ 0).obj M)⟦(1 : ℤ)⟧)
    (M₂ : Mod((schemeStack W'.U).toSchPseudofunctor))
    (modelM₂ : uliftModulePresheaf.{1} W'.U.ringCatSheaf.obj ((Scheme.Modules.pullback W'.i).obj W'.i.ker.sheaf).val ≅
      schemeEtaleZariskiModulePresheaf W'.U M₂)
    (I₂ : RelativeDmCotangentPresentation (schemeStackMap W'.i))
    (closed₂ : (DerivedCategory.TStructure.t.truncGE (-1)).obj (I₂.cotangentObject hU₂ hP₂.isAlgebraicStack) ≅
      ((DerivedCategory.singleFunctor _ 0).obj M₂)⟦(1 : ℤ)⟧),
    isChartConormalEnd W.i I M modelM closed →
    isChartConormalEnd W'.i I₂ M₂ modelM₂ closed₂ →
    ∃ (c : H.obj M ⟶ M₂)
    (a : (show (schemeStack W'.U).toSchPseudofunctor ⟶ (schemeStack W.U).toSchPseudofunctor from schemeStackMap sq.h) ≫
        (show (schemeStack W.U).toSchPseudofunctor ⟶ (schemeStack W.P).toSchPseudofunctor from schemeStackMap W.i) ≅
      (show (schemeStack W'.U).toSchPseudofunctor ⟶ (schemeStack W'.P).toSchPseudofunctor from schemeStackMap W'.i) ≫
        (show (schemeStack W'.P).toSchPseudofunctor ⟶ (schemeStack W.P).toSchPseudofunctor from schemeStackMap sq.r)),
    (RelativeDmCotangentDescent hU hU₂ hP.isAlgebraicStack hP₂.isAlgebraicStack (schemeStackMap W.i)
      (schemeStackMap W'.i) (schemeStackMap sq.h) (schemeStackMap sq.r) a I I₂).val ≫ conormalTruncationMap closed₂ =
    (dmStackDerivedPullback (schemeStackMap sq.h) hU hU₂).map (conormalTruncationMap closed) ≫
      ringedToposSinglePullbackComparison G (-1) M ≫ (DerivedCategory.singleFunctor _ (-1)).map c ∧
    ∀ (v : (sectionPairPresheaf (schemeStackMap sq.h) (opensSite.obj ⊤) hU hU₂).obj (op (opensSite₂.obj ⊤)))
      (w : letI := W.isClosedImmersion; Γ(W.i.conormal.obj, ⊤)),
      c.val.app (op (opensSite₂.obj ⊤)) (etaleSectionPullbackPub (schemeStackMap sq.h) hU hU₂ M
        (opensSite.obj ⊤) (opensSite₂.obj ⊤) v
        ((uD.hom.app M).hom.app (op (opens.functor.obj ⊤)) (modelM.hom.app (op ⊤) (ULift.up
        (letI := W.isClosedImmersion; Scheme.Modules.Hom.app W.i.conormalObjIsoPullbackKer.hom ⊤ w))))) =
      (uD₂.hom.app M₂).hom.app (op (opens₂.functor.obj ⊤)) (modelM₂.hom.app (op ⊤) (ULift.up
        (letI := W'.isClosedImmersion; Scheme.Modules.Hom.app W'.i.conormalObjIsoPullbackKer.hom ⊤ (sq.conormalSection w)))) := by
  refine fun M model I closed M₂ model₂ I₂ closed₂ h₁ h₂ => ?_
  obtain ⟨c,a,hd,hg⟩ := exists_chartConormalMate_of_ends sq M model I closed M₂ model₂ I₂ closed₂ h₁ h₂
  refine ⟨c, a, hd, ?_⟩
  refine fun v w => ?_
  have := W.isClosedImmersion
  have := W'.isClosedImmersion
  have ex := chartTopSection_instance W.U M
    (model.hom.app (op ⊤) (ULift.up (Scheme.Modules.Hom.app W.i.conormalObjIsoPullbackKer.hom ⊤ w)))
    inferInstance inferInstance
  have ey := chartTopSection_instance W'.U M₂
    (model₂.hom.app (op ⊤) (ULift.up (Scheme.Modules.Hom.app W'.i.conormalObjIsoPullbackKer.hom ⊤
      (sq.conormalSection w)))) inferInstance inferInstance
  have hh := chartConormalMate_global sq M model M₂ model₂ c hg v w
  let os := zariskiRestrictionSiteFunctor (schemeStack W.U).toSchPseudofunctor W.U
    ((schemeEtaleComparisonFunctor W.U).obj (Scheme.Etale.mk (𝟙 W.U))).object.v
    ((schemeEtaleComparisonFunctor W.U).obj (Scheme.Etale.mk (𝟙 W.U))).object.isEtale
  let os₂ := zariskiRestrictionSiteFunctor (schemeStack W'.U).toSchPseudofunctor W'.U
    ((schemeEtaleComparisonFunctor W'.U).obj (Scheme.Etale.mk (𝟙 W'.U))).object.v
    ((schemeEtaleComparisonFunctor W'.U).obj (Scheme.Etale.mk (𝟙 W'.U))).object.isEtale
  have he := congrArg (fun z => c.val.app (op (os₂.obj ⊤))
    (etaleSectionPullbackPub (schemeStackMap sq.h)
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj W.U))
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj W'.U)) M
      (os.obj ⊤) (os₂.obj ⊤) v z)) ex
  with_reducible exact he.trans (hh.trans ey.symm)

end HodgeAtoms.Stack
