module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_morphism.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.comm_chart_square_cotangent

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
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_criterion.transport_global
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_criterion.cochain_square
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.f_side_presentation.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.chart_square_cotangent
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

attribute [local irreducible] inducedEtaleRingedToposMorphism Sheaf.modulePullback

/-- Transport the specified representative along the two paths of the chart square. -/
theorem EmbeddingChartMorphism.chartSquare_representative (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (hS : IsAlgebraicStack S) (hS' : IsAlgebraicStack S')
    (A : RelativeDmCotangentPresentation p) (A' : RelativeDmCotangentPresentation p')
    {K : DerivedCategory Mod(X.toSchPseudofunctor)} (P : GlobalTwoTermPresentation X hX K)
    (m : K ⟶ A.cotangentObject hX hS)
    {W : RelativeConeEmbeddingChart p} {W' : RelativeConeEmbeddingChart p'}
    (sq : EmbeddingChartMorphism (g := g) (i := i) e W W') :
  let Y₂ := (Sheaf.modulePullback _ _ (inducedEtaleRingedToposMorphism g hX hX')).obj P.neg
  let d₂ : Y₂ ⟶ _ := (Sheaf.modulePullback _ _ (inducedEtaleRingedToposMorphism g hX hX')).map P.differential
  let ψ₂ := (pullbackPresentationIso g hX hX' P).hom ≫ (dmStackDerivedPullback g hX hX').map m ≫
        (RelativeDmCotangentDescent hX hX' hS hS' p p' g i e A A').val
  let R := structureSheafCommRing X.toSchPseudofunctor
  let Z := (normalSheafChartEtaleObject W).object
  let hU : IsDeligneMumford (schemeStack W.U) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj W.U)
  let hP : IsDeligneMumford (schemeStack W.P) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj W.P)
  let RU := structureSheafCommRing (schemeStack W.U).toSchPseudofunctor
  let η : Sheaf.RingedToposMorphism R RU := inducedEtaleRingedToposMorphism W.toSource hX hU
  let pull : Mod(X.toSchPseudofunctor) ⥤ Mod((schemeStack W.U).toSchPseudofunctor) := Sheaf.modulePullback R RU η
  let D := dmStackDerivedPullback W.toSource hX hU
  letI : pull.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R RU η).choose
  let R₂ := structureSheafCommRing X'.toSchPseudofunctor
  let Z₂ := (normalSheafChartEtaleObject W').object
  let hU₂ : IsDeligneMumford (schemeStack W'.U) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj W'.U)
  let hP₂ : IsDeligneMumford (schemeStack W'.P) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj W'.P)
  let RU₂ := structureSheafCommRing (schemeStack W'.U).toSchPseudofunctor
  let η₂ : Sheaf.RingedToposMorphism R₂ RU₂ := inducedEtaleRingedToposMorphism W'.toSource hX' hU₂
  let pull₂ : Mod(X'.toSchPseudofunctor) ⥤ Mod((schemeStack W'.U).toSchPseudofunctor) := Sheaf.modulePullback R₂ RU₂ η₂
  let D₂ := dmStackDerivedPullback W'.toSource hX' hU₂
  letI : pull₂.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R₂ RU₂ η₂).choose
  let G := inducedEtaleRingedToposMorphism (schemeStackMap sq.h) hU hU₂
  let H := Sheaf.modulePullback.{1} _ _ G
  let T := inducedEtaleRingedToposMorphism g hX hX'
  let cmp := (Sheaf.modulePullbackTwoIso.{1} (etaleRingedToposCompositionIso g W'.toSource hX hX' hU₂) ≪≫
      Sheaf.modulePullbackCompIso.{1} T η₂).symm ≪≫
    Sheaf.modulePullbackTwoIso.{1} (etaleRingedToposTwoCellIso hX hU₂ sq.c₁) ≪≫
    Sheaf.modulePullbackTwoIso.{1} (etaleRingedToposCompositionIso W.toSource (schemeStackMap sq.h) hX hU hU₂) ≪≫
    Sheaf.modulePullbackCompIso.{1} η G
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
      ((DerivedCategory.singleFunctor _ 0).obj M₂)⟦(1 : ℤ)⟧)
    (γ : pull.obj P.neg ⟶ M)
    (c : H.obj M ⟶ M₂)
    (a : (show (schemeStack W'.U).toSchPseudofunctor ⟶ (schemeStack W.U).toSchPseudofunctor from schemeStackMap sq.h) ≫
        (show (schemeStack W.U).toSchPseudofunctor ⟶ (schemeStack W.P).toSchPseudofunctor from schemeStackMap W.i) ≅
      (show (schemeStack W'.U).toSchPseudofunctor ⟶ (schemeStack W'.P).toSchPseudofunctor from schemeStackMap W'.i) ≫
        (show (schemeStack W'.P).toSchPseudofunctor ⟶ (schemeStack W.P).toSchPseudofunctor from schemeStackMap sq.r)),
    (RelativeDmCotangentDescent hU hU₂ hP.isAlgebraicStack hP₂.isAlgebraicStack (schemeStackMap W.i)
      (schemeStackMap W'.i) (schemeStackMap sq.h) (schemeStackMap sq.r) a I I₂).val ≫ conormalTruncationMap closed₂ =
    (dmStackDerivedPullback (schemeStackMap sq.h) hU hU₂).map (conormalTruncationMap closed) ≫
      ringedToposSinglePullbackComparison G (-1) M ≫ (DerivedCategory.singleFunctor _ (-1)).map c →
    RepresentsInDegree pull D (Sheaf.ringedToposPullbackCochainComparison R RU η) (-1)
      (double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0) P.differential (by decide)) M
      (D.map (P.iso.hom ≫ m) ≫ (RelativeDmCotangentDescent hX hU hS hP.isAlgebraicStack p (schemeStackMap W.i)
        W.toSource W.toTarget W.overTarget.symm A I).val ≫ conormalTruncationMap closed)
      (pull.map (doubleXIso₀ P.differential (show (ComplexShape.up ℤ).Rel (-1) 0 by decide)).hom ≫ γ) →
    RepresentsInDegree pull₂ D₂ (Sheaf.ringedToposPullbackCochainComparison R₂ RU₂ η₂) (-1)
      (double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0) d₂ (by decide)) M₂
      (D₂.map ψ₂ ≫ (RelativeDmCotangentDescent hX' hU₂ hS' hP₂.isAlgebraicStack p' (schemeStackMap W'.i)
        W'.toSource W'.toTarget W'.overTarget.symm A' I₂).val ≫ conormalTruncationMap closed₂)
      (pull₂.map (doubleXIso₀ d₂ (show (ComplexShape.up ℤ).Rel (-1) 0 by decide)).hom ≫ cmp.hom.app P.neg ≫ H.map γ ≫ c) := by
  refine fun M _ I closed M₂ _ I₂ closed₂ γ c a ht hr => ?_
  let hU := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj W.U)
  let hP := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj W.P)
  let hU₂ := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj W'.U)
  let hP₂ := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj W'.P)
  let δ := (RelativeDmCotangentDescent hX hU hS hP.isAlgebraicStack p (schemeStackMap W.i)
    W.toSource W.toTarget W.overTarget.symm A I).val
  let e₀ := (RelativeDmCotangentDescent hX hX' hS hS' p p' g i e A A').val
  let δ₂ := (RelativeDmCotangentDescent hX' hU₂ hS' hP₂.isAlgebraicStack p' (schemeStackMap W'.i)
      W'.toSource W'.toTarget W'.overTarget.symm A' I₂).val
  let d := (RelativeDmCotangentDescent hU hU₂ hP.isAlgebraicStack hP₂.isAlgebraicStack
    (schemeStackMap W.i) (schemeStackMap W'.i) (schemeStackMap sq.h) (schemeStackMap sq.r) a I I₂).val
  have hδ := sq.cotangentDescent_comp hX hX' hS hS' hU hU₂ hP.isAlgebraicStack hP₂.isAlgebraicStack A A' I I₂ a
  refine RepresentsInDegree.transport_globalTwoTerm_square
    (X := X) (Y := schemeStack W.U) (Z := schemeStack W'.U) (W := X')
    W.toSource (schemeStackMap sq.h) g W'.toSource hX hU hX' hU₂ sq.c₁ P
    (P := A.cotangentObject hX hS) (P' := A'.cotangentObject hX' hS')
    (M := M) (M' := M₂) (E := I.cotangentObject hU hP.isAlgebraicStack)
    (E' := I₂.cotangentObject hU₂ hP₂.isAlgebraicStack)
    m e₀ δ δ₂ d (conormalTruncationMap closed) (conormalTruncationMap closed₂) c ?_ ?_ γ ?_
  · exact hδ
  · exact ht
  · exact hr

end HodgeAtoms.Stack
