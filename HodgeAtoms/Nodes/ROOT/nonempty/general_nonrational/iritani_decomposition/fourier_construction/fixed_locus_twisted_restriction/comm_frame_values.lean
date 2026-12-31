module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_morphism.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.comm_square_conormal_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.comm_square_representative
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.comm_square_section

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.square_conormal_map
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.square_representative
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.square_section
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.representative_neighborhood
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

/-- A representative with specified conormal values pulls back to one
with the transported values, for any family of test sections. -/
theorem EmbeddingChartMorphism.conormalValues_map_square (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (hS : IsAlgebraicStack S) (hS' : IsAlgebraicStack S')
    (A : RelativeDmCotangentPresentation p) (A' : RelativeDmCotangentPresentation p')
    {K : DerivedCategory Mod(X.toSchPseudofunctor)} (P : GlobalTwoTermPresentation X hX K)
    (m : K ⟶ A.cotangentObject hX hS)
    {W : RelativeConeEmbeddingChart p} {W' : RelativeConeEmbeddingChart p'}
    (sq : EmbeddingChartMorphism (g := g) (i := i) e W W') {n : ℕ}
    (w : letI := W.isClosedImmersion; Fin n → Γ(W.i.conormal.obj, ⊤))
    (y : Fin n → P.neg.val.obj (op (normalSheafChartEtaleObject W).object)) :
  let Z₁ := (normalSheafChartEtaleObject W).object
  let Z₂ := (normalSheafChartEtaleObject W').object
  let u : (sectionPairPresheaf g Z₁ hX hX').obj (op Z₂) :=
    ⟨AlgSpace.ofScheme.map sq.h, Bicategory.whiskerRightIso (B := SchPseudofunctor.{0})
      (eqToIso (schemeStackMap_def sq.h).symm) W.toSource ≪≫ sq.c₁.symm⟩
  let y' := fun k => etaleSectionPullbackPub g hX hX' P.neg Z₁ Z₂ u (y k)
  let Y₂ := (Sheaf.modulePullback _ _ (inducedEtaleRingedToposMorphism g hX hX')).obj P.neg
  let d₂ : Y₂ ⟶ _ := (Sheaf.modulePullback _ _ (inducedEtaleRingedToposMorphism g hX hX')).map P.differential
  let ψ₂ := (pullbackPresentationIso g hX hX' P).hom ≫ (dmStackDerivedPullback g hX hX').map m ≫
        (RelativeDmCotangentDescent hX hX' hS hS' p p' g i e A A').val
  let w₂ := fun k => sq.conormalSection (w k)
  (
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
  ∃ (M : Mod((schemeStack W.U).toSchPseudofunctor))
    (modelM : uliftModulePresheaf.{1} W.U.ringCatSheaf.obj ((Scheme.Modules.pullback W.i).obj W.i.ker.sheaf).val ≅
      schemeEtaleZariskiModulePresheaf W.U M)
    (I : RelativeDmCotangentPresentation (schemeStackMap W.i))
    (closed : (DerivedCategory.TStructure.t.truncGE (-1)).obj (I.cotangentObject hU hP.isAlgebraicStack) ≅
      ((DerivedCategory.singleFunctor _ 0).obj M)⟦(1 : ℤ)⟧)
    (γ : pull.obj P.neg ⟶ M)
    (pt : (sectionPairPresheaf W.toSource Z hX hU).obj (op (opensSite.obj ⊤))),
    isChartConormalEnd W.i I M modelM closed ∧
    RepresentsInDegree pull D (Sheaf.ringedToposPullbackCochainComparison R RU η) (-1)
      (double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0) P.differential (by decide)) M
      (D.map (P.iso.hom ≫ m) ≫ (RelativeDmCotangentDescent hX hU hS hP.isAlgebraicStack p (schemeStackMap W.i)
        W.toSource W.toTarget W.overTarget.symm A I).val ≫ conormalTruncationMap closed)
      (pull.map (doubleXIso₀ P.differential (show (ComplexShape.up ℤ).Rel (-1) 0 by decide)).hom ≫ γ) ∧
    (∃ f : ((sliceChartFunctor hX Z).obj (opensSite.obj ⊤)).left ⟶ Z,
      f = ((sliceChartFunctor hX Z).obj (opensSite.obj ⊤)).hom ∧ pt.1 = EtaleSiteHom.φ f ∧
      ∀ (Q : Scheme.{0}ᵒᵖ) (z : (opensSite.obj ⊤).V.obj.obj Q),
        HEq (((Pseudofunctor.StrongTrans.isoApp pt.2.symm ⟨Q⟩).hom.toNatTrans).app
          (ULift.up (Discrete.mk z))) ((EtaleSiteHom.α f Q z).hom)) ∧
    (∀ k, γ.val.app (op (opensSite.obj ⊤))
        (etaleSectionPullbackPub W.toSource hX hU P.neg Z (opensSite.obj ⊤) pt (y k)) =
      (uD.hom.app M).hom.app (op (opens.functor.obj ⊤)) (modelM.hom.app (op ⊤) (ULift.up
        (letI := W.isClosedImmersion; Scheme.Modules.Hom.app W.i.conormalObjIsoPullbackKer.hom ⊤ (w k)))))) →
  let R := structureSheafCommRing X'.toSchPseudofunctor
  let Z := (normalSheafChartEtaleObject W').object
  let hU : IsDeligneMumford (schemeStack W'.U) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj W'.U)
  let hP : IsDeligneMumford (schemeStack W'.P) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj W'.P)
  let RU := structureSheafCommRing (schemeStack W'.U).toSchPseudofunctor
  let η : Sheaf.RingedToposMorphism R RU := inducedEtaleRingedToposMorphism W'.toSource hX' hU
  let pull : Mod(X'.toSchPseudofunctor) ⥤ Mod((schemeStack W'.U).toSchPseudofunctor) := Sheaf.modulePullback R RU η
  let D := dmStackDerivedPullback W'.toSource hX' hU
  letI : pull.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R RU η).choose
  let trivialChart := ((schemeEtaleComparisonFunctor W'.U).obj (Scheme.Etale.mk (𝟙 W'.U))).object
  let opensSite := zariskiRestrictionSiteFunctor (schemeStack W'.U).toSchPseudofunctor W'.U trivialChart.v trivialChart.isEtale
  let opens : W'.U.Opens ≌ AsSmall.{1} W'.U.Opens := AsSmall.equiv
  let eps := SchemeEtaleZariski.etaleZariskiRingedToposMorphism W'.U
  let uD := eqToIso (Sheaf.moduleDirectImage_comp_underlying eps)
  ∃ (M : Mod((schemeStack W'.U).toSchPseudofunctor))
    (modelM : uliftModulePresheaf.{1} W'.U.ringCatSheaf.obj ((Scheme.Modules.pullback W'.i).obj W'.i.ker.sheaf).val ≅
      schemeEtaleZariskiModulePresheaf W'.U M)
    (I : RelativeDmCotangentPresentation (schemeStackMap W'.i))
    (closed : (DerivedCategory.TStructure.t.truncGE (-1)).obj (I.cotangentObject hU hP.isAlgebraicStack) ≅
      ((DerivedCategory.singleFunctor _ 0).obj M)⟦(1 : ℤ)⟧)
    (γ : pull.obj Y₂ ⟶ M)
    (pt : (sectionPairPresheaf W'.toSource Z hX' hU).obj (op (opensSite.obj ⊤))),
    isChartConormalEnd W'.i I M modelM closed ∧
    RepresentsInDegree pull D (Sheaf.ringedToposPullbackCochainComparison R RU η) (-1)
      (double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0) d₂ (by decide)) M
      (D.map ψ₂ ≫ (RelativeDmCotangentDescent hX' hU hS' hP.isAlgebraicStack p' (schemeStackMap W'.i)
        W'.toSource W'.toTarget W'.overTarget.symm A' I).val ≫ conormalTruncationMap closed)
      (pull.map (doubleXIso₀ d₂ (show (ComplexShape.up ℤ).Rel (-1) 0 by decide)).hom ≫ γ) ∧
    (∃ f : ((sliceChartFunctor hX' Z).obj (opensSite.obj ⊤)).left ⟶ Z,
      f = ((sliceChartFunctor hX' Z).obj (opensSite.obj ⊤)).hom ∧ pt.1 = EtaleSiteHom.φ f ∧
      ∀ (Q : Scheme.{0}ᵒᵖ) (z : (opensSite.obj ⊤).V.obj.obj Q),
        HEq (((Pseudofunctor.StrongTrans.isoApp pt.2.symm ⟨Q⟩).hom.toNatTrans).app
          (ULift.up (Discrete.mk z))) ((EtaleSiteHom.α f Q z).hom)) ∧
    (∀ k, γ.val.app (op (opensSite.obj ⊤))
        (etaleSectionPullbackPub W'.toSource hX' hU Y₂ Z (opensSite.obj ⊤) pt (y' k)) =
      (uD.hom.app M).hom.app (op (opens.functor.obj ⊤)) (modelM.hom.app (op ⊤) (ULift.up
        (letI := W'.isClosedImmersion; Scheme.Modules.Hom.app W'.i.conormalObjIsoPullbackKer.hom ⊤ (w₂ k))))) := by
  intro Z₁ Z₂ u y' Y₂ d₂ ψ₂ w₂ h
  obtain ⟨M, modelM, I, closed, γ, pt, hc, hr, hp, hv⟩ := h
  obtain ⟨N, modelN, J, closed', hc'⟩ := exists_embeddingConormalEnd W'
  obtain ⟨c, a, ht, hw⟩ := EmbeddingChartMorphism.exists_chartSquareConormalMap hX hX' sq M modelM I closed N modelN J closed' hc hc'
  have hr' := EmbeddingChartMorphism.chartSquare_representative hX hX' hS hS' A A' P m sq M modelM I closed N modelN J closed' γ c a ht hr
  obtain ⟨pt', v, hp', he⟩ := EmbeddingChartMorphism.chartSquare_section hX hX' sq P.neg M γ pt hp
  refine ⟨N, modelN, J, closed', _, pt', hc', hr', hp', ?_⟩
  intro k
  have hx := he (y k)
  rw [hv k] at hx
  exact (congrArg (fun z => c.val.app _ z) hx).trans (hw v (w k))

end HodgeAtoms.Stack
