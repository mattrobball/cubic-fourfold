module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.global_two_term_presentation

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.conormal_frame


public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.etale_frame_splitting
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.free_refinement
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.refine_compare
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.trunc_factor
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.point_chain
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_sieve
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.descent_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.closed_end
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_public.ofSmoothAtlas
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.etale_base_change.etale_module_pullback_exactness
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.exact_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.single_pullback_comparison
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

/-- Each embedding chart admits a normalized conormal end. -/
theorem exists_embeddingConormalEnd (b : RelativeConeEmbeddingChart p) :
  let hU := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj b.U)
  let hP := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj b.P)
  ∃ (M : Mod((schemeStack b.U).toSchPseudofunctor))
    (modelM : uliftModulePresheaf.{1} b.U.ringCatSheaf.obj ((Scheme.Modules.pullback b.i).obj b.i.ker.sheaf).val ≅
      schemeEtaleZariskiModulePresheaf b.U M)
    (I : RelativeDmCotangentPresentation (schemeStackMap b.i))
    (closed : (DerivedCategory.TStructure.t.truncGE (-1)).obj (I.cotangentObject hU hP.isAlgebraicStack) ≅
      ((DerivedCategory.singleFunctor _ 0).obj M)⟦(1 : ℤ)⟧),
    isChartConormalEnd b.i I M modelM closed := by
  intro hU hP
  let I : RelativeDmCotangentPresentation (schemeStackMap b.i) :=
    RelativeDmCotangentPresentation.ofSmoothAtlas hU hP.isAlgebraicStack
      hP.isAlgebraicStack.nonempty_smoothAtlas.some
  have := b.isClosedImmersion
  obtain ⟨r, _, t, _, ht⟩ := exists_chartConormalEnd_of_isClosedImmersion b.i I
    (comparisonIdeal b.i) (Iso.refl _)
  exact ⟨_, r, I, t, ht⟩

/-- Given a relative cotangent presentation, a global two-term presentation and an arrow to the cotangent complex, assume both terms are finite free on an embedding chart object. Around each point there is a further chart mapping to this chart on the étale site and on stack points over an étale map hitting the point, with a normalized conormal end and a degree minus one cochain representative of the composite into this end. -/
theorem exists_chartConormalNeighborhood (hX : IsDeligneMumford X) (hS : IsAlgebraicStack S)
    (A : RelativeDmCotangentPresentation p)
    {K : DerivedCategory Mod(X.toSchPseudofunctor)} (P : GlobalTwoTermPresentation X hX K)
    (m : K ⟶ A.cotangentObject hX hS) (c : RelativeConeEmbeddingChart p) (x : c.U)
    (hfree : Stacks.SheafOfModules.IsFiniteFree
      ((ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)).over (normalSheafChartEtaleObject c).object)
      (P.neg.over (normalSheafChartEtaleObject c).object) ∧
    Stacks.SheafOfModules.IsFiniteFree
      ((ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)).over (normalSheafChartEtaleObject c).object)
      (P.zero.over (normalSheafChartEtaleObject c).object)) :
    ∃ (b : RelativeConeEmbeddingChart p) (θ : b.point ⟶ c.point),
    Etale θ.base ∧ x ∈ Set.range θ.base ∧
    Nonempty ((normalSheafChartEtaleObject b).object ⟶ (normalSheafChartEtaleObject c).object) ∧
  let R := structureSheafCommRing X.toSchPseudofunctor
  let Z := (normalSheafChartEtaleObject b).object
  let hU : IsDeligneMumford (schemeStack b.U) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj b.U)
  let hP : IsDeligneMumford (schemeStack b.P) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj b.P)
  let RU := structureSheafCommRing (schemeStack b.U).toSchPseudofunctor
  let η : Sheaf.RingedToposMorphism R RU := inducedEtaleRingedToposMorphism b.toSource hX hU
  let pull : Mod(X.toSchPseudofunctor) ⥤ Mod((schemeStack b.U).toSchPseudofunctor) := Sheaf.modulePullback R RU η
  let D := dmStackDerivedPullback b.toSource hX hU
  letI : pull.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R RU η).choose
  ∃ (M : Mod((schemeStack b.U).toSchPseudofunctor))
    (modelM : uliftModulePresheaf.{1} b.U.ringCatSheaf.obj ((Scheme.Modules.pullback b.i).obj b.i.ker.sheaf).val ≅
      schemeEtaleZariskiModulePresheaf b.U M)
    (I : RelativeDmCotangentPresentation (schemeStackMap b.i))
    (closed : (DerivedCategory.TStructure.t.truncGE (-1)).obj (I.cotangentObject hU hP.isAlgebraicStack) ≅
      ((DerivedCategory.singleFunctor _ 0).obj M)⟦(1 : ℤ)⟧)
    (γ : pull.obj P.neg ⟶ M),
    isChartConormalEnd b.i I M modelM closed ∧
    RepresentsInDegree pull D (Sheaf.ringedToposPullbackCochainComparison R RU η) (-1)
      (double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0) P.differential (by decide)) M
      (D.map (P.iso.hom ≫ m) ≫ (RelativeDmCotangentDescent hX hU hS hP.isAlgebraicStack p (schemeStackMap b.i)
        b.toSource b.toTarget b.overTarget.symm A I).val ≫ conormalTruncationMap closed)
      (pull.map (doubleXIso₀ P.differential (show (ComplexShape.up ℤ).Rel (-1) 0 by decide)).hom ≫ γ) := by
  let hU := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj c.U)
  let hP := (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj c.P)).isAlgebraicStack
  let f := inducedEtaleRingedToposMorphism c.toSource hX hU
  let α := Sheaf.ringedToposPullbackCochainComparison _ _ f
  let L := dmStackDerivedPullback c.toSource hX hU
  let Y := double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0) P.differential (by decide)
  obtain ⟨hl, hc, -⟩ := etaleModulePullback_exact_and_kInjective c.toSource hX hU c.etale
  have hi : IsIso (α.app Y) := isIso_pullbackCochainComparison_of_exact f Y
  obtain ⟨M, _, I, t, _⟩ := exists_embeddingConormalEnd c
  let δ := (RelativeDmCotangentDescent hX hU hS hP p (schemeStackMap c.i)
    c.toSource c.toTarget c.overTarget.symm A I).val
  let χ := inv (α.app Y) ≫ L.map (P.iso.hom ≫ m) ≫ δ ≫ conormalTruncationMap t
  obtain ⟨W, hw, h⟩ := exists_chartChainMapSieve hX P.differential c hfree M χ
  obtain ⟨b, θ, sq, ht, hx, _, hf, v, hv⟩ := exists_chartPointChainMap hX c x χ W hw h
  refine ⟨b, θ, ht, hx, hf, ?_⟩
  obtain ⟨N, r, I', t', ht'⟩ := exists_embeddingConormalEnd b
  obtain ⟨a, e, d, he, hd⟩ := exists_chartRefinementComparison hX hS A sq I I'
  let hV := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj b.U)
  let g := inducedEtaleRingedToposMorphism (schemeStackMap sq.h) hU hV
  obtain ⟨k, hk⟩ := exists_conormalTruncationMap_factor g t (d ≫ conormalTruncationMap t')
  let : (Sheaf.modulePullback _ _ f).Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso _ _ f).choose
  let : (Sheaf.modulePullback _ _ g).Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso _ _ g).choose
  let j := inducedEtaleRingedToposMorphism b.toSource hX hV
  let : (Sheaf.modulePullback _ _ j).Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso _ _ j).choose
  obtain ⟨γ, hγ⟩ := exists_representative_after_descent (α := α)
    (β := Sheaf.ringedToposPullbackCochainComparison _ _ g)
    (η := Sheaf.ringedToposPullbackCochainComparison _ _ (inducedEtaleRingedToposMorphism b.toSource hX hV))
    a e (he Y) (P.iso.hom ≫ m) δ _ d (conormalTruncationMap t) (conormalTruncationMap t') k hd hk
    (doubleXIso₀ P.differential (show (ComplexShape.up ℤ).Rel (-1) 0 by decide)) v hv
  exact ⟨N, r, I', t', γ, ht', hγ⟩

end HodgeAtoms.Stack
