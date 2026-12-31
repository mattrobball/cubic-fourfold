module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_morphism
public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.conormal_image
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.minimal_ambient
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.frame_differential_pull
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.tangent_condition
import Mathlib.Algebra.Field.Equiv
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic
import TauCeti.AlgebraicGeometry.VectorBundle.Stalk
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.arrow_homotopy.support_points
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_point_cover.cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.mark_smooth_collision
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.relative_dimension.of_moduli_dimension
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.adjust_square
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.adjust_derived
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.excess_equation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.local_cone_closed_substack_chart_data.cone_translation
public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces MonoidalCategory
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)
open HomologicalComplex

namespace HodgeAtoms.Stack

set_option quotPrecheck false in
local notation "Mod(" X ")" => SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing X))

attribute [local instance] smallEtaleHasDerivedCategory etaleSite_hasPullbacks

set_option backward.isDefEq.respectTransparency false in
theorem coneSpecialization_adjustRepresentative
    {K : Type} [Field K] {X S : StackOver (Spec (CommRingCat.of K))} {b : ℤ}
    (hX : IsSeparatedDMFiniteType X) (hS : SmoothAlgebraicStackOfDimension S b)
    (p : StackOver.Hom X S)
    (E : RelativePerfectObstructionTheory p.left hX.1 hS.1) {r₁ r₀ : ℕ}
    (H : BehrendFantechiConeWitness hX hS p E r₁ r₀)
    (κ : double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0)
      (E.resolution.d (-1) 0) (by decide) ≅ E.resolution)
    (W : RelativeConeEmbeddingChart p.left) (x : W.U) [IsAffine W.U] [IsAffine W.P]
    (s : W.P ⟶ Spec (.of K))
    (hd : SmoothOfRelativeDimension (b + (r₀ : ℤ)).toNat s) (hpos : 0 ≤ b + (r₀ : ℤ)) :
    let P : GlobalTwoTermPresentation X.X hX.1 (DerivedCategory.Q.obj E.resolution) :=
      RingedSiteGlobalTwoTermPresentation.mk
        (R := ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor))
        (E := DerivedCategory.Q.obj E.resolution) _ _ (E.resolution.d (-1) 0)
        E.finiteLocallyFreeMinusOne E.finiteLocallyFreeZero (DerivedCategory.Q.mapIso κ)
    let R := structureSheafCommRing X.X.toSchPseudofunctor
    let Z := (normalSheafChartEtaleObject W).object
    (∃ (m : ℕ)
        (ι : Fin m → (SheafOfModules.unit ((ringCatSheaf R).over Z) ⟶ P.zero.over Z))
        (π : Fin m → (P.zero.over Z ⟶ SheafOfModules.unit ((ringCatSheaf R).over Z))),
        ∑ i, π i ≫ ι i = 𝟙 _)  →
  let hU : IsDeligneMumford (schemeStack W.U) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj W.U)
  let hP : IsDeligneMumford (schemeStack W.P) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj W.P)
  let RU := structureSheafCommRing (schemeStack W.U).toSchPseudofunctor
  let η : Sheaf.RingedToposMorphism R RU := inducedEtaleRingedToposMorphism W.toSource hX.1 hU
  let pull : Mod(X.X.toSchPseudofunctor) ⥤ Mod((schemeStack W.U).toSchPseudofunctor) := Sheaf.modulePullback R RU η
  let D := dmStackDerivedPullback W.toSource hX.1 hU
  letI : pull.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R RU η).choose
  ∀ (M : Mod((schemeStack W.U).toSchPseudofunctor))
    (modelM : uliftModulePresheaf.{1} W.U.ringCatSheaf.obj ((Scheme.Modules.pullback W.i).obj W.i.ker.sheaf).val ≅
      schemeEtaleZariskiModulePresheaf W.U M)
    (I : RelativeDmCotangentPresentation (schemeStackMap W.i))
    (closed : (DerivedCategory.TStructure.t.truncGE (-1)).obj (I.cotangentObject hU hP.isAlgebraicStack) ≅
      ((DerivedCategory.singleFunctor _ 0).obj M)⟦(1 : ℤ)⟧)
    (γ : pull.obj P.neg ⟶ M),
    isChartConormalEnd W.i I M modelM closed →
    RepresentsInDegree pull D (Sheaf.ringedToposPullbackCochainComparison R RU η) (-1)
      (double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0) P.differential (by decide)) M
      (D.map (P.iso.hom ≫ E.morphism) ≫ (RelativeDmCotangentDescent hX.1 hU hS.1 hP.isAlgebraicStack p.left (schemeStackMap W.i)
        W.toSource W.toTarget W.overTarget.symm E.presentation I).val ≫ conormalTruncationMap closed)
      (pull.map (doubleXIso₀ P.differential (show (ComplexShape.up ℤ).Rel (-1) 0 by decide)).hom ≫ γ)  →
    ∃ γ : pull.obj P.neg ⟶ M,
    RepresentsInDegree pull D (Sheaf.ringedToposPullbackCochainComparison R RU η) (-1)
      (double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0) P.differential (by decide)) M
      (D.map (P.iso.hom ≫ E.morphism) ≫ (RelativeDmCotangentDescent hX.1 hU hS.1 hP.isAlgebraicStack p.left (schemeStackMap W.i)
        W.toSource W.toTarget W.overTarget.symm E.presentation I).val ≫ conormalTruncationMap closed)
      (pull.map (doubleXIso₀ P.differential (show (ComplexShape.up ℤ).Rel (-1) 0 by decide)).hom ≫ γ) ∧
    ∃ U : W.U.Opens, x ∈ U ∧
      ∀ {V : Scheme.{0}} (f : V ⟶ W.U) [IsAffine V] [Etale f], Set.range f ⊆ U →
      let hV := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj V)
      Epi ((Sheaf.modulePullback RU (structureSheafCommRing (schemeStack V).toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism (schemeStackMap f) hU hV)).map γ) := by
  intro P R Z split
  dsimp only
  intro M r I j γ hend hγ
  let hU : IsDeligneMumford (schemeStack W.U) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj W.U)
  let hP : IsDeligneMumford (schemeStack W.P) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj W.P)
  let RU := structureSheafCommRing (schemeStack W.U).toSchPseudofunctor
  let η : Sheaf.RingedToposMorphism R RU := inducedEtaleRingedToposMorphism W.toSource hX.1 hU
  let pull : Mod(X.X.toSchPseudofunctor) ⥤ Mod((schemeStack W.U).toSchPseudofunctor) := Sheaf.modulePullback R RU η
  let : pull.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R RU η).choose
  obtain ⟨ha,hb,A₁,B₁,hA,hB,_,_,fb,pb,hr,⟨a⟩,⟨b₁⟩⟩ :=
    coneSpecialization_chartTerms hX hS p E H κ W split
  let := W.isClosedImmersion
  obtain ⟨atlas,Ω,diff,hΩ,_,_,e,_,v,w,h₀,h₁⟩ :=
    coneSpecialization_chartSquare hX hS p E H κ W M r I j γ hend hγ
  let V : FiniteLocallyFreeSheaf W.U :=
    ⟨Ω.obj,isFiniteLocallyFree_of_isChartCotangentDifferential hS.1 atlas W Ω.obj diff hΩ⟩
  obtain ⟨fd,pd⟩ := (Scheme.Modules.isFiniteLocallyFree_iff_forall_isAffineOpen V.obj).mp V.property ⊤
    (isAffineOpen_top W.U)
  have he (q : PrimeSpectrum Γ(W.U, ⊤)) :
      Module.rankAtStalk Γ(B₁, ⊤) q = Module.rankAtStalk Γ(V.obj, ⊤) q := by
    rw [hr, V.rankAtStalk_sections (isAffineOpen_top W.U)]
    suffices ∀ z : W.U, r₀ = V.rank z from this _
    intro z
    obtain ⟨L,_,_,u,hu⟩ := exists_spec_isAlgClosed W.U z
    obtain ⟨m',hm,hv⟩ := regularSpecialization_frameDimension (p := p.left) hS W atlas V diff hΩ u
    rw [topologicalKrullDimAt_eq_of_smoothOfRelativeDimension_specField s hd] at hm
    have : (b + (r₀ : ℤ)).toNat = m' := by exact_mod_cast hm
    rw [hu] at hv
    omega
  obtain ⟨t,O,hx,ht⟩ := coneSpecialization_adjustSquare x ha hb A₁ B₁ W.i.conormal.obj V.obj
    (Scheme.Modules.isQuasicoherent_of_isFiniteLocallyFree _ hA)
    (Scheme.Modules.isQuasicoherent_of_isFiniteLocallyFree _ hB) W.i.conormal.property Ω.property he a b₁ diff w h₀ h₁
  refine ⟨γ + pull.map P.differential ≫ t ≫ e.inv,
    coneSpecialization_adjustDerived P.differential γ hγ (t ≫ e.inv),O,hx,?_⟩
  intro T g _ _ hg
  have := ht g hg
  rw [show γ + pull.map P.differential ≫ t ≫ e.inv =
    (γ ≫ e.hom + pull.map P.differential ≫ t) ≫ e.inv by
      rw [Preadditive.add_comp, Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.assoc],
    Functor.map_comp]
  infer_instance

end HodgeAtoms.Stack
