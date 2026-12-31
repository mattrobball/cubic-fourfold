module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_morphism
public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.conormal_image
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.minimal_ambient
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.frame_differential_pull
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.tangent_condition
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.strict_chart_square
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.strict_coordinates
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.chart_evaluation
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.point_arrow
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.conormal_frame.api
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.frame_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.local_cone_closed_substack_chart_data.cone_translation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.chart_section_pullback.laws
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.relative_cech_identity_chart_comparison.chart_function_linear
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.mark_smooth_collision
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.relative_dimension.of_moduli_dimension
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic
import TauCeti.AlgebraicGeometry.VectorBundle.Stalk
public import Mathlib.RingTheory.Flat.LocallyFree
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
theorem coneSpecialization_strictRank
    {K : Type} [Field K] {X S : StackOver (Spec (CommRingCat.of K))} {b : ℤ} {r : ℕ}
    (hS : SmoothAlgebraicStackOfDimension S b) (p : StackOver.Hom X S)
    (W : RelativeConeEmbeddingChart p.left) [IsAffine W.U] [AlgebraicGeometry.IsClosedImmersion W.i]
    (s : W.P ⟶ Spec (.of K)) (hd : SmoothOfRelativeDimension (b + (r : ℤ)).toNat s)
    (hpos : 0 ≤ b + (r : ℤ)) (atlas : SmoothAtlas S.X.toSchPseudofunctor)
    (Ω : QuasicoherentSheaf W.U) (diff : W.i.conormal.obj ⟶ Ω.obj)
    (hδ : IsChartCotangentDifferential hS.1 atlas W Ω.obj diff)
    (B : W.U.Modules) [Module.Finite Γ(W.U, ⊤) Γ(B, ⊤)] [Module.Projective Γ(W.U, ⊤) Γ(B, ⊤)]
    (hr : ∀ q : PrimeSpectrum Γ(W.U, ⊤), Module.rankAtStalk Γ(B, ⊤) q = r)
    (v : Γ(B, ⊤) →ₗ[Γ(W.U, ⊤)] Γ(Ω.obj, ⊤)) (hv : Function.Surjective v) :
    Function.Bijective v := by
  let V : FiniteLocallyFreeSheaf W.U :=
    ⟨Ω.obj,isFiniteLocallyFree_of_isChartCotangentDifferential hS.1 atlas W _ _ hδ⟩
  obtain ⟨hfin,hproj⟩ := (Scheme.Modules.isFiniteLocallyFree_iff_forall_isAffineOpen Ω.obj).mp
    V.property ⊤ (isAffineOpen_top W.U)
  apply Module.bijective_of_surjective_of_rankAtStalk_eq hv
  intro m hm
  rw [hr]
  exact ((V.rankAtStalk_sections (isAffineOpen_top W.U) ⟨m,inferInstance⟩).trans (by
    obtain ⟨L,_,_,u,hu⟩ := exists_spec_isAlgClosed W.U ((isAffineOpen_top W.U).fromSpec ⟨m,inferInstance⟩)
    obtain ⟨n,he,h⟩ := regularSpecialization_frameDimension (p := p.left) hS W atlas V diff hδ u
    rw [topologicalKrullDimAt_eq_of_smoothOfRelativeDimension_specField s hd] at he
    have : (b + (r : ℤ)).toNat = n := by exact_mod_cast he
    rw [hu] at h
    omega)).symm

attribute [local irreducible] Sheaf.modulePullback in
set_option cleanup.letToHave false in

set_option backward.isDefEq.respectTransparency false in
theorem coneSpecialization_strictOfEpi
    {K : Type} [Field K] {X S : StackOver (Spec (CommRingCat.of K))} {b : ℤ}
    (hX : IsSeparatedDMFiniteType X) (hS : SmoothAlgebraicStackOfDimension S b)
    (p : StackOver.Hom X S)
    (E : RelativePerfectObstructionTheory p.left hX.1 hS.1) {r₁ r₀ : ℕ}
    (H : BehrendFantechiConeWitness hX hS p E r₁ r₀)
    (κ : double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0)
      (E.resolution.d (-1) 0) (by decide) ≅ E.resolution)
    (W : RelativeConeEmbeddingChart p.left) [IsAffine W.U] [IsAffine W.P]
    (s : W.P ⟶ Spec (.of K)) (hd : SmoothOfRelativeDimension (b + (r₀ : ℤ)).toNat s)
    (hpos : 0 ≤ b + (r₀ : ℤ)) :
    let P : GlobalTwoTermPresentation X.X hX.1 (DerivedCategory.Q.obj E.resolution) :=
      RingedSiteGlobalTwoTermPresentation.mk
        (R := ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor))
        (E := DerivedCategory.Q.obj E.resolution) _ _ (E.resolution.d (-1) 0)
        E.finiteLocallyFreeMinusOne E.finiteLocallyFreeZero (DerivedCategory.Q.mapIso κ)
  (
    let R := structureSheafCommRing X.X.toSchPseudofunctor
    let Z := (normalSheafChartEtaleObject W).object
    (∃ (m : ℕ)
        (ι : Fin m → (SheafOfModules.unit ((ringCatSheaf R).over Z) ⟶ P.zero.over Z))
        (π : Fin m → (P.zero.over Z ⟶ SheafOfModules.unit ((ringCatSheaf R).over Z))),
        ∑ i, π i ≫ ι i = 𝟙 _) ∧
  let hU : IsDeligneMumford (schemeStack W.U) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj W.U)
  let hP : IsDeligneMumford (schemeStack W.P) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj W.P)
  let RU := structureSheafCommRing (schemeStack W.U).toSchPseudofunctor
  let η : Sheaf.RingedToposMorphism R RU := inducedEtaleRingedToposMorphism W.toSource hX.1 hU
  let pull : Mod(X.X.toSchPseudofunctor) ⥤ Mod((schemeStack W.U).toSchPseudofunctor) := Sheaf.modulePullback R RU η
  let D := dmStackDerivedPullback W.toSource hX.1 hU
  letI : pull.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R RU η).choose
  ∃ (M : Mod((schemeStack W.U).toSchPseudofunctor))
    (modelM : uliftModulePresheaf.{1} W.U.ringCatSheaf.obj ((Scheme.Modules.pullback W.i).obj W.i.ker.sheaf).val ≅
      schemeEtaleZariskiModulePresheaf W.U M)
    (I : RelativeDmCotangentPresentation (schemeStackMap W.i))
    (closed : (DerivedCategory.TStructure.t.truncGE (-1)).obj (I.cotangentObject hU hP.isAlgebraicStack) ≅
      ((DerivedCategory.singleFunctor _ 0).obj M)⟦(1 : ℤ)⟧)
    (γ : pull.obj P.neg ⟶ M),
    isChartConormalEnd W.i I M modelM closed ∧
    RepresentsInDegree pull D (Sheaf.ringedToposPullbackCochainComparison R RU η) (-1)
      (double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0) P.differential (by decide)) M
      (D.map (P.iso.hom ≫ E.morphism) ≫ (RelativeDmCotangentDescent hX.1 hU hS.1 hP.isAlgebraicStack p.left (schemeStackMap W.i)
        W.toSource W.toTarget W.overTarget.symm E.presentation I).val ≫ conormalTruncationMap closed)
      (pull.map (doubleXIso₀ P.differential (show (ComplexShape.up ℤ).Rel (-1) 0 by decide)).hom ≫ γ) ∧
    Epi γ) →
    letI := W.isClosedImmersion
    let R := structureSheafCommRing X.X.toSchPseudofunctor
    let Z := (normalSheafChartEtaleObject W).object
    ∃ (atlas : SmoothAtlas S.X.toSchPseudofunctor) (Ω : QuasicoherentSheaf W.U)
      (diff : W.i.conormal.obj ⟶ Ω.obj)
      (k : R.obj.obj (op Z) ≃+* Γ(W.U, ⊤))
      (a₀ : P.zero.val.obj (op Z) ≃+ Γ(Ω.obj, ⊤))
      (w : P.neg.val.obj (op Z) → Γ(W.i.conormal.obj, ⊤)),
      IsChartCotangentDifferential hS.1 atlas W Ω.obj diff ∧
      (∀ r, k.symm r = chartRingSection X.X Z ((representedGlobalSectionsEvaluation W.U).symm r)) ∧
      (∀ (r : R.obj.obj (op Z)) t, a₀ (r • t) = k r • a₀ t) ∧
      (∀ t, a₀ (P.differential.val.app (op Z) t) = Scheme.Modules.Hom.app diff ⊤ (w t)) ∧
  let hU : IsDeligneMumford (schemeStack W.U) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj W.U)
  let hP : IsDeligneMumford (schemeStack W.P) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj W.P)
  let RU := structureSheafCommRing (schemeStack W.U).toSchPseudofunctor
  let η : Sheaf.RingedToposMorphism R RU := inducedEtaleRingedToposMorphism W.toSource hX.1 hU
  let pull : Mod(X.X.toSchPseudofunctor) ⥤ Mod((schemeStack W.U).toSchPseudofunctor) := Sheaf.modulePullback R RU η
  let D := dmStackDerivedPullback W.toSource hX.1 hU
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
    (pt : (sectionPairPresheaf W.toSource Z hX.1 hU).obj (op (opensSite.obj ⊤))),
    isChartConormalEnd W.i I M modelM closed ∧
    RepresentsInDegree pull D (Sheaf.ringedToposPullbackCochainComparison R RU η) (-1)
      (double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0) P.differential (by decide)) M
      (D.map (P.iso.hom ≫ E.morphism) ≫ (RelativeDmCotangentDescent hX.1 hU hS.1 hP.isAlgebraicStack p.left (schemeStackMap W.i)
        W.toSource W.toTarget W.overTarget.symm E.presentation I).val ≫ conormalTruncationMap closed)
      (pull.map (doubleXIso₀ P.differential (show (ComplexShape.up ℤ).Rel (-1) 0 by decide)).hom ≫ γ) ∧
    (∃ f : ((sliceChartFunctor hX.1 Z).obj (opensSite.obj ⊤)).left ⟶ Z,
      f = ((sliceChartFunctor hX.1 Z).obj (opensSite.obj ⊤)).hom ∧ pt.1 = EtaleSiteHom.φ f ∧
      ∀ (Q : Scheme.{0}ᵒᵖ) (z : (opensSite.obj ⊤).V.obj.obj Q),
        HEq (((Pseudofunctor.StrongTrans.isoApp pt.2.symm ⟨Q⟩).hom.toNatTrans).app
          (ULift.up (Discrete.mk z))) ((EtaleSiteHom.α f Q z).hom)) ∧
    (∀ t, γ.val.app (op (opensSite.obj ⊤))
        (etaleSectionPullbackPub W.toSource hX.1 hU P.neg Z (opensSite.obj ⊤) pt t) =
      (uD.hom.app M).hom.app (op (opens.functor.obj ⊤)) (modelM.hom.app (op ⊤) (ULift.up
        (letI := W.isClosedImmersion; Scheme.Modules.Hom.app W.i.conormalObjIsoPullbackKer.hom ⊤ (w t)))))

  := by
  intro P hyp
  let := W.isClosedImmersion
  let R := structureSheafCommRing X.X.toSchPseudofunctor
  let Z := (normalSheafChartEtaleObject W).object
  let hU := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj W.U)
  let T := ((schemeEtaleComparisonFunctor W.U).obj (Scheme.Etale.mk (𝟙 W.U))).object
  let O := zariskiRestrictionSiteFunctor (schemeStack W.U).toSchPseudofunctor W.U T.v T.isEtale
  let f := ((sliceChartFunctor hX.1 Z).obj (O.obj ⊤)).hom
  let pt : (sectionPairPresheaf W.toSource Z hX.1 hU).obj (op (O.obj ⊤)) :=
    ⟨EtaleSiteHom.φ f, (EtaleSiteHom.iso f).symm⟩
  have terms := coneSpecialization_chartTerms hX hS p E H κ W hyp.1
  dsimp only at terms
  refine terms.2.2.elim fun A₁ ha => ha.elim fun B₁ hb => ?_
  have := hb.2.2.2.2.1
  have := hb.2.2.2.2.2.1
  have hr := hb.2.2.2.2.2.2.1
  let bA := hb.2.2.2.2.2.2.2.1.some
  let bB := hb.2.2.2.2.2.2.2.2.some
  refine (regularSpecialization_chartSectionEval hX.1 W).elim fun k hk₀ => ?_
  have hk := hk₀.1
  dsimp only at hyp
  refine hyp.2.elim fun M hm => hm.elim fun modelM hm => hm.elim fun I hm =>
    hm.elim fun closed hm => hm.elim fun γ hγ => ?_
  have sq := coneSpecialization_chartSquare hX hS p E H κ W M modelM I closed γ hγ.1 hγ.2.1
  dsimp only at sq
  refine sq.elim fun atlas sq => sq.elim fun Ω sq => sq.elim fun diff sq =>
    sq.2.elim fun t ht => ht.elim fun ht' ht => ht.elim fun a ha =>
    ha.2.elim fun v hv => hv.elim fun w hw => ?_
  let sec := fun Y => etaleSectionPullbackPub W.toSource hX.1 (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj W.U)) Y Z (O.obj ⊤) pt
  have nat := etaleSectionPullbackPub_naturality_pub W.toSource hX.1 hU P.differential Z (O.obj ⊤) pt
  let pull := Sheaf.modulePullback R (structureSheafCommRing (schemeStack W.U).toSchPseudofunctor)
    (inducedEtaleRingedToposMorphism W.toSource hX.1 hU)
  have aux := coneSpecialization_strictCoordinates (X := X.X) (S := S.X) (p := p.left) W pull
    P.differential W.i.conormalObjIsoPullbackKer diff W.i.conormal.property Ω.property k sec
    (fun Y => regularSpecialization_markedCoordinates (X := X.X) (S := S.X) (p := p.left)
      hX.1 W Y k hk pt rfl) terms.1 terms.2.1 A₁ B₁ bA bB γ a modelM t ht'
  dsimp only at aux
  have aux := aux ha.1 (pull.map P.differential) nat v w hw.1 hw.2 hγ.2.2
  refine aux.elim fun q hq => hq.2.elim fun j hj => hj.elim fun v' hj => ?_
  have hv' := hj.2
  have hb' := coneSpecialization_strictRank hS p W s hd hpos atlas Ω diff sq.1 B₁ hr v' hv'.1
  let e := LinearEquiv.ofBijective v' hb'
  dsimp only
  refine ⟨atlas,Ω,diff,k,j.trans e.toAddEquiv,q,sq.1,?_,?_,hv'.2,M,modelM,I,closed,γ,pt,hγ.1,hγ.2.1,
    ⟨f,rfl,rfl,fun _ _ => HEq.rfl⟩,?_⟩
  · intro r
    rw [chartRingSection_eq]
    simpa only [k.apply_symm_apply] using hk (k.symm r)
  · intro r x
    change e (j (r • x)) = k r • e (j x)
    rw [hj.1, map_smul]
  · intro t
    have hval := hq.1 t
    dsimp only [sec, Z, O, T] at hval
    set_option backward.isDefEq.respectTransparency true in
      with_reducible_and_instances exact hval

end HodgeAtoms.Stack
