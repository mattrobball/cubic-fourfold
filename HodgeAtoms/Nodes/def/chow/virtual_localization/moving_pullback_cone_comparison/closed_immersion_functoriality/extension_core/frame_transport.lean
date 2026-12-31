module
public import HodgeAtoms.Nodes.def.chow.virtual_localization.induced_normal_cone_embedding
public import HodgeAtoms.Nodes.Concepts.normal_cone_embedding_in_bundle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.relative_cech_identity_chart_comparison.chart_function_linear
public import HodgeAtoms.Nodes.def.stack_layer.stack_points_map
public import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback.api
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.normalized_input
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.vertical_conormal
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.shrink_pair
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.shrink_bases
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.right_shrink
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.tangent_shrink
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.frame_shrink
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.pairing_restriction
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.restrict_epi_rep
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.divisor_transfer.regular_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_morphism.pair_base.api
import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.id_restriction_map
import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.frame_representative
public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Pretriangulated
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms
open CategoryTheory.Pseudofunctor.CoGrothendieck (map)
open TauCeti.SheafOfModules (ringCatSheaf)


set_option autoImplicit false
attribute [local instance] smallEtaleHasDerivedCategory etaleSite_hasPullbacks
attribute [local irreducible] Sheaf.moduleDirectImage Sheaf.modulePullback inducedEtaleRingedToposMorphism structureSheafCommRing
set_option cleanup.letToHave false

open Opposite TopologicalSpace Order

open scoped Classical

open TauCeti.AlgebraicGeometry.Spaces CochainComplex DerivedCategory HomologicalComplex CategoryTheory.Limits
-- Module over sections on the big site, Category (Over Z₀) and HasDerivedCategory need unfolding.
set_option backward.isDefEq.respectTransparency false in
/-- Transport the dual frame and epic representative and compute its differential after restriction. -/
theorem coneSpecialization_frameTransport
    {k : Type} [Field k] {M B : StackOver (Spec (CommRingCat.of k))} {b : ℤ}
    (hM : IsSeparatedDMFiniteType M)
    (hB : SmoothAlgebraicStackOfDimension B b)
    (p : StackOver.Hom M B) {r₁ r₀ : ℕ}
    (E : RelativePerfectObstructionTheory p.left hM.1 hB.1)
    (hE : BehrendFantechiConeWitness hM hB p E r₁ r₀)
      (κ : HomologicalComplex.double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0)
          (E.resolution.d (-1) 0) (by decide) ≅ E.resolution)
    (A D : RelativeConeEmbeddingChart p.left)
    [IsAffine D.U] [IsAffine D.P] [AlgebraicGeometry.IsIntegral D.P]
    (a : EmbeddingChartMorphism (g := 𝟙 M.X.toSchPseudofunctor) (i := 𝟙 B.X.toSchPseudofunctor)
      (Bicategory.leftUnitor (B := SchPseudofunctor.{0}) (a := M.X.toSchPseudofunctor) (b := B.X.toSchPseudofunctor) p.left ≪≫
        (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) (a := M.X.toSchPseudofunctor) (b := B.X.toSchPseudofunctor) p.left).symm) A D)
    [IsOpenImmersion a.r] (pb : IsPullback D.i a.h a.r A.i)
    (s : D.P ⟶ Spec (.of k)) (es : D.toTarget.vcomp B.toBase = schemeStackMap s)
    (hs : SmoothOfRelativeDimension (b + (r₀ : ℤ)).toNat s)
    (hpos : 0 ≤ b + (r₀ : ℤ)) (n : ℕ) (α : Fin n → Γ(D.P, ⊤))
    (b₀ : Module.Basis (Fin n) Γ(A.U, ⊤) (hE.M₁.carrier.val.obj (op A.point)))
    (B₀ : Module.Basis (Fin n) Γ(D.U, ⊤) (hE.M₁.carrier.val.obj (op D.point)))
    (hB₀ : ∀ i, B₀ i = hE.M₁.carrier.val.map a.pointMap.op (b₀ i))
    (v : Fin n → Γ(A.i.ker.sheaf, ⊤)) (v' : Fin n → Γ(D.i.ker.sheaf, ⊤))
    (ev : ∀ i, D.i.ker.sheafι.app ⊤ (v' i) = α i) :
  letI := A.isClosedImmersion
  letI := D.isClosedImmersion
  let w₁ := fun i => Scheme.Modules.Hom.app A.i.conormalObjIsoPullbackKer.inv ⊤
    (A.i.pullbackSections A.i.ker.sheaf ⊤ (v i))
  let w' := fun i => Scheme.Modules.Hom.app D.i.conormalObjIsoPullbackKer.inv ⊤
    (D.i.pullbackSections D.i.ker.sheaf ⊤ (v' i))
  (∀ i, a.conormalSection (w₁ i) = w' i) →
  let Pres : GlobalTwoTermPresentation M.X hM.1 (DerivedCategory.Q.obj E.resolution) :=
    RingedSiteGlobalTwoTermPresentation.mk
      (R := TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing M.X.toSchPseudofunctor))
      (E := DerivedCategory.Q.obj E.resolution) _ _ (E.resolution.d (-1) 0)
      E.finiteLocallyFreeMinusOne E.finiteLocallyFreeZero (DerivedCategory.Q.mapIso κ)
  (
    let Z₀ := (normalSheafChartEtaleObject A).object
    ∃ (y : Fin n → Pres.neg.val.obj (op Z₀))
      (ub : Fin n → ModuleCat.sectionsSubmodule (etaleSectionsFunctor hE.M₁.carrier Z₀)),
      (∀ i, (ub i).1 (Functor.elementsMk Z₀.V.obj (op A.U) (𝟙 A.U)) = b₀ i) ∧
      (∀ i h, evaluateSheafDualSection (structureSheafCommRing M.X.toSchPseudofunctor) Pres.neg Z₀
        (y h) (hE.dualIso₁.hom.val.app (op Z₀) (stackFiniteLocallyFree_toEtaleSection hE.M₁ (op Z₀) (ub i))) =
          if i = h then 1 else 0) ∧
  (
  let R := structureSheafCommRing M.X.toSchPseudofunctor
  let Z₀ := (normalSheafChartEtaleObject A).object
  let hU : IsDeligneMumford (schemeStack A.U) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj A.U)
  let hP : IsDeligneMumford (schemeStack A.P) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj A.P)
  let RU := structureSheafCommRing (schemeStack A.U).toSchPseudofunctor
  let η : Sheaf.RingedToposMorphism R RU := inducedEtaleRingedToposMorphism A.toSource hM.1 hU
  let pull : DifferentialStackModules M.X ⥤ SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing (schemeStack A.U).toSchPseudofunctor)) := Sheaf.modulePullback R RU η
  let D := dmStackDerivedPullback A.toSource hM.1 hU
  letI : pull.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R RU η).choose
  let trivialChart := ((schemeEtaleComparisonFunctor A.U).obj (Scheme.Etale.mk (𝟙 A.U))).object
  let opensSite := zariskiRestrictionSiteFunctor (schemeStack A.U).toSchPseudofunctor A.U trivialChart.v trivialChart.isEtale
  let opens : A.U.Opens ≌ AsSmall.{1} A.U.Opens := AsSmall.equiv
  let eps := SchemeEtaleZariski.etaleZariskiRingedToposMorphism A.U
  let uD := eqToIso (Sheaf.moduleDirectImage_comp_underlying eps)
  ∃ (F₁ : SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing (schemeStack A.U).toSchPseudofunctor)))
    (modelM : uliftModulePresheaf.{1} A.U.ringCatSheaf.obj ((Scheme.Modules.pullback A.i).obj A.i.ker.sheaf).val ≅
      schemeEtaleZariskiModulePresheaf A.U F₁)
    (IP : RelativeDmCotangentPresentation (schemeStackMap A.i))
    (closed : (DerivedCategory.TStructure.t.truncGE (-1)).obj (IP.cotangentObject hU hP.isAlgebraicStack) ≅
      ((DerivedCategory.singleFunctor _ 0).obj F₁)⟦(1 : ℤ)⟧)
    (γ : pull.obj Pres.neg ⟶ F₁)
    (pt : (sectionPairPresheaf A.toSource Z₀ hM.1 hU).obj (op (opensSite.obj ⊤))),
    Epi γ ∧ isChartConormalEnd A.i IP F₁ modelM closed ∧
    RepresentsInDegree pull D (Sheaf.ringedToposPullbackCochainComparison R RU η) (-1)
      (double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0) Pres.differential (by decide)) F₁
      (D.map (Pres.iso.hom ≫ E.morphism) ≫ (RelativeDmCotangentDescent hM.1 hU hB.1 hP.isAlgebraicStack p.left (schemeStackMap A.i)
        A.toSource A.toTarget A.overTarget.symm E.presentation IP).val ≫ conormalTruncationMap closed)
      (pull.map (doubleXIso₀ Pres.differential (show (ComplexShape.up ℤ).Rel (-1) 0 by decide)).hom ≫ γ) ∧
    (∃ f : ((sliceChartFunctor hM.1 Z₀).obj (opensSite.obj ⊤)).left ⟶ Z₀,
      f = ((sliceChartFunctor hM.1 Z₀).obj (opensSite.obj ⊤)).hom ∧ pt.1 = EtaleSiteHom.φ f ∧
      ∀ (Q : Scheme.{0}ᵒᵖ) (z : (opensSite.obj ⊤).V.obj.obj Q),
        HEq (((Pseudofunctor.StrongTrans.isoApp pt.2.symm ⟨Q⟩).hom.toNatTrans).app
          (ULift.up (Discrete.mk z))) ((EtaleSiteHom.α f Q z).hom)) ∧
    (∀ k, γ.val.app (op (opensSite.obj ⊤))
        (etaleSectionPullbackPub A.toSource hM.1 hU Pres.neg Z₀ (opensSite.obj ⊤) pt (y k)) =
      (uD.hom.app F₁).hom.app (op (opens.functor.obj ⊤)) (modelM.hom.app (op ⊤) (ULift.up
        (letI := A.isClosedImmersion; Scheme.Modules.Hom.app A.i.conormalObjIsoPullbackKer.hom ⊤ (w₁ k))))))) →
    ∀ [Algebra k Γ(D.P, ⊤)] (_ : ∀ x, algebraMap k Γ(D.P, ⊤) x = s.appTop ((Scheme.ΓSpecIso (.of k)).inv x)),
    let Z₀ := (normalSheafChartEtaleObject D).object
    ∃ (y : Fin n → Pres.neg.val.obj (op Z₀)) (M₀ : D.U.Modules)
      (ω : KaehlerDifferential k Γ(D.P, ⊤) →ₛₗ[D.i.appTop.hom] Γ(M₀, ⊤))
      (v₀ : Γ(M₀, ⊤) ≃+ Pres.zero.val.obj (op Z₀))
      (ub : Fin n → ModuleCat.sectionsSubmodule (etaleSectionsFunctor hE.M₁.carrier Z₀)),
      (∀ i, (ub i).1 (Functor.elementsMk Z₀.V.obj (op D.U) (𝟙 D.U)) = B₀ i) ∧
      (∀ i h, evaluateSheafDualSection (structureSheafCommRing M.X.toSchPseudofunctor) Pres.neg Z₀
        (y h) (hE.dualIso₁.hom.val.app (op Z₀) (stackFiniteLocallyFree_toEtaleSection hE.M₁ (op Z₀) (ub i))) =
          if i = h then 1 else 0) ∧
      (∀ (r : Γ(D.U, ⊤)) x, v₀ (r • x) =
        chartRingSection M.X Z₀ ((representedGlobalSectionsEvaluation D.U).symm r) • v₀ x) ∧
      (∀ i, v₀ (ω (KaehlerDifferential.D k Γ(D.P, ⊤) (α i))) =
        Pres.differential.val.app (op Z₀) (y i)) ∧
  (
  let R := structureSheafCommRing M.X.toSchPseudofunctor
  let Z₀ := (normalSheafChartEtaleObject D).object
  let hU : IsDeligneMumford (schemeStack D.U) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj D.U)
  let hP : IsDeligneMumford (schemeStack D.P) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj D.P)
  let RU := structureSheafCommRing (schemeStack D.U).toSchPseudofunctor
  let η : Sheaf.RingedToposMorphism R RU := inducedEtaleRingedToposMorphism D.toSource hM.1 hU
  let pull : DifferentialStackModules M.X ⥤ SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing (schemeStack D.U).toSchPseudofunctor)) := Sheaf.modulePullback R RU η
  let D₁ := dmStackDerivedPullback D.toSource hM.1 hU
  letI : pull.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R RU η).choose
  let trivialChart := ((schemeEtaleComparisonFunctor D.U).obj (Scheme.Etale.mk (𝟙 D.U))).object
  let opensSite := zariskiRestrictionSiteFunctor (schemeStack D.U).toSchPseudofunctor D.U trivialChart.v trivialChart.isEtale
  let opens : D.U.Opens ≌ AsSmall.{1} D.U.Opens := AsSmall.equiv
  let eps := SchemeEtaleZariski.etaleZariskiRingedToposMorphism D.U
  let uD := eqToIso (Sheaf.moduleDirectImage_comp_underlying eps)
  ∃ (F₁ : SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing (schemeStack D.U).toSchPseudofunctor)))
    (modelM : uliftModulePresheaf.{1} D.U.ringCatSheaf.obj ((Scheme.Modules.pullback D.i).obj D.i.ker.sheaf).val ≅
      schemeEtaleZariskiModulePresheaf D.U F₁)
    (IP : RelativeDmCotangentPresentation (schemeStackMap D.i))
    (closed : (DerivedCategory.TStructure.t.truncGE (-1)).obj (IP.cotangentObject hU hP.isAlgebraicStack) ≅
      ((DerivedCategory.singleFunctor _ 0).obj F₁)⟦(1 : ℤ)⟧)
    (γ : pull.obj Pres.neg ⟶ F₁)
    (pt : (sectionPairPresheaf D.toSource Z₀ hM.1 hU).obj (op (opensSite.obj ⊤))),
    isChartConormalEnd D.i IP F₁ modelM closed ∧
    RepresentsInDegree pull D₁ (Sheaf.ringedToposPullbackCochainComparison R RU η) (-1)
      (double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0) Pres.differential (by decide)) F₁
      (D₁.map (Pres.iso.hom ≫ E.morphism) ≫ (RelativeDmCotangentDescent hM.1 hU hB.1 hP.isAlgebraicStack p.left (schemeStackMap D.i)
        D.toSource D.toTarget D.overTarget.symm E.presentation IP).val ≫ conormalTruncationMap closed)
      (pull.map (doubleXIso₀ Pres.differential (show (ComplexShape.up ℤ).Rel (-1) 0 by decide)).hom ≫ γ) ∧
    (∃ f : ((sliceChartFunctor hM.1 Z₀).obj (opensSite.obj ⊤)).left ⟶ Z₀,
      f = ((sliceChartFunctor hM.1 Z₀).obj (opensSite.obj ⊤)).hom ∧ pt.1 = EtaleSiteHom.φ f ∧
      ∀ (Q : Scheme.{0}ᵒᵖ) (z : (opensSite.obj ⊤).V.obj.obj Q),
        HEq (((Pseudofunctor.StrongTrans.isoApp pt.2.symm ⟨Q⟩).hom.toNatTrans).app
          (ULift.up (Discrete.mk z))) ((EtaleSiteHom.α f Q z).hom)) ∧
    (∀ k, γ.val.app (op (opensSite.obj ⊤))
        (etaleSectionPullbackPub D.toSource hM.1 hU Pres.neg Z₀ (opensSite.obj ⊤) pt (y k)) =
      (uD.hom.app F₁).hom.app (op (opens.functor.obj ⊤)) (modelM.hom.app (op ⊤) (ULift.up
        (letI := D.isClosedImmersion; Scheme.Modules.Hom.app D.i.conormalObjIsoPullbackKer.hom ⊤ (w' k)))))) := by
  intro w₁ w' fv Pres reps
  refine reps.elim fun y zz => zz.elim fun ub zz => zz.elim fun hub zz =>
    zz.elim fun hpair rep => ?_
  have rr := coneSpecialization_restrictFrameValues hM.1 hB.1 E.presentation Pres E.morphism
    a pb w₁ y rep
  refine (coneSpecialization_pairingRestriction (S := B.X) hM.1 Pres hE.M₁ hE.dualIso₁ A D a
    y ub (fun i => b₀ i) hub hpair).elim fun ub' zz => zz.elim fun hu hp => ?_
  refine coneSpecialization_frameRepresentative hM hB p E hE κ D s es hs hpos n α B₀ v' ev
    ⟨_, ub', fun i => (hu i).trans (hB₀ i).symm, hp, ?_⟩
  refine rr.elim fun L zz => zz.elim fun model zz => zz.elim fun I zz =>
    zz.elim fun cl zz => zz.elim fun γ zz => zz.elim fun pt zz =>
    zz.elim fun epi zz => zz.elim fun hend zz => zz.elim fun hrep zz =>
    zz.elim fun hpt heval => ?_
  refine ⟨L, model, I, cl, γ, pt, epi, hend, hrep, hpt, fun i => ?_⟩
  let opens : D.U.Opens ≌ AsSmall.{1} D.U.Opens := AsSmall.equiv
  let eps := SchemeEtaleZariski.etaleZariskiRingedToposMorphism D.U
  let uD := eqToIso (Sheaf.moduleDirectImage_comp_underlying eps)
  exact (heval i).trans (congrArg (fun z => (uD.hom.app L).hom.app
    (op (opens.functor.obj ⊤)) (model.hom.app (op ⊤) (ULift.up
      (letI := D.isClosedImmersion
       Scheme.Modules.Hom.app D.i.conormalObjIsoPullbackKer.hom ⊤ z)))) (fv i))

end HodgeAtoms
