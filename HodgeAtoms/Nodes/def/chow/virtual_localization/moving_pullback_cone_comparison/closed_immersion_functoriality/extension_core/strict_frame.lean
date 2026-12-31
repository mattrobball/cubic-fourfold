module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.strict_representative
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.conormal_frame.api
import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.paired_splitting
import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.chart_sections
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.affine_frame
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.arrow_homotopy.support_charts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.grr_stack_resolution_cutoff
import StacksFrontier.AlgebraicGeometry.Spaces.AffineDerivedEquivalence
import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.frame_of_values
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
set_option cleanup.letToHave false in
theorem coneSpecialization_strictFrame
    {K : Type} [Field K] {X S : StackOver (Spec (CommRingCat.of K))} {b : ℤ}
    (hX : IsSeparatedDMFiniteType X) (hS : SmoothAlgebraicStackOfDimension S b)
    (p : StackOver.Hom X S)
    (E : RelativePerfectObstructionTheory p.left hX.1 hS.1) {r₁ r₀ : ℕ}
    (H : BehrendFantechiConeWitness hX hS p E r₁ r₀)
    (κ : double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0)
      (E.resolution.d (-1) 0) (by decide) ≅ E.resolution)
    (W : RelativeConeEmbeddingChart p.left) [IsAffine W.U] :
    letI := W.isClosedImmersion
    let R := structureSheafCommRing X.X.toSchPseudofunctor
    let Z := (normalSheafChartEtaleObject W).object
    ∀ (Ω : QuasicoherentSheaf W.U)
      (diff : W.i.conormal.obj ⟶ Ω.obj)
      (k : R.obj.obj (op Z) ≃+* Γ(W.U, ⊤))
      (a₀ : (E.resolution.X 0).val.obj (op Z) ≃+ Γ(Ω.obj, ⊤))
      (w : (E.resolution.X (-1)).val.obj (op Z) → Γ(W.i.conormal.obj, ⊤))
      (_ : ∀ r, k.symm r = chartRingSection X.X Z ((representedGlobalSectionsEvaluation W.U).symm r))
      (_ : ∀ (r : R.obj.obj (op Z)) t, a₀ (r • t) = k r • a₀ t)
      (_ : ∀ t, a₀ ((E.resolution.d (-1) 0).val.app (op Z) t) = Scheme.Modules.Hom.app diff ⊤ (w t))
      (_ :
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
    (γ : pull.obj (E.resolution.X (-1)) ⟶ M)
    (pt : (sectionPairPresheaf W.toSource Z hX.1 hU).obj (op (opensSite.obj ⊤))),
    isChartConormalEnd W.i I M modelM closed ∧
    RepresentsInDegree pull D (Sheaf.ringedToposPullbackCochainComparison R RU η) (-1)
      (double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0) (E.resolution.d (-1) 0) (by decide)) M
      (D.map ((DerivedCategory.Q.mapIso κ).hom ≫ E.morphism) ≫ (RelativeDmCotangentDescent hX.1 hU hS.1 hP.isAlgebraicStack p.left (schemeStackMap W.i)
        W.toSource W.toTarget W.overTarget.symm E.presentation I).val ≫ conormalTruncationMap closed)
      (pull.map (doubleXIso₀ (E.resolution.d (-1) 0) (show (ComplexShape.up ℤ).Rel (-1) 0 by decide)).hom ≫ γ) ∧
    (∃ f : ((sliceChartFunctor hX.1 Z).obj (opensSite.obj ⊤)).left ⟶ Z,
      f = ((sliceChartFunctor hX.1 Z).obj (opensSite.obj ⊤)).hom ∧ pt.1 = EtaleSiteHom.φ f ∧
      ∀ (Q : Scheme.{0}ᵒᵖ) (z : (opensSite.obj ⊤).V.obj.obj Q),
        HEq (((Pseudofunctor.StrongTrans.isoApp pt.2.symm ⟨Q⟩).hom.toNatTrans).app
          (ULift.up (Discrete.mk z))) ((EtaleSiteHom.α f Q z).hom)) ∧
    (∀ t, γ.val.app (op (opensSite.obj ⊤))
        (etaleSectionPullbackPub W.toSource hX.1 hU (E.resolution.X (-1)) Z (opensSite.obj ⊤) pt t) =
      (uD.hom.app M).hom.app (op (opens.functor.obj ⊤)) (modelM.hom.app (op ⊤) (ULift.up
        (letI := W.isClosedImmersion; Scheme.Modules.Hom.app W.i.conormalObjIsoPullbackKer.hom ⊤ (w t))))))
      {n : ℕ} (y : Fin n → (E.resolution.X (-1)).val.obj (op Z))
      (B : Module.Basis (Fin n) Γ(W.U, ⊤) (H.M₁.carrier.val.obj (op W.point)))
      (ub : Fin n → ModuleCat.sectionsSubmodule (etaleSectionsFunctor H.M₁.carrier Z))
      (_ : ∀ i, (ub i).1 (Functor.elementsMk Z.V.obj (op W.U) (𝟙 W.U)) = B i)
      (_ : ∀ i h, evaluateSheafDualSection R (E.resolution.X (-1)) Z
        (y h) (H.dualIso₁.hom.val.app (op Z) (stackFiniteLocallyFree_toEtaleSection H.M₁ (op Z) (ub i))) =
          if i = h then 1 else 0),
    IsConormalFrame hX.1 hS.1 E.presentation (E.resolution.d (-1) 0)
      ((DerivedCategory.Q.mapIso κ).hom ≫ E.morphism) H.M₁ H.dualIso₁ W (fun i => w (y i)) B ∧
    ∀ (z : X.X.toSchPseudofunctor.CoGrothendieck) (ψ : z ⟶ W.point) [IsAffine z.base],
      let T := Over.mk (W.pointBase ψ)
      let O := (ringCatSheaf (StackBigFlatSite.structureSheaf X.X.toSchPseudofunctor X.X.isGroupoid)).obj.obj (op z)
      let F := fun u : Fin n → Γ(T.left, ⊤) => ∑ i, (show O from u i) •
        (show H.M₁.carrier.val.obj (op z) from H.M₁.carrier.val.map ψ.op (B i))
      ∀ b, ∃ v : (Scheme.Modules.pullback T.hom).obj Ω.obj ⟶ 𝟙_ T.left.Modules,
        H.δ.val.app (op z) b = F (fun i =>
          ((Scheme.Modules.pullback T.hom).map diff ≫ v).app ⊤
            (T.hom.pullbackSections W.i.conormal.obj ⊤ (w (y i)))) := by
  refine fun Ω diff k a₀ w hk ha₀ hw hrep {n} y B ub hub hpair => ?_
  let Z := (normalSheafChartEtaleObject W).object
  let := W.isClosedImmersion
  let P : GlobalTwoTermPresentation X.X hX.1 (DerivedCategory.Q.obj E.resolution) :=
      RingedSiteGlobalTwoTermPresentation.mk
        (R := ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor))
        (E := DerivedCategory.Q.obj E.resolution) _ _ (E.resolution.d (-1) 0)
        E.finiteLocallyFreeMinusOne E.finiteLocallyFreeZero (DerivedCategory.Q.mapIso κ)
  have hz : IsAffineEtaleObject Z := isAffineEtaleObject_schemeChart W.toSource W.etale
  obtain ⟨l, ι, π, hlin, hs, hi, hdual⟩ :=
    coneSpecialization_pairedSplitting hX.1 P H.M₁ H.dualIso₁ W k hk y B ub hub hpair
  constructor
  · refine coneSpecialization_frameOfValues (X := X.toOver.left) (S := S.toOver.left) (p := p.left) hX.1 hS.1 E.presentation (E.resolution.d (-1) 0)
      ((DerivedCategory.Q.mapIso κ).hom ≫ E.morphism) H.M₁ H.dualIso₁ W w B y ?_
      ⟨ι, π, ub, hs, hi, hdual, hub⟩
    exact hrep
  · obtain ⟨m, ι₀, π₀, hs₀⟩ := affineFrameSplitting hX.1 Z hz (E.resolution.X 0) E.finiteLocallyFreeZero
    obtain ⟨hf, hp⟩ := etaleAffineSectionsFiniteProjectiveCommRing hX.1 (E.resolution.X 0) E.finiteLocallyFreeZero Z hz
    have : RingHomInvPair k.toRingHom k.symm.toRingHom := RingHomInvPair.of_ringEquiv k
    have : RingHomInvPair k.symm.toRingHom k.toRingHom := RingHomInvPair.of_ringEquiv_symm k
    let e₀ : (E.resolution.X 0).val.obj (op Z) ≃ₛₗ[k.toRingHom] Γ(Ω.obj, ⊤) :=
      { a₀ with map_smul' := ha₀ }
    have : Module.Finite Γ(W.U, ⊤) Γ(Ω.obj, ⊤) :=
      Module.Finite.of_surjective e₀.toLinearMap e₀.surjective
    have : Module.Projective Γ(W.U, ⊤) Γ(Ω.obj, ⊤) := Module.Projective.of_equiv e₀
    let := Module.Free.of_basis B.dualBasis
    let := Module.Finite.of_basis B.dualBasis
    refine coneSpecialization_tangentCondition W Ω diff H.δ k ?_ (E.resolution.d (-1) 0) H.dualIso₁ H.dualIso₀
      H.dualIsoEq ι π hs ι₀ π₀ hs₀ y ub B hi hdual hub l a₀ hlin ha₀ (fun i => w (y i))
      (fun i => hw (y i))
    intro M
    obtain ⟨e, hs', he'⟩ := coneSpecialization_chartSections hX.1 M W
    refine ⟨e, fun r x => ?_, he'⟩
    have h := hs' (k r) x
    rw [← hk, k.symm_apply_apply] at h
    exact h

end HodgeAtoms.Stack
