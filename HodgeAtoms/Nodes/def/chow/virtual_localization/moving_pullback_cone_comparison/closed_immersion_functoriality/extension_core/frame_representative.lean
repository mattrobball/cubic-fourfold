module
import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.local_cone_closed_substack_chart_data.cone_translation
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.strict_given
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.strict_of_epi
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.left_evaluation
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.frame_differential
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.ambient_ring
import HodgeAtoms.Nodes.def.stack_layer.relative_perfect_obstruction_theory
public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Pretriangulated
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
open CategoryTheory.Pseudofunctor.CoGrothendieck (map)
open TauCeti.SheafOfModules (ringCatSheaf)


set_option autoImplicit false
attribute [local instance] smallEtaleHasDerivedCategory etaleSite_hasPullbacks
attribute [local irreducible] Sheaf.moduleDirectImage Sheaf.modulePullback inducedEtaleRingedToposMorphism structureSheafCommRing
set_option cleanup.letToHave false

open Opposite TopologicalSpace Order

open scoped Classical

open scoped AlgebraicGeometry


open TauCeti.AlgebraicGeometry.Spaces CochainComplex DerivedCategory HomologicalComplex CategoryTheory.Limits

-- Module over sections on the big site, Category (Over Z₀) and HasDerivedCategory need unfolding.
set_option backward.isDefEq.respectTransparency false in
/-- An epimorphic conormal representative on a smooth affine chart supplies
the differential on the prescribed equations, with the same pairing and evaluations. -/
theorem coneSpecialization_frameRepresentative
    {k : Type} [Field k] {M B : StackOver (Spec (CommRingCat.of k))} {b : ℤ}
    (hM : IsSeparatedDMFiniteType M)
    (hB : SmoothAlgebraicStackOfDimension B b)
    (p : StackOver.Hom M B) {r₁ r₀ : ℕ}
    (E : RelativePerfectObstructionTheory p.left hM.1 hB.1)
    (hE : BehrendFantechiConeWitness hM hB p E r₁ r₀)
      (κ : HomologicalComplex.double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0)
          (E.resolution.d (-1) 0) (by decide) ≅ E.resolution)
    (A : RelativeConeEmbeddingChart p.left) [IsAffine A.U] [IsAffine A.P] [AlgebraicGeometry.IsIntegral A.P]
    (s : A.P ⟶ Spec (.of k)) (es : A.toTarget.vcomp B.toBase = schemeStackMap s)
    (hs : SmoothOfRelativeDimension (b + (r₀ : ℤ)).toNat s)
    (hpos : 0 ≤ b + (r₀ : ℤ)) (n : ℕ) (α : Fin n → Γ(A.P, ⊤)) :
  let Pres : GlobalTwoTermPresentation M.X hM.1 (DerivedCategory.Q.obj E.resolution) :=
    RingedSiteGlobalTwoTermPresentation.mk
      (R := TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing M.X.toSchPseudofunctor))
      (E := DerivedCategory.Q.obj E.resolution) _ _ (E.resolution.d (-1) 0)
      E.finiteLocallyFreeMinusOne E.finiteLocallyFreeZero (DerivedCategory.Q.mapIso κ)
  letI := A.isClosedImmersion
    ∀ (b₀ : Module.Basis (Fin n) Γ(A.U, ⊤) (hE.M₁.carrier.val.obj (op A.point)))
      (v : Fin n → Γ(A.i.ker.sheaf, ⊤)) (_ : ∀ i, A.i.ker.sheafι.app ⊤ (v i) = α i),
    let w₁ := fun i => Scheme.Modules.Hom.app A.i.conormalObjIsoPullbackKer.inv ⊤
      (A.i.pullbackSections A.i.ker.sheaf ⊤ (v i))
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
    ∀ [Algebra k Γ(A.P, ⊤)] (_ : ∀ x, algebraMap k Γ(A.P, ⊤) x = s.appTop ((Scheme.ΓSpecIso (.of k)).inv x)),
    let Z₀ := (normalSheafChartEtaleObject A).object
    ∃ (y : Fin n → Pres.neg.val.obj (op Z₀)) (M₀ : A.U.Modules)
      (ω : KaehlerDifferential k Γ(A.P, ⊤) →ₛₗ[A.i.appTop.hom] Γ(M₀, ⊤))
      (v₀ : Γ(M₀, ⊤) ≃+ Pres.zero.val.obj (op Z₀))
      (ub : Fin n → ModuleCat.sectionsSubmodule (etaleSectionsFunctor hE.M₁.carrier Z₀)),
      (∀ i, (ub i).1 (Functor.elementsMk Z₀.V.obj (op A.U) (𝟙 A.U)) = b₀ i) ∧
      (∀ i h, evaluateSheafDualSection (structureSheafCommRing M.X.toSchPseudofunctor) Pres.neg Z₀
        (y h) (hE.dualIso₁.hom.val.app (op Z₀) (stackFiniteLocallyFree_toEtaleSection hE.M₁ (op Z₀) (ub i))) =
          if i = h then 1 else 0) ∧
      (∀ (r : Γ(A.U, ⊤)) x, v₀ (r • x) =
        chartRingSection M.X Z₀ ((representedGlobalSectionsEvaluation A.U).symm r) • v₀ x) ∧
      (∀ i, v₀ (ω (KaehlerDifferential.D k Γ(A.P, ⊤) (α i))) =
        Pres.differential.val.app (op Z₀) (y i)) ∧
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
    isChartConormalEnd A.i IP F₁ modelM closed ∧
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
        (letI := A.isClosedImmersion; Scheme.Modules.Hom.app A.i.conormalObjIsoPullbackKer.hom ⊤ (w₁ k)))))) := by
  intro Pres b₀ v ev w₁ rep alg ha
  have := A.isClosedImmersion
  refine rep.elim fun y zz => zz.elim fun ub zz => zz.elim fun hub zz =>
    zz.elim fun hpair zz => zz.elim fun F₁ zz => zz.elim fun modelM zz =>
    zz.elim fun IP zz => zz.elim fun cl zz => zz.elim fun γ zz => zz.elim fun pt zz =>
    zz.elim fun hepi zz => zz.elim fun hend zz => zz.elim fun hrep zz => zz.elim fun hpt heval => ?_
  refine (coneSpecialization_strictGiven hM hB p E hE κ A s hs hpos F₁ modelM IP cl γ hend hrep hepi).elim
    fun atlas zz => zz.elim fun Ω zz => zz.elim fun diff zz => zz.elim fun e zz =>
    zz.elim fun a₀ zz => zz.elim fun w zz => zz.elim fun hd zz => zz.elim fun he zz =>
    zz.elim fun ha₀ zz => zz.elim fun hw zz => zz.elim fun pt' zz => zz.elim fun hpt' ev' => ?_
  have hpts : pt' = pt := by
    obtain ⟨_, rfl, h₁, h₂⟩ := hpt'
    obtain ⟨_, rfl, h₃, h₄⟩ := hpt
    exact sectionPair_ext_inv_app A.toSource hM.1 _ _ _ pt' pt
      (h₁.trans h₃.symm) (fun Q z => (h₂ Q z).trans (h₄ Q z).symm)
  have hw₁ (i) : w (y i) = w₁ i := by
    refine conormalModel_injective A.i modelM _ _ ?_
    refine chartTopSection_injective A.U F₁ _ _ ?_
    have hh := ev' (y i)
    rw [hpts] at hh
    exact hh.symm.trans (heval i)
  have : Algebra.Smooth k Γ(A.P, ⊤) := by
    obtain ⟨alg',ha',hs',_⟩ := coneSpecialization_ambientRing A.P s (b + (r₀ : ℤ)).toNat
    have eq : alg = alg' := Algebra.algebra_ext alg alg' fun x => (ha x).trans (ha' x).symm
    subst alg'
    exact hs'
  obtain ⟨hfin,hproj⟩ := (Scheme.Modules.isFiniteLocallyFree_iff_forall_isAffineOpen Ω.obj).mp
    (isFiniteLocallyFree_of_isChartCotangentDifferential hB.1 atlas A _ _ hd) ⊤ (isAffineOpen_top A.U)
  obtain ⟨ω,hω⟩ := coneSpecialization_frameDifferential hB.1 atlas A Ω.obj diff hd B.toBase s es ha v
  refine ⟨y,Ω.obj,ω,a₀.symm,ub,hub,hpair,?_,?_,F₁,modelM,IP,cl,γ,pt,hend,hrep,hpt,heval⟩
  · intro r x
    rw [← he r]
    apply a₀.injective
    rw [ha₀, a₀.apply_symm_apply, a₀.apply_symm_apply, e.apply_symm_apply]
  · intro i
    apply a₀.injective
    rw [a₀.apply_symm_apply, ← ev i, hω, hw, hw₁]

end HodgeAtoms.Stack
