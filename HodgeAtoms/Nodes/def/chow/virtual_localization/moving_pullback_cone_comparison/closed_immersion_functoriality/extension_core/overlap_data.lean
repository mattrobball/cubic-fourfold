module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.lift_representative
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.axis_evaluation
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.sum_equiv
public import HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class
public import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback.api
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

open CategoryTheory.Pseudofunctor.CoGrothendieck (map)
open scoped Classical
set_option backward.isDefEq.respectTransparency false in
/-- A nested affine chart equipped with a conormal representative on the ambient
chart, dual frames, and marked coordinates on the sum bundle. -/
@[blueprint "HodgeAtoms.Stack.coneSpecialization_overlapData"]
def coneSpecialization_overlapData {k : Type} [Field k] {X F S : StackInGroupoids.{0}}
    {p : StackInGroupoids.Hom X S} (hX : IsDeligneMumford X) (hF : IsDeligneMumford F)
    (hS : IsAlgebraicStack S) (A : RelativeDmCotangentPresentation p)
    {K : DerivedCategory Mod(X.toSchPseudofunctor)} (P : GlobalTwoTermPresentation X hX K)
    (m : K ⟶ A.cotangentObject hX hS)
    (f : StackInGroupoids.Hom F X) (B : StackFiniteLocallyFreeModule X)
    (dual : (SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj
      (stackFiniteLocallyFree_toEtale B) ≅ P.neg.dual)
    (N : StackFiniteLocallyFreeModule F) (ν : StackConormalSurjection f N)
    {r : ℕ} (V : AlgebraicVectorBundleTotalSpaceZeroSection F hF r
      (stackFiniteLocallyFree_biprod (stackFiniteLocallyFree_pullback f B)
        (stackFiniteLocallyFree_pullback (𝟙 F.toSchPseudofunctor) N)))
    (W : RelativeConeEmbeddingChart p) [IsAffine W.P] [Algebra k Γ(W.P, ⊤)]
    (I J : Ideal Γ(W.P, ⊤)) {n l : ℕ} (α : Fin n → Γ(W.P, ⊤)) (β : Fin l → Γ(W.P, ⊤))
    (τ : StackInGroupoids.Hom (schemeStack (Spec (.of (MvPolynomial (Fin n ⊕ Fin l)
      (Γ(W.P, ⊤) ⧸ J))))) V.total) : Prop :=
  letI := W.isClosedImmersion
  let Z := (normalSheafChartEtaleObject W).object
  let Q := stackFiniteLocallyFree_pullback f B
  let U := stackFiniteLocallyFree_pullback (𝟙 F.toSchPseudofunctor) N
  let L := stackFiniteLocallyFree_biprod Q U
  ∃ (z : F.toSchPseudofunctor.CoGrothendieck)
    (_ : IsAffine z.base) (a : (map f).obj z ⟶ W.point) (hc : AlgebraicGeometry.IsClosedImmersion a.base)
    (ht : Nonempty (IsTerminal (CostructuredArrow.mk a))),
    let C : ClosedBaseChangeChart f := ⟨W.U,W.toSource,z,a,hc,ht⟩
    let j : z.base ⟶ W.U := a.base
    ∃ (sm : IsRepresentableWith (HoldsViaSome @Smooth) C.t)
      (e : (Γ(W.P, ⊤) ⧸ J) ≃+* Γ(z.base, ⊤))
      (a₁ : Fin n → Γ(W.i.ker.sheaf, ⊤)) (a₂ : Fin l → Γ(j.ker.sheaf, ⊤))
      (y : Fin n → P.neg.val.obj (op Z))
      (M : W.U.Modules)
      (ω : KaehlerDifferential k Γ(W.P, ⊤) →ₛₗ[W.i.appTop.hom] Γ(M, ⊤))
      (v : Γ(M, ⊤) ≃+ P.zero.val.obj (op Z))
      (b₀ : Module.Basis (Fin n) Γ(W.U, ⊤) (B.carrier.val.obj (op W.point)))
      (b : Fin n → Q.carrier.val.obj (op z))
      (c : Module.Basis (Fin l) Γ(z.base, ⊤) (U.carrier.val.obj (op z)))
      (s : Fin n ⊕ Fin l → L.carrier.val.obj (op z))
      (ub : Fin n → ModuleCat.sectionsSubmodule (etaleSectionsFunctor B.carrier Z))
      (θ : Fin l → Γ((N.pullback z).dual.obj, ⊤))
      (t : (map V.proj).obj (schemePointObject τ) ⟶ z),
      IsAffine W.U ∧
      I = RingHom.ker W.i.appTop.hom ∧ J = RingHom.ker (j ≫ W.i).appTop.hom ∧
      (∀ x, e (Ideal.Quotient.mk J x) = (j ≫ W.i).appTop x) ∧
      (∀ i, W.i.ker.sheafι.app ⊤ (a₁ i) = α i) ∧
      (∀ i, j.ker.sheafι.app ⊤ (a₂ i) = W.i.appTop (β i)) ∧
      (∀ i, (ν.map C sm).app ⊤ (θ i) = -(Scheme.Modules.Hom.app j.conormalObjIsoPullbackKer.inv ⊤
        (j.pullbackSections j.ker.sheaf ⊤ (a₂ i)))) ∧
      (∀ i, (eqToHom (stackFiniteLocallyFree_pullback_carrier_val f B)).app (op z) (b i) =
        B.carrier.val.map a.op (b₀ i)) ∧
      (∀ i, (stackFiniteLocallyFree_biprod_fst Q U).val.app (op z) (s (.inl i)) = b i ∧
        (stackFiniteLocallyFree_biprod_snd Q U).val.app (op z) (s (.inl i)) = 0) ∧
      (∀ i, (stackFiniteLocallyFree_biprod_fst Q U).val.app (op z) (s (.inr i)) = 0 ∧
        (stackFiniteLocallyFree_biprod_snd Q U).val.app (op z) (s (.inr i)) = c i) ∧
      (∀ i, (ub i).1 (Functor.elementsMk Z.V.obj (op W.U) (𝟙 W.U)) = b₀ i) ∧
      (∀ i h, evaluateSheafDualSection (structureSheafCommRing X.toSchPseudofunctor) P.neg Z
        (y h) (dual.hom.val.app (op Z) (stackFiniteLocallyFree_toEtaleSection B (op Z) (ub i))) =
          if i = h then 1 else 0) ∧
      (∀ i h,
        let t := ((Scheme.Modules.pullbackId z.base).hom.app (N.pullback z).obj).app ⊤
            ((N.pullbackIso z).hom.app (op (Over.mk (𝟙 z))) (c h))
        (verticalEvaluation (N.pullback z) t).app ⊤ (θ i) =
                if i = h then (1 : Γ(z.base, ⊤)) else 0) ∧
      (∀ (r : Γ(W.U, ⊤)) x, v (r • x) =
        chartRingSection X Z ((representedGlobalSectionsEvaluation W.U).symm r) • v x) ∧
      (∀ i, v (ω (KaehlerDifferential.D k Γ(W.P, ⊤) (α i))) =
        P.differential.val.app (op Z) (y i)) ∧
      t.base = Spec.map (CommRingCat.ofHom MvPolynomial.C) ≫
        (Spec.map (CommRingCat.ofHom e.symm.toRingHom) ≫ z.base.isoSpec.inv) ∧
      (∀ {x : F.toSchPseudofunctor.CoGrothendieck} [IsAffine x.base]
        (γ : x ⟶ (map V.proj).obj (schemePointObject τ)),
        L.carrier.val.map γ.op (V.universal.1 (op (schemePointObject τ))) =
          -(∑ i, γ.base.appTop ((Scheme.ΓSpecIso _).inv (MvPolynomial.X i)) •
            (show L.carrier.val.obj (op x) from L.carrier.val.map (γ ≫ t).op (s i)))) ∧
  let w := fun k => letI := W.isClosedImmersion
                    Scheme.Modules.Hom.app W.i.conormalObjIsoPullbackKer.inv ⊤
                      (W.i.pullbackSections W.i.ker.sheaf ⊤ (a₁ k))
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
        (letI := W.isClosedImmersion; Scheme.Modules.Hom.app W.i.conormalObjIsoPullbackKer.hom ⊤ (w k))))))

end HodgeAtoms.Stack
