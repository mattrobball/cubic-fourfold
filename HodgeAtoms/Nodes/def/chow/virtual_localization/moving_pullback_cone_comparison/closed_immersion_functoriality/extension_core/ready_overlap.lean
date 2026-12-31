module
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.overlap_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.relative_cech_identity_chart_comparison.chart_function_linear
public import HodgeAtoms.Nodes.def.vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_biprod
public import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback.api
import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.overlap_data.api

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.normalized_input
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.vertical_conormal
import HodgeAtoms.Nodes.def.stack_layer.relative_perfect_obstruction_theory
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

open scoped AlgebraicGeometry

open TauCeti.AlgebraicGeometry.Spaces CochainComplex DerivedCategory HomologicalComplex CategoryTheory.Limits
-- The Module on big-site sections and Category (Over Z₀) require unfolding.
set_option backward.isDefEq.respectTransparency false in
/-- The chosen conormal evaluations and differential representatives give the overlap
comparison on any adapted polynomial chart of the sum bundle. -/
theorem coneSpecialization_readyOverlap
    {k : Type} [Field k] {W M B : StackOver (Spec (CommRingCat.of k))} {b : ℤ}
    (hW : IsSeparatedDMFiniteType W) (hM : IsSeparatedDMFiniteType M)
    (hB : SmoothAlgebraicStackOfDimension B b)
    (w : StackOver.Hom W M) (p : StackOver.Hom M B)
    {r₁ r₀ : ℕ}
    (E : RelativePerfectObstructionTheory p.left hM.1 hB.1)
    (hE : BehrendFantechiConeWitness hM hB p E r₁ r₀)
      (κ : HomologicalComplex.double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0)
          (E.resolution.d (-1) 0) (by decide) ≅ E.resolution)
    (N : StackFiniteLocallyFreeModule W.X) :
  let Q := stackFiniteLocallyFree_pullback w.left hE.M₁
  let U := stackFiniteLocallyFree_pullback (𝟙 W.X.toSchPseudofunctor) N
  let Pres : GlobalTwoTermPresentation M.X hM.1 (DerivedCategory.Q.obj E.resolution) :=
    RingedSiteGlobalTwoTermPresentation.mk
      (R := TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing M.X.toSchPseudofunctor))
      (E := DerivedCategory.Q.obj E.resolution) _ _ (E.resolution.d (-1) 0)
      E.finiteLocallyFreeMinusOne E.finiteLocallyFreeZero (DerivedCategory.Q.mapIso κ)
  let C₀ := stackFiniteLocallyFree_biprod Q U
  ∀ (ν : StackConormalSurjection w.left N)
    {d : ℕ} (L : AlgebraicVectorBundleTotalSpaceZeroSection W.X hW.1 d C₀)
    (A : RelativeConeEmbeddingChart p.left) [IsAffine A.U] [IsAffine A.P]
    (s : A.P ⟶ Spec (.of k)) (z : W.X.toSchPseudofunctor.CoGrothendieck) [IsAffine z.base]
    (jZ : z.base ⟶ A.U),
    letI := A.isClosedImmersion
    ∀ (aZ : (map w.left).obj z ⟶ A.point) (_hbase : aZ.base = jZ)
      (hc : AlgebraicGeometry.IsClosedImmersion aZ.base)
      (htm : Nonempty (IsTerminal (CostructuredArrow.mk aZ)))
      (sm : IsRepresentableWith (HoldsViaSome @Smooth) A.toSource)
      (n l : ℕ) (α : Fin n → Γ(A.P, ⊤)) (β : Fin l → Γ(A.P, ⊤))
      (b₀ : Module.Basis (Fin n) Γ(A.U, ⊤) (hE.M₁.carrier.val.obj (op A.point)))
      (b₁ : Module.Basis (Fin n) Γ(z.base, ⊤) (Q.carrier.val.obj (op z)))
      (c₀ : Module.Basis (Fin l) Γ(z.base, ⊤) (U.carrier.val.obj (op z)))
      (v : Fin n → Γ(A.i.ker.sheaf, ⊤))
      (v₂ : Fin l → Γ(aZ.base.ker.sheaf, ⊤)) (θ : Fin l → Γ((N.pullback z).dual.obj, ⊤)),
    let C : ClosedBaseChangeChart w.left := ⟨A.U,A.toSource,z,aZ,hc,htm⟩
    let w₁ := fun i => Scheme.Modules.Hom.app A.i.conormalObjIsoPullbackKer.inv ⊤
      (A.i.pullbackSections A.i.ker.sheaf ⊤ (v i))
    (∀ i, A.i.ker.sheafι.app ⊤ (v i) = α i) →
    (∀ i, aZ.base.ker.sheafι.app ⊤ (v₂ i) = A.i.appTop (β i)) →
    (∀ i, (ν.map C sm).app ⊤ (θ i) = -(Scheme.Modules.Hom.app aZ.base.conormalObjIsoPullbackKer.inv ⊤
      (aZ.base.pullbackSections aZ.base.ker.sheaf ⊤ (v₂ i)))) →
    (∀ i, (eqToHom (stackFiniteLocallyFree_pullback_carrier_val w.left hE.M₁)).app (op z) (b₁ i) =
      hE.M₁.carrier.val.map aZ.op (b₀ i)) →
    (∀ i h,
      let u := ((Scheme.Modules.pullbackId z.base).hom.app (N.pullback z).obj).app ⊤
          ((N.pullbackIso z).hom.app (op (Over.mk (𝟙 z))) (c₀ h))
      (verticalEvaluation (N.pullback z) u).app ⊤ (θ i) = if i = h then (1 : Γ(z.base, ⊤)) else 0) →
    (∀ [Algebra k Γ(A.P, ⊤)] (_ : ∀ x, algebraMap k Γ(A.P, ⊤) x = s.appTop ((Scheme.ΓSpecIso (.of k)).inv x)),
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
        (letI := A.isClosedImmersion; Scheme.Modules.Hom.app A.i.conormalObjIsoPullbackKer.hom ⊤ (w₁ k))))))) →
    ∀ [Algebra k Γ(A.P, ⊤)] (_ : ∀ x, algebraMap k Γ(A.P, ⊤) x = s.appTop ((Scheme.ΓSpecIso (.of k)).inv x)),
     let I := RingHom.ker A.i.appTop.hom
     let J := RingHom.ker (jZ ≫ A.i).appTop.hom
     ∀ (e : Γ(A.P, ⊤) ⧸ J ≃+* Γ(z.base, ⊤)) (_ : ∀ x, e (Ideal.Quotient.mk J x) = (jZ ≫ A.i).appTop x)
       (u : Fin n ⊕ Fin l → C₀.carrier.val.obj (op z))
       (_ : ∀ i, (stackFiniteLocallyFree_biprod_fst Q U).val.app (op z) (u (.inl i)) = b₁ i ∧
         (stackFiniteLocallyFree_biprod_snd Q U).val.app (op z) (u (.inl i)) = 0)
       (_ : ∀ i, (stackFiniteLocallyFree_biprod_fst Q U).val.app (op z) (u (.inr i)) = 0 ∧
         (stackFiniteLocallyFree_biprod_snd Q U).val.app (op z) (u (.inr i)) = c₀ i)
       (τ : StackInGroupoids.Hom (schemeStack (Spec (.of (MvPolynomial (Fin n ⊕ Fin l)
          (Γ(A.P, ⊤) ⧸ J))))) L.total)
       (aτ : (map L.proj).obj (schemePointObject τ) ⟶ z)
       (_ : aτ.base = Spec.map (CommRingCat.ofHom MvPolynomial.C) ≫
        (Spec.map (CommRingCat.ofHom e.symm.toRingHom) ≫ z.base.isoSpec.inv))
       (_ : ∀ {x : W.X.toSchPseudofunctor.CoGrothendieck} [IsAffine x.base]
        (γ : x ⟶ (map L.proj).obj (schemePointObject τ)),
        C₀.carrier.val.map γ.op (L.universal.1 (op (schemePointObject τ))) =
          -(∑ i, γ.base.appTop ((Scheme.ΓSpecIso _).inv (MvPolynomial.X i)) •
            (show C₀.carrier.val.obj (op x) from C₀.carrier.val.map (γ ≫ aτ).op (u i)))),
        coneSpecialization_overlapData (k := k) hM.1 hW.1 hB.1 E.presentation Pres E.morphism w.left hE.M₁ hE.dualIso₁ N ν L A I J α β τ := by
  intro Q U Pres C₀ ν d L A au ap s z aZf jZ aZ hbase hc htZ' sm n l α β b₀ b₁ c₀ v v₂ θ C w₁ ev ev₂ hν hb₁ hθ overlap
    alg halg I₀ J₀ e₁ he₁ basis hl₁ hr₁ τ kτ hkτ evτ
  refine (coneSpecialization_overlapData_iff (k := k) hM.1 hW.1 hB.1 E.presentation Pres E.morphism
    w.left hE.M₁ hE.dualIso₁ N ν L A I₀ J₀ α β τ).mpr ?_
  refine (overlap halg).elim fun y zz => zz.elim fun M₀ zz => zz.elim fun ω zz =>
    zz.elim fun v₀ zz => zz.elim fun ub zz => zz.elim fun hub zz => zz.elim fun hpair zz =>
    zz.elim fun hv zz => zz.elim fun hω hrep => ?_
  refine ⟨z,aZf,aZ,hc,htZ',?_⟩
  refine ⟨sm,e₁,v,v₂,y,M₀,ω,v₀,b₀,b₁,c₀,basis,ub,θ,kτ,?_⟩
  refine ⟨au,rfl,?_,?_,?_⟩
  · rw [hbase]
  · rw [hbase]; exact he₁
  refine ⟨ev,ev₂,hν,hb₁,hl₁,hr₁,?_⟩
  refine ⟨hub,hpair,hθ,hv,hω,?_⟩
  exact ⟨hkτ,evτ,hrep⟩
end HodgeAtoms
