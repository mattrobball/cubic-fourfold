module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.overlap_data.api
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.framed_overlap
import StacksFrontier.AlgebraicGeometry.Spaces.Thickenings.ChartNerveClosed
import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.common_pairing
import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.pulled_linear_values
import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.outer_span
import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.outer_sections
import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.outer_jet
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.cotangent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.closed_end
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_gamma.two_term_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.modulePullback_preserves_finiteLocallyFree
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop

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
open scoped Classical AlgebraicGeometry
open CategoryTheory.Bicategory
open scoped Bicategory
set_option backward.isDefEq.respectTransparency false in
seal Sheaf.modulePullback inducedEtaleRingedToposMorphism in
/-- The two representatives on the outer centre give a corrected first-order
comparison and a transition frame with the prescribed evaluations. -/
theorem coneSpecialization_outerComparison {k : Type} [Field k] {X F S : StackInGroupoids.{0}}
    {p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor} (hX : IsDeligneMumford X)
    (hS : IsAlgebraicStack S) (A : RelativeDmCotangentPresentation p)
    {K : DerivedCategory Mod(X.toSchPseudofunctor)} (P : GlobalTwoTermPresentation X hX K)
    (m : K ⟶ A.cotangentObject hX hS)
    (f : StackInGroupoids.Hom F X) (B : StackFiniteLocallyFreeModule X)
    (dual : (SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj
      (stackFiniteLocallyFree_toEtale B) ≅ P.neg.dual)
    {W₁ W₂ W : RelativeConeEmbeddingChart p} [IsAffine W.P] [IsAffine W.U]
    [IsAffine W₁.P] [IsAffine W₂.P] [IsAffine W₁.U] [IsAffine W₂.U]
    (s₁ : EmbeddingChartMorphism (g := 𝟙 X.toSchPseudofunctor) (i := 𝟙 S.toSchPseudofunctor)
      (Bicategory.leftUnitor p ≪≫ (Bicategory.rightUnitor p).symm) W₁ W)
    (s₂ : EmbeddingChartMorphism (g := 𝟙 X.toSchPseudofunctor) (i := 𝟙 S.toSchPseudofunctor)
      (Bicategory.leftUnitor p ≪≫ (Bicategory.rightUnitor p).symm) W₂ W)
    [Etale s₁.h] [Etale s₂.h]
    {z z₁ z₂ : F.toSchPseudofunctor.CoGrothendieck} [IsAffine z.base] [IsAffine z₁.base] [IsAffine z₂.base]
    (a : (map f).obj z ⟶ W.point) (a₁ : (map f).obj z₁ ⟶ W₁.point) (a₂ : (map f).obj z₂ ⟶ W₂.point)
    (l₁ : z ⟶ z₁) (l₂ : z ⟶ z₂)
    (h₁ : a ≫ s₁.pointMap = (map f).map l₁ ≫ a₁) (h₂ : a ≫ s₂.pointMap = (map f).map l₂ ≫ a₂)
    {K' : Type} [Field K'] (v : F.toSchPseudofunctor.obj ⟨op (Spec (.of K'))⟩)
    (n : (⟨Spec (.of K'), v⟩ : F.toSchPseudofunctor.CoGrothendieck) ⟶ z)
    {R₁ R₂ : CommRingCat.{0}} (x₁ : Spec (.of K') ⟶ Spec R₁) (x₂ : Spec (.of K') ⟶ Spec R₂)
    [Algebra k Γ(W₁.P, ⊤)] [Algebra k Γ(W₂.P, ⊤)] [Algebra k Γ(W.P, ⊤)]
    [Algebra.Smooth k Γ(W₂.P, ⊤)] (g : Γ(W₂.P, ⊤) →ₐ[k] Γ(W.P, ⊤))
    (hg : g.toRingHom = s₂.r.appTop.hom) :
  let I := RingHom.ker W.i.appTop.hom
  let J := RingHom.ker (a.base ≫ W.i).appTop.hom
  let y := (Scheme.ΓSpecIso (.of K')).hom.hom.comp (n.base ≫ a.base ≫ W.i).appTop.hom
  let o : F.toSchPseudofunctor.CoGrothendieck := ⟨Spec (.of K'), v⟩
  let Q := stackFiniteLocallyFree_pullback f B
  let U := RingHom.ker W₂.i.appTop.hom
  let V := RingHom.ker (a₂.base ≫ W₂.i).appTop.hom
  let good := fun (W : RelativeConeEmbeddingChart p) [Algebra k Γ(W.P, ⊤)]
      (z : F.toSchPseudofunctor.CoGrothendieck) (a : (map f).obj z ⟶ W.point) {n : ℕ}
      (b : Fin n → Q.carrier.val.obj (op z)) (α : Fin n → Γ(W.P, ⊤)) =>
    letI := W.isClosedImmersion
    let Z := (normalSheafChartEtaleObject W).object
    ∃ (a₁ : Fin n → Γ(W.i.ker.sheaf, ⊤))
      (y : Fin n → P.neg.val.obj (op Z))
      (M : W.U.Modules)
      (ω : KaehlerDifferential k Γ(W.P, ⊤) →ₛₗ[W.i.appTop.hom] Γ(M, ⊤))
      (v : Γ(M, ⊤) ≃+ P.zero.val.obj (op Z))
      (b₀ : Module.Basis (Fin n) Γ(W.U, ⊤) (B.carrier.val.obj (op W.point)))
      (ub : Fin n → ModuleCat.sectionsSubmodule (etaleSectionsFunctor B.carrier Z)),
      (∀ i, W.i.ker.sheafι.app ⊤ (a₁ i) = α i) ∧
      (∀ i, (eqToHom (stackFiniteLocallyFree_pullback_carrier_val f B)).app (op z) (b i) =
        B.carrier.val.map a.op (b₀ i)) ∧
      (∀ i, (ub i).1 (Functor.elementsMk Z.V.obj (op W.U) (𝟙 W.U)) = b₀ i) ∧
      (∀ i h, evaluateSheafDualSection (structureSheafCommRing X.toSchPseudofunctor) P.neg Z
        (y h) (dual.hom.val.app (op Z) (stackFiniteLocallyFree_toEtaleSection B (op Z) (ub i))) =
          if i = h then 1 else 0) ∧
      (∀ (r : Γ(W.U, ⊤)) x, v (r • x) =
        chartRingSection X Z ((representedGlobalSectionsEvaluation W.U).symm r) • v x) ∧
      (∀ i, v (ω (KaehlerDifferential.D k Γ(W.P, ⊤) (α i))) =
        P.differential.val.app (op Z) (y i)) ∧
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
  ∀ {n₁ n₂ : ℕ} (α₁ : Fin n₁ → Γ(W₁.P, ⊤)) (α₂ : Fin n₂ → Γ(W₂.P, ⊤))
    (r₁ : Fin n₁ → R₁) (r₂ : Fin n₂ → R₂)
    (b₁ : Fin n₁ → Q.carrier.val.obj (op z₁)) (b₂ : Fin n₂ → Q.carrier.val.obj (op z₂)),
    good W₁ z₁ a₁ b₁ α₁ → good W₂ z₂ a₂ b₂ α₂ →
    (∑ i, x₁.appTop ((Scheme.ΓSpecIso _).inv (r₁ i)) •
      (show Q.carrier.val.obj (op o) from Q.carrier.val.map (n ≫ l₁).op (b₁ i))) =
    (∑ i, x₂.appTop ((Scheme.ΓSpecIso _).inv (r₂ i)) •
      (show Q.carrier.val.obj (op o) from Q.carrier.val.map (n ≫ l₂).op (b₂ i))) →
    ∀ (le : I ≤ J), U ≤ V → I = Ideal.span (Set.range fun i => s₁.r.appTop (α₁ i)) →
    U = Ideal.span (Set.range α₂) →
    V.map ((Ideal.Quotient.mk I).comp g.toRingHom) = J.map (Ideal.Quotient.mk I) →
    ∃ u : Γ(W₂.P, ⊤) →ₐ[k] Γ(W.P, ⊤) ⧸ I ^ 2,
      (∀ x, Ideal.Quotient.factor (Ideal.pow_le_self (I := I) (by decide : 2 ≠ 0)) (u x) =
        Ideal.Quotient.mk I (g x)) ∧
      U.map u.toRingHom = I.map (Ideal.Quotient.mk (I ^ 2)) ∧
      V.map u.toRingHom = J.map (Ideal.Quotient.mk (I ^ 2)) ∧
    ∃ (D : Type 1) (_ : AddCommGroup D) (_ : Module Γ(W.P, ⊤) D)
      (l : D →ₛₗ[Ideal.Quotient.mk (J * I)] (Γ(W.P, ⊤) ⧸ (J * I))) (w : D →ₛₗ[y] K')
      (e₁ : Fin n₁ → D) (e₂ : Fin n₂ → D),
      Submodule.span Γ(W.P, ⊤) (Set.range e₁) = ⊤ ∧
      (∀ i, l (e₁ i) = Ideal.Quotient.mk _ (s₁.r.appTop (α₁ i))) ∧
      (∀ i, w (e₁ i) = (Spec.preimage x₁).hom (r₁ i)) ∧
      (∀ i, l (e₂ i) = Ideal.Quotient.factor (show I ^ 2 ≤ J * I by rw [pow_two]; exact Ideal.mul_mono le le_rfl) (u (α₂ i))) ∧
      (∀ i, w (e₂ i) = (Spec.preimage x₂).hom (r₂ i)) := by
  intro I J y o Q U V good n₁ n₂ α₁ α₂ r₁ r₂ b₁ b₂ good₁ good₂ sum le uv gen gen₂ hv
  let _ := W.isClosedImmersion
  let _ := W₁.isClosedImmersion
  let _ := W₂.isClosedImmersion
  obtain ⟨w₁, y₁, M₁, ω₁, v₁, b₀₁, ub₁, hw₁, hb₁, hub₁, pair₁, hv₁, hω₁, rep₁⟩ := good₁
  obtain ⟨w₂, y₂, M₂, ω₂, v₂, b₀₂, ub₂, hw₂, hb₂, hub₂, pair₂, hv₂, hω₂, rep₂⟩ := good₂
  let j := 𝟙 X.toSchPseudofunctor
  let R := structureSheafCommRing X.toSchPseudofunctor
  let H := inducedEtaleRingedToposMorphism j hX hX
  let F₀ := Sheaf.modulePullback R R H
  let Y := F₀.obj P.neg
  let d := F₀.map P.differential
  let Z := (normalSheafChartEtaleObject W).object
  let hU := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj W.U)
  let RU := structureSheafCommRing (schemeStack W.U).toSchPseudofunctor
  let η := inducedEtaleRingedToposMorphism W.toSource hX hU
  let pull := Sheaf.modulePullback R RU η
  let _ : pull.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R RU η).choose
  let chart := ((schemeEtaleComparisonFunctor W.U).obj (Scheme.Etale.mk (𝟙 W.U))).object
  let T := (zariskiRestrictionSiteFunctor (schemeStack W.U).toSchPseudofunctor W.U chart.v chart.isEtale).obj ⊤
  let ρ : (Γ(W.P, ⊤) ⧸ I) ≃+* Γ(W.U, ⊤) :=
    RingHom.quotientKerEquivOfSurjective
      (AlgebraicGeometry.IsClosedImmersion.isAffine_surjective_of_isAffine W.i).2
  let τ : Γ(W.U, ⊤) →+* (ringCatSheaf RU).obj.obj (op T) :=
    ((toSheafify (etaleTopology (schemeStack W.U).toSchPseudofunctor)
      (structurePresheaf (schemeStack W.U).toSchPseudofunctor)).app (op T)).hom.comp
        ((representedGlobalSectionsEvaluation (⊤ : W.U.Opens).toScheme).symm.toRingHom.comp
          (⊤ : W.U.Opens).ι.appTop.hom)
  let G : Mod((schemeStack W.U).toSchPseudofunctor) ⥤ ModuleCat.{1} (Γ(W.P, ⊤) ⧸ I) :=
    SheafOfModules.evaluation _ (op T) ⋙ ModuleCat.restrictScalars (τ.comp ρ.toRingHom)
  let M := comparisonIdeal W.i
  obtain ⟨C⟩ := nonempty_relativeDmCotangentPresentation
    (⟨schemeStack W.U, schemeStackMap W.i⟩ : StackOver W.P) hU
  obtain ⟨model, _, closed, _, hc⟩ :=
    exists_chartConormalEnd_of_isClosedImmersion W.i C M (Iso.refl _)
  obtain ⟨e, he⟩ := coneSpecialization_outerSections W.i M model
  obtain ⟨l, hl⟩ := coneSpecialization_commonPairing hX P B dual W
  let D := G.obj (pull.obj Y)
  let : Module Γ(W.U, ⊤) D := Module.compHom ((pull.obj Y).val.obj (op T)) τ
  have hy : I ≤ RingHom.ker y := by
    intro x hx
    change W.i.appTop x = 0 at hx
    rw [RingHom.mem_ker]
    simp [y, hx]
  have lift {W₀ : RelativeConeEmbeddingChart p} [IsAffine W₀.P] (sq : EmbeddingChartMorphism (g := j)
      (i := 𝟙 S.toSchPseudofunctor) (Bicategory.leftUnitor p ≪≫ (Bicategory.rightUnitor p).symm) W₀ W)
      (x : Γ(W₀.i.ker.sheaf, ⊤)) :
      ∃ d : Γ(W.i.ker.sheaf, ⊤), (W.i.ker.sheafι.val.app (op ⊤)).hom d =
        sq.r.appTop.hom ((W₀.i.ker.sheafι.val.app (op ⊤)).hom x) := by
    let t : Γ(W₀.P, ⊤) := W₀.i.ker.sheafι.app ⊤ x
    have ht : W₀.i.appTop t = 0 := by
      change t ∈ RingHom.ker W₀.i.appTop.hom
      rw [W₀.i.ker_appTop_eq_ideal_ker]
      exact (W₀.i.ker.sections_eq_ideal ⟨⊤, isAffineOpen_top _⟩).le (W₀.i.ker.sheafι_app_mem ⊤ x)
    have hm : sq.r.appTop t ∈ W.i.ker.sections ⊤ := by
      rw [W.i.ker.sections_eq_ideal ⟨⊤, isAffineOpen_top _⟩, ← W.i.ker_appTop_eq_ideal_ker]
      change W.i.appTop (sq.r.appTop t) = 0
      have h := congrArg (fun f => f.appTop t) sq.comm
      simpa [ht] using h
    exact ⟨W.i.ker.sectionMk _ hm, W.i.ker.sheafι_app_sectionMk _ hm⟩
  let : Module Γ(W.point.base, ⊤) D := Module.compHom ((pull.obj Y).val.obj (op T)) τ
  have ax' : IsAffine W.point.base := inferInstanceAs (IsAffine W.U)
  have ax₁ : IsAffine W₁.point.base := inferInstanceAs (IsAffine W₁.U)
  have ax₂ : IsAffine W₂.point.base := inferInstanceAs (IsAffine W₂.U)
  have cancel (x : Γ(((Scheme.Modules.pullback W.i).obj W.i.ker.sheaf), ⊤)) :
      Scheme.Modules.Hom.app W.i.conormalObjIsoPullbackKer.hom ⊤
        (Scheme.Modules.Hom.app W.i.conormalObjIsoPullbackKer.inv ⊤ x) = x := by
    change Scheme.Modules.Hom.app (W.i.conormalObjIsoPullbackKer.inv ≫
      W.i.conormalObjIsoPullbackKer.hom) ⊤ x = x
    rw [W.i.conormalObjIsoPullbackKer.inv_hom_id]
    rfl
  choose a'₁ ha'₁ using fun k => lift s₁ (w₁ k)
  obtain ⟨q₁, pt₁, hq₁, hp₁, eq₁⟩ := coneSpecialization_liftRepresentative
    hX hX hS hS A A P m s₁ w₁ a'₁ ha'₁ y₁ rep₁ M model C closed hc
  let Z₁ := (normalSheafChartEtaleObject W₁).object
  let u₁ : (sectionPairPresheaf j Z₁ hX hX).obj (op Z) :=
    ⟨AlgSpace.ofScheme.map s₁.h, Bicategory.whiskerRightIso (B := SchPseudofunctor.{0})
      (eqToIso (schemeStackMap_def s₁.h).symm) W₁.toSource ≪≫ s₁.c₁.symm⟩
  let t₁ : Fin n₁ → D := fun i => etaleSectionPullbackPub W.toSource hX hU Y Z T pt₁
    (etaleSectionPullbackPub j hX hX P.neg Z₁ Z u₁ (y₁ i))
  have pl₁ : ∀ i h, l (t₁ i) (B.carrier.val.map s₁.pointMap.op (b₀₁ h)) =
      if i = h then 1 else 0 := hl W₁ s₁ b₀₁ ub₁ y₁ hub₁ pair₁ pt₁ hp₁
  have span₁ : Submodule.span (Γ(W.P, ⊤) ⧸ I) (Set.range t₁) = ⊤ :=
    coneSpecialization_outerSpan B (z := W.point) s₁.pointMap b₀₁ ρ (D := D) (fun _ _ => rfl) l t₁ pl₁
  have val₁ (i) : I.cotangentToQuotientSquare (e (G.map q₁ (t₁ i))) =
      Ideal.Quotient.mk (I ^ 2) (s₁.r.appTop (α₁ i)) := by
    change I.cotangentToQuotientSquare (e (q₁.val.app (op T) (t₁ i))) = _
    unfold t₁
    rw [eq₁]
    have h := he (a'₁ i)
    rw [← hw₁ i]
    refine Eq.trans ?_ (h.trans (congrArg (Ideal.Quotient.mk (I ^ 2)) (ha'₁ i)))
    rw [cancel]
  choose a'₂ ha'₂ using fun k => lift s₂ (w₂ k)
  obtain ⟨q₂, pt₂, hq₂, hp₂, eq₂⟩ := coneSpecialization_liftRepresentative
    hX hX hS hS A A P m s₂ w₂ a'₂ ha'₂ y₂ rep₂ M model C closed hc
  let Z₂ := (normalSheafChartEtaleObject W₂).object
  let u₂ : (sectionPairPresheaf j Z₂ hX hX).obj (op Z) :=
    ⟨AlgSpace.ofScheme.map s₂.h, Bicategory.whiskerRightIso (B := SchPseudofunctor.{0})
      (eqToIso (schemeStackMap_def s₂.h).symm) W₂.toSource ≪≫ s₂.c₁.symm⟩
  let t₂ : Fin n₂ → D := fun i => etaleSectionPullbackPub W.toSource hX hU Y Z T pt₂
    (etaleSectionPullbackPub j hX hX P.neg Z₂ Z u₂ (y₂ i))
  have pl₂ : ∀ i h, l (t₂ i) (B.carrier.val.map s₂.pointMap.op (b₀₂ h)) =
      if i = h then 1 else 0 := hl W₂ s₂ b₀₂ ub₂ y₂ hub₂ pair₂ pt₂ hp₂
  have span₂ : Submodule.span (Γ(W.P, ⊤) ⧸ I) (Set.range t₂) = ⊤ :=
    coneSpecialization_outerSpan B (z := W.point) s₂.pointMap b₀₂ ρ (D := D) (fun _ _ => rfl) l t₂ pl₂
  have val₂ (i) : I.cotangentToQuotientSquare (e (G.map q₂ (t₂ i))) =
      Ideal.Quotient.mk (I ^ 2) (s₂.r.appTop (α₂ i)) := by
    change I.cotangentToQuotientSquare (e (q₂.val.app (op T) (t₂ i))) = _
    unfold t₂
    rw [eq₂]
    have h := he (a'₂ i)
    rw [← hw₂ i]
    refine Eq.trans ?_ (h.trans (congrArg (Ideal.Quotient.mk (I ^ 2)) (ha'₂ i)))
    rw [cancel]
  obtain ⟨θ, hθ⟩ := coneSpecialization_frameDifferentialPull hX hX W₂ W j s₂.h P.differential
    ((Ideal.Quotient.mk I).comp g.toRingHom) ρ.toRingHom (by
      intro x
      rw [hg]
      change W.i.appTop (s₂.r.appTop x) = _
      simpa using congrArg (fun f => f.appTop x) s₂.comm) α₂ M₂ ω₂ u₂ rfl pt₂ (by
        obtain ⟨b, rfl, h, _⟩ := hp₂
        exact h) v₂ hv₂ y₂ hω₂
  obtain ⟨bs, _⟩ := stackFiniteLocallyFree_affineBasis B (w := W.point) s₁.pointMap b₀₁
  let el : D →ₛₗ[ρ.toRingHom] Module.Dual Γ(W.U, ⊤) (B.carrier.val.obj (op W.point)) :=
    { toFun := l
      map_add' := map_add l
      map_smul' := fun a x => l.map_smul (ρ a) x }
  obtain ⟨w, hw⟩ := coneSpecialization_pulledLinearValues f B v n a bs ρ.toRingHom
    (Ideal.Quotient.lift I y hy) (by
      intro x
      obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective x
      change (Scheme.ΓSpecIso (.of K')).hom ((n.base ≫ a.base).appTop (W.i.appTop t)) = y t
      simp [y]) el
      (∑ i, x₁.appTop ((Scheme.ΓSpecIso _).inv (r₁ i)) •
        (show Q.carrier.val.obj (op o) from Q.carrier.val.map (n ≫ l₁).op (b₁ i)))
  have hi : IsIso ((Sheaf.ringedToposPullbackCochainComparison R RU η).app
      (double d Stacks.ComplexShape.upIntRelNegOneZero)) :=
    isIso_pullbackCochainComparison_twoTerm_of_finiteLocallyFree η (-1) (Arrow.mk d)
      (modulePullback_preserves_isFiniteLocallyFree H P.neg_locallyFree)
      (modulePullback_preserves_isFiniteLocallyFree H P.zero_locallyFree)
  refine coneSpecialization_outerJet I J le U V uv _ α₂ gen gen₂ g hv pull
    (dmStackDerivedPullback W.toSource hX hU) (Sheaf.ringedToposPullbackCochainComparison R RU η)
    d hq₁ G e t₂ θ hθ t₁ span₁ span₂ val₁ q₂ hq₂ (fun i => ?_) y hy w _ _ ?_ ?_
  · exact (val₂ i).trans (congrArg (Ideal.Quotient.mk (I ^ 2)) (DFunLike.congr_fun hg (α₂ i)).symm)
  · exact fun i => hw s₁.pointMap l₁ a₁ h₁ b₀₁ b₁ hb₁ x₁ r₁ rfl i (t₁ i) (fun j =>
      (pl₁ i j).trans (by by_cases h : i = j <;> simp only [h, ↓reduceIte]))
  · exact fun i => hw s₂.pointMap l₂ a₂ h₂ b₀₂ b₂ hb₂ x₂ r₂ sum i (t₂ i) (fun j =>
      (pl₂ i j).trans (by by_cases h : i = j <;> simp only [h, ↓reduceIte]))

end HodgeAtoms.Stack
