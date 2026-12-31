module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.coherent_dolbeault_comparison.scheme_lft_of_over_complex
public import Oka.Analytification.Scheme
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.gaga_global_sections.closed_subscheme_analytification.child2
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.gaga_global_sections.complex_point_evaluation_hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.holomorphic_form_algebraic.smooth_analytification_modules_on_complex_points
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.AffineScheme
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Open
import Other.AlgebraicGeometry.ComplexPoint.ClosedImmersion
import Oka.Analytification.GAGA.ClosedImmersion
import Oka.Analytification.GAGA.ClosedImmersionIdeal
import Oka.Analytification.GAGA.SheafAnalytification
import Oka.Analytification.Presentation
import Oka.Analytification.SchemeAffine
import Hironaka.AnalyticSpace.Quotient
import Hironaka.AnalyticSpace.QuotientMap
import Hironaka.AnalyticSpace.QuotientBot
import Hironaka.AnalyticSpace.ClosedSubspace
import Hironaka.AnalyticSpace.Glue.OverFamily
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.gaga_global_sections.closed_subscheme_quotient_descent.lrs_morphism
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.Topology.Algebra.MvPolynomial
import HodgeAtoms.Nodes.«def».holomorphic_structure_sheaf_hironaka_iso.api

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- The analytification of affine space `Spec A` for a finite type complex algebra `A` is
homeomorphic to its complex points, over the scheme. -/
private theorem bridgeAffineAnalytificationHomeomorph (A : Type) [CommRing A] [Algebra ℂ A]
    [Algebra.FiniteType ℂ A] :
    ∃ e : (ComplexAnalytic.analytification.obj
        (schemeLFTOfOverComplex
          (Over.mk (ComplexPoint.affineSpecStructureMap A))
          (by
            have hfin : (algebraMap ℂ A).FiniteType :=
              RingHom.finiteType_algebraMap.mpr inferInstance
            exact (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).2 hfin))).toLocallyRingedSpace.toTopCat ≃ₜ
        ComplexPoint (Over.mk (ComplexPoint.affineSpecStructureMap A)),
      ∀ y, (ComplexAnalytic.analytificationπLRS _).base y = (e y).underlying := by
  classical
  obtain ⟨P, ⟨eA⟩⟩ := ComplexAnalytic.exists_presentation A
  let TA := schemeLFTOfOverComplex (Over.mk (ComplexPoint.affineSpecStructureMap A))
    ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).2
      (RingHom.finiteType_algebraMap.mpr inferInstance))
  let Tsp := ComplexAnalytic.SchemeLFTℂ.specPresentation P.g
  have eTA : TA.obj.hom = ComplexPoint.affineSpecStructureMap A ≫
      Spec.map (CommRingCat.ofHom (ULift.ringEquiv : ULift.{0} ℂ ≃+* ℂ).toRingHom) := rfl
  have eTsp : Tsp.obj.hom = Spec.map (CommRingCat.ofHom
      (ComplexAnalytic.uliftAlgMap (ComplexAnalytic.presentedAlgebraMap P.g))) := rfl
  have hw1 : Spec.map (CommRingCat.ofHom eA.symm.toRingHom) ≫ TA.obj.hom = Tsp.obj.hom := by
    rw [eTA, eTsp]
    simp only [← Spec.map_comp]
    congr 1
    ext ⟨c⟩
    show eA.symm (algebraMap ℂ A ((ULift.ringEquiv : ULift.{0} ℂ ≃+* ℂ) ⟨c⟩)) =
      Ideal.Quotient.mk _ (MvPolynomial.C ((ULift.ringEquiv : ULift.{0} ℂ ≃+* ℂ) ⟨c⟩))
    simp only [AlgEquiv.commutes] <;> rfl
  have hw2 : Spec.map (CommRingCat.ofHom eA.toRingHom) ≫ Tsp.obj.hom = TA.obj.hom := by
    rw [eTA, eTsp]
    simp only [← Spec.map_comp]
    congr 1
    ext ⟨c⟩
    show eA (Ideal.Quotient.mk _ (MvPolynomial.C ((ULift.ringEquiv : ULift.{0} ℂ ≃+* ℂ) ⟨c⟩))) =
      algebraMap ℂ A ((ULift.ringEquiv : ULift.{0} ℂ ≃+* ℂ) ⟨c⟩)
    exact AlgEquiv.commutes eA _
  let θ : Tsp ≅ TA :=
    { hom := ObjectProperty.homMk (Over.homMk (Spec.map (CommRingCat.ofHom eA.symm.toRingHom)) hw1)
      inv := ObjectProperty.homMk (Over.homMk (Spec.map (CommRingCat.ofHom eA.toRingHom)) hw2)
      hom_inv_id := by
        ext1
        apply Over.OverMorphism.ext
        show Spec.map (CommRingCat.ofHom eA.symm.toRingHom) ≫
            Spec.map (CommRingCat.ofHom eA.toRingHom) = 𝟙 _
        have hid : eA.symm.toRingHom.comp eA.toRingHom = RingHom.id P.alg := by
          ext x <;> simp
        rw [← Spec.map_id, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hid]
        simp
      inv_hom_id := by
        ext1
        apply Over.OverMorphism.ext
        show Spec.map (CommRingCat.ofHom eA.toRingHom) ≫
            Spec.map (CommRingCat.ofHom eA.symm.toRingHom) = 𝟙 _
        have hid : eA.toRingHom.comp eA.symm.toRingHom = RingHom.id A := by
          ext x <;> simp
        rw [← Spec.map_id, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hid]
        simp }
  have eval_eq_ofAlgHom : ∀ (ψ : P.alg →ₐ[ℂ] ℂ) (p : MvPolynomial (ULift (Fin P.n)) ℂ),
      MvPolynomial.eval (fun i => ψ (Ideal.Quotient.mk _ (MvPolynomial.X i))) p =
        ψ (Ideal.Quotient.mk _ p) := by
    intro ψ p
    have h : (MvPolynomial.eval (fun i => ψ (Ideal.Quotient.mk _ (MvPolynomial.X i)))) =
        ψ.toRingHom.comp (Ideal.Quotient.mk _) := by
      apply MvPolynomial.ringHom_ext
      · intro c
        rw [MvPolynomial.eval_C]
        exact (AlgHom.commutes ψ c).symm
      · intro i
        simp only [MvPolynomial.eval_X, RingHom.comp_apply]
        rfl
    exact DFunLike.congr_fun h p
  have hcomm : ∀ (y : ComplexAnalytic.AnalyticSpace.analytification P.g) (c : ℂ),
      ComplexAnalytic.quotientEval P.g y (algebraMap ℂ P.alg c) = c := by
    intro y c
    show ComplexAnalytic.quotientEval P.g y (Ideal.Quotient.mk _ (MvPolynomial.C c)) = c
    rw [ComplexAnalytic.quotientEval_mk]
    exact MvPolynomial.eval_C c
  let η : ComplexAnalytic.AnalyticSpace.analytification P.g ≃ (P.alg →ₐ[ℂ] ℂ) :=
    { toFun := fun y => { ComplexAnalytic.quotientEval P.g y with commutes' := hcomm y }
      invFun := fun ψ => ⟨⟨fun i => ψ (Ideal.Quotient.mk _ (MvPolynomial.X i)), trivial⟩, by
        refine (ComplexAnalytic.mem_zeroLocus_polySection_iff P.g
          (⟨fun i => ψ (Ideal.Quotient.mk _ (MvPolynomial.X i)), trivial⟩ :
            ComplexAnalytic.complexAffineSpaceTop P.n)).2 fun j => ?_
        rw [eval_eq_ofAlgHom]
        have hj : Ideal.Quotient.mk (ComplexAnalytic.presentationIdeal P.g) (P.g j) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨j, rfl⟩)
        rw [hj, map_zero]⟩
      left_inv := fun y => by
        apply Subtype.ext
        apply Subtype.ext
        funext i
        show ComplexAnalytic.quotientEval P.g y (Ideal.Quotient.mk _ (MvPolynomial.X i)) =
          y.1.1 i
        rw [ComplexAnalytic.quotientEval_mk]
        exact MvPolynomial.eval_X i
      right_inv := fun ψ => by
        ext q
        obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
        show ComplexAnalytic.quotientEval P.g _ (Ideal.Quotient.mk _ p) = ψ (Ideal.Quotient.mk _ p)
        exact eval_eq_ofAlgHom ψ p }
  let eP : ComplexAnalytic.AnalyticSpace.analytification P.g ≃ₜ (P.alg →ₐ[ℂ] ℂ) :=
    { η with
      continuous_toFun := by
        rw [continuous_induced_rng]
        apply continuous_pi
        intro q
        obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
        show Continuous fun y : ComplexAnalytic.AnalyticSpace.analytification P.g =>
          MvPolynomial.eval (y.1.1 : ULift (Fin P.n) → ℂ) p
        exact (MvPolynomial.continuous_eval p).comp
          (continuous_subtype_val.comp continuous_subtype_val :
            Continuous fun y : ComplexAnalytic.AnalyticSpace.analytification P.g =>
              (y.1.1 : ULift (Fin P.n) → ℂ))
      continuous_invFun := by
        refine Continuous.subtype_mk ?_ _
        refine Continuous.subtype_mk ?_ _
        apply continuous_pi
        intro i
        exact ComplexPoint.continuous_affineAlgebraHom_apply _ _ }
  let eAlg : (P.alg →ₐ[ℂ] ℂ) ≃ₜ (A →ₐ[ℂ] ℂ) :=
    { toFun := fun φ => φ.comp eA.symm.toAlgHom
      invFun := fun ψ => ψ.comp eA.toAlgHom
      left_inv := fun φ => by ext x; simp
      right_inv := fun ψ => by ext x; simp
      continuous_toFun := by
        rw [continuous_induced_rng]
        apply continuous_pi
        intro a
        exact ComplexPoint.continuous_affineAlgebraHom_apply _ _
      continuous_invFun := by
        rw [continuous_induced_rng]
        apply continuous_pi
        intro a
        exact ComplexPoint.continuous_affineAlgebraHom_apply _ _ }
  let eTA := Homeomorph.trans
    (Homeomorph.trans
      (TopCat.homeoOfIso (LocallyRingedSpace.forgetToTop.mapIso
        (ComplexAnalytic.AnalyticSpace.forgetToLocallyRingedSpace.mapIso
          (ComplexAnalytic.analytification.mapIso θ).symm)))
      (TopCat.homeoOfIso (LocallyRingedSpace.forgetToTop.mapIso
        (ComplexAnalytic.AnalyticSpace.forgetToLocallyRingedSpace.mapIso
          (ComplexAnalytic.analytificationSpecIso P.g)))))
    eP
  refine ⟨(eTA.trans eAlg).trans (ComplexPoint.affineSpecHomeomorph A).symm, ?_⟩
  intro y
  set yspec := (ComplexAnalytic.analytification.map θ.inv).toLRSHom.base y with hyspec
  set z := (ComplexAnalytic.analytificationSpecIso P.g).hom.toLRSHom.base yspec with hzdef
  set φy : A →ₐ[ℂ] ℂ := (η z).comp eA.symm.toAlgHom with hφdef
  have hund : ((((eTA.trans eAlg).trans (ComplexPoint.affineSpecHomeomorph A).symm) y).underlying).asIdeal =
      RingHom.ker φy.toRingHom := by
    have h1 : (((eTA.trans eAlg).trans (ComplexPoint.affineSpecHomeomorph A).symm) y).underlying =
        (Spec.map (CommRingCat.ofHom φy.toRingHom)).base (IsLocalRing.closedPoint ℂ) := by
      have hleft : (((eTA.trans eAlg).trans (ComplexPoint.affineSpecHomeomorph A).symm) y).left =
          Spec.map (CommRingCat.ofHom φy.toRingHom) := by
        show ((ComplexPoint.affineSpecEquiv A).symm φy).left =
          Spec.map (CommRingCat.ofHom φy.toRingHom)
        simp [ComplexPoint.affineSpecEquiv]
      simp only [AlgebraicGeometry.Point.underlying, AlgebraicGeometry.Point.stalkData,
        AlgebraicGeometry.SpecToEquivOfLocalRing, hleft]
      rfl
    rw [h1]
    have hcp : (IsLocalRing.closedPoint ℂ).asIdeal = ⊥ :=
      IsLocalRing.maximalIdeal_eq_bot
    show Ideal.comap φy.toRingHom (IsLocalRing.closedPoint ℂ).asIdeal =
      RingHom.ker φy.toRingHom
    rw [hcp]
    rfl
  have hπideal : ((ComplexAnalytic.analytificationπLRS TA).base y).asIdeal =
      RingHom.ker φy.toRingHom := by
    have hnat := congrFun (congrArg (fun f =>
      f.base) (ComplexAnalytic.analytificationπLRS_naturality θ.inv)) y
    have hpt : (ComplexAnalytic.analytificationπLRS Tsp).base yspec =
        (Spec.map (CommRingCat.ofHom eA.toRingHom)).base
          ((ComplexAnalytic.analytificationπLRS TA).base y) := hnat
    have hspec : (ComplexAnalytic.analytificationπLRS Tsp).base yspec =
        (ComplexAnalytic.analytificationToSpec P.g).base z := by
      have h := congrArg (fun f => f.left.base yspec)
        (ComplexAnalytic.analytificationSpecIso_hom_comp P.g)
      exact h.symm
    have hker : Ideal.comap eA.toRingHom
        ((ComplexAnalytic.analytificationπLRS TA).base y).asIdeal =
        RingHom.ker (ComplexAnalytic.quotientEval P.g z) := by
      have h2 : ((ComplexAnalytic.analytificationπLRS Tsp).base yspec).asIdeal =
          RingHom.ker (ComplexAnalytic.quotientEval P.g z) := by
        rw [hspec, ComplexAnalytic.analytificationToSpec_base_asIdeal]
      rw [hpt] at h2
      exact h2
    have hφker : RingHom.ker φy.toRingHom =
        Ideal.comap eA.symm.toRingHom (RingHom.ker (ComplexAnalytic.quotientEval P.g z)) := by
      ext x
      simp only [RingHom.mem_ker, Ideal.mem_comap, hφdef, AlgHom.comp_apply]
      exact Iff.rfl
    rw [hφker, ← hker]
    ext x
    simp only [Ideal.mem_comap]
    show x ∈ _ ↔ eA (eA.symm x) ∈ _
    rw [AlgEquiv.apply_symm_apply]
  exact PrimeSpectrum.ext_iff.mpr (hπideal.trans hund.symm)

/-- The germ of the evaluated section equals the germ obtained from the stalk map of regular
evaluation. -/
private theorem bridgeEvaluationGerm (N : ℕ) :
    let Y : Over (Spec (CommRingCat.of ℂ)) :=
      Over.mk (ProjectiveSpace.toBase (Fin (N + 1)) (Spec (CommRingCat.of ℂ)))
    letI : SmoothOfRelativeDimension N Y.hom :=
      projective_space_smooth_relative_dimension N
    let a : TopCat.of (ComplexPoint Y) ⟶ Y.left.toTopCat :=
      TopCat.ofHom ⟨Point.underlying, ComplexPoint.continuous_underlying_to_zariski Y⟩
    let φ : Y.left.sheaf ⟶ (TopCat.Sheaf.pushforward CommRingCat a).obj
        (Manifold.structureSheaf ℂ (Fin N → ℂ) (ComplexPoint Y)) :=
      pointwiseEvaluationSheafMorphism Y N ≫
        (TopCat.Sheaf.pushforward CommRingCat a).map
          (holomorphicStructureSheafHironakaIso (ComplexPoint Y)).hom
    ∀ (U : Y.left.Opens) (s : Γ(Y.left, U)) (z : ComplexPoint Y) (hz : z ∈ (Opens.map a).obj U),
      (Manifold.structureSheaf ℂ (Fin N → ℂ) (ComplexPoint Y)).presheaf.germ
          ((Opens.map a).obj U) z hz (φ.hom.app (op U) s)
        = (complexPointEvaluationHom Y N).stalkMap z
            (Y.left.presheaf.germ U ((complexPointEvaluationHom Y N).base z)
              (by rw [complexPointEvaluationHom_base]; exact hz) s) := by
  intro Y a φ U s z hz
  letI : SmoothOfRelativeDimension N Y.hom := projective_space_smooth_relative_dimension N
  exact (complexPointEvaluationHom_stalkMap_germ Y N U s z hz).symm

/-- The stalk of the analytified ideal is the image of the kernel ideal stalk under regular
evaluation. -/
private theorem bridgeAnalyticStalkIdeal (N : ℕ) {X : Scheme}
    (i : X ⟶ ProjectiveSpace (Fin (N + 1)) (Spec (CommRingCat.of ℂ))) [IsClosedImmersion i]
    (hI : SheafOfModules.IsCoherent i.ker.toModules) :
    let S₀ := Spec (CommRingCat.of ℂ)
    let Y : Over S₀ := Over.mk (ProjectiveSpace.toBase (Fin (N + 1)) S₀)
    letI : SmoothOfRelativeDimension N Y.hom := by
      simpa [Y] using projective_space_smooth_relative_dimension N
    letI : SecondCountableTopology (ComplexPoint Y) :=
      ChartedSpace.secondCountable_of_sigmaCompact (Fin N → ℂ) (ComplexPoint Y)
    ∀ z : ComplexPoint Y,
      («ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.gaga_global_sections.ideal_analytification»
        N i.ker hI).stalkIdeal z =
      Ideal.map ((complexPointEvaluationHom Y N).stalkMap z).hom
        (i.toLRSHom.pushforwardStalkIdeal ((complexPointEvaluationHom Y N).base z)) := by
  intro S₀ Y
  letI : SmoothOfRelativeDimension N Y.hom := by
    simpa [Y, S₀] using projective_space_smooth_relative_dimension N
  letI : SecondCountableTopology (ComplexPoint Y) :=
    ChartedSpace.secondCountable_of_sigmaCompact (Fin N → ℂ) (ComplexPoint Y)
  intro z
  have hJan := idealAnalytification_stalkIdeal N i.ker hI z
  dsimp only at hJan
  apply le_antisymm
  · rw [hJan]
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨p, rfl⟩
    obtain ⟨⟨U, s, hs⟩, hz⟩ := p
    have hs0 : (i.app U.1).hom s = 0 := by
      have hker : s ∈ RingHom.ker (i.app U.1).hom := by
        rw [← Scheme.Hom.ker_apply i U]
        exact hs
      exact RingHom.mem_ker.mp hker
    have hgermK : Y.left.presheaf.germ U.1 ((complexPointEvaluationHom Y N).base z)
        (by rw [complexPointEvaluationHom_base]; exact hz) s ∈
        i.toLRSHom.pushforwardStalkIdeal ((complexPointEvaluationHom Y N).base z) :=
      i.toLRSHom.germ_mem_pushforwardStalkIdeal _ _ s hs0
    have hgerm := bridgeEvaluationGerm N U.1 s z hz
    dsimp only
    rw [hgerm]
    exact Ideal.mem_map_of_mem _ hgermK
  · rw [hJan]
    refine Ideal.map_le_iff_le_comap.mpr ?_
    intro σ hσ
    obtain ⟨W, hyW, s0, hs0, hσeq⟩ :=
      i.toLRSHom.exists_germ_eq_of_mem_pushforwardStalkIdeal
        ((complexPointEvaluationHom Y N).base z) σ hσ
    obtain ⟨V, hVaff, hbzV, hVW⟩ :=
      (Scheme.isBasis_affineOpens Y.left).exists_subset_of_mem_open hyW W.2
    obtain ⟨U, hUS, hUV⟩ := hVaff
    subst hUV
    set Uaff : Y.left.affineOpens := ⟨U, hUS⟩ with hUaffdef
    have hbzU : (complexPointEvaluationHom Y N).base z ∈ U := hbzV
    have hVW' : U ≤ W := hVW
    have hs0' : (i.app W).hom s0 = 0 := hs0
    have hsU : (i.app U).hom ((Y.left.presheaf.map (homOfLE hVW').op).hom s0) = 0 := by
      have hnat := ConcreteCategory.congr_hom (i.naturality (homOfLE hVW').op) s0
      simp only [CategoryTheory.ConcreteCategory.comp_apply, hs0', map_zero] at hnat
      exact hnat
    have hsUker : (Y.left.presheaf.map (homOfLE hVW').op).hom s0 ∈ i.ker.ideal Uaff := by
      rw [Scheme.Hom.ker_apply]
      exact RingHom.mem_ker.mpr hsU
    have hzU : z ∈ (Opens.map (TopCat.ofHom ⟨Point.underlying,
        ComplexPoint.continuous_underlying_to_zariski Y⟩)).obj U := by
      rw [complexPointEvaluationHom_base] at hbzU
      exact hbzU
    have hgerm := bridgeEvaluationGerm N U
      ((Y.left.presheaf.map (homOfLE hVW').op).hom s0) z hzU
    have hσgerm : Y.left.presheaf.germ U ((complexPointEvaluationHom Y N).base z) hbzV
        ((Y.left.presheaf.map (homOfLE hVW').op).hom s0) = σ := by
      rw [← hσeq]
      exact Y.left.presheaf.germ_res_apply (homOfLE hVW') _ hbzV s0
    show ((complexPointEvaluationHom Y N).stalkMap z).hom σ ∈ Ideal.span _
    rw [← hσgerm, ← hgerm]
    exact Ideal.subset_span ⟨⟨⟨Uaff, ⟨_, hsUker⟩⟩, hzU⟩, rfl⟩

/-- The analytification of complex projective space is homeomorphic to its complex points,
over the scheme. -/
private theorem bridgeProjectiveAnalytificationHomeomorph (N : ℕ) :
    ∃ e : (ComplexAnalytic.analytification.obj
        (schemeLFTOfOverComplex
          (Over.mk (ProjectiveSpace.toBase (Fin (N + 1)) (Spec (CommRingCat.of ℂ))))
          (by exact inferInstanceAs (LocallyOfFiniteType
            (ProjectiveSpace.toBase (Fin (N + 1)) (Spec (CommRingCat.of ℂ))))))).toLocallyRingedSpace.toTopCat ≃ₜ
        ComplexPoint (Over.mk (ProjectiveSpace.toBase (Fin (N + 1)) (Spec (CommRingCat.of ℂ)))),
      ∀ y, (ComplexAnalytic.analytificationπLRS _).base y = (e y).underlying := by
  classical
  set Ysch : Scheme := ProjectiveSpace (Fin (N + 1)) (Spec (CommRingCat.of ℂ)) with hYsch
  set Y : Over (Spec (CommRingCat.of ℂ)) :=
    Over.mk (ProjectiveSpace.toBase (Fin (N + 1)) (Spec (CommRingCat.of ℂ))) with hYdef
  have hYlft : LocallyOfFiniteType Y.hom := by
    show LocallyOfFiniteType (ProjectiveSpace.toBase (Fin (N + 1)) (Spec (CommRingCat.of ℂ)))
    infer_instance
  haveI : LocallyOfFiniteType Y.hom := hYlft
  let TY := schemeLFTOfOverComplex Y hYlft
  have hU : ∀ U : Ysch.affineOpens, ∃ eU :
      (ComplexAnalytic.analytification.obj (TY.restrict U.1)).toLocallyRingedSpace.toTopCat ≃ₜ
        ComplexPoint (ComplexPoint.openScheme Y U.1),
      ∀ y, (ComplexAnalytic.analytificationπLRS (TY.restrict U.1)).base y =
        (eU y).underlying := by
    intro U
    haveI : IsAffine U.1.toScheme := U.2
    haveI : Ysch.Over (Spec (CommRingCat.of ℂ)) :=
      ⟨ProjectiveSpace.toBase (Fin (N + 1)) (Spec (CommRingCat.of ℂ))⟩
    haveI : U.1.toScheme.Over (Spec (CommRingCat.of ℂ)) := ⟨U.1.ι ≫ Y.hom⟩
    letI : Algebra ℂ Γ(U.1.toScheme, ⊤) :=
      (((U.1.ι ≫ Y.hom).appTop).hom.comp (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom).toAlgebra
    haveI : Algebra.FiniteType ℂ Γ(U.1.toScheme, ⊤) := by
      have hfin : ((U.1.ι ≫ Y.hom).appTop).hom.FiniteType := by
        have h := LocallyOfFiniteType.finiteType_appLE (U.1.ι ≫ Y.hom)
          (isAffineOpen_top (Spec (CommRingCat.of ℂ))) (isAffineOpen_top U.1.toScheme)
          (by simp)
        have heq : (U.1.ι ≫ Y.hom).appLE ⊤ ⊤
            (by simp : (⊤ : U.1.toScheme.Opens) ≤ (U.1.ι ≫ Y.hom) ⁻¹ᵁ ⊤) =
            (U.1.ι ≫ Y.hom).appTop :=
          Scheme.Hom.appLE_eq_app _
        rwa [heq] at h
      have halg : algebraMap ℂ Γ(U.1.toScheme, ⊤) =
          ((U.1.ι ≫ Y.hom).appTop).hom.comp (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom := by
        ext c
        simp only [AlgebraicGeometry.algebraMap_presheafObj, Scheme.Hom.comp_appTop,
          RingHom.comp_apply, Scheme.isoSpec, Scheme.toSpecΓ]
        rfl
      refine RingHom.finiteType_algebraMap.mp ?_
      have hΓ : ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom).FiniteType :=
        RingHom.FiniteType.of_surjective _ (fun y => ⟨(Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom y,
          by simp⟩)
      rw [halg]
      exact RingHom.FiniteType.comp hfin hΓ
    let TU' := schemeLFTOfOverComplex (Over.mk (U.1.ι ≫ Y.hom)) (by
      change LocallyOfFiniteType (U.1.ι ≫ Y.hom)
      infer_instance)
    let TA := schemeLFTOfOverComplex (Over.mk (ComplexPoint.affineSpecStructureMap Γ(U.1.toScheme, ⊤)))
      ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).2
        (RingHom.finiteType_algebraMap.mpr inferInstance))
    have eTY : TY.obj.hom = Y.hom ≫
        Spec.map (CommRingCat.ofHom (ULift.ringEquiv : ULift.{0} ℂ ≃+* ℂ).toRingHom) := rfl
    have eTU : (TY.restrict U.1).obj.hom = U.1.ι ≫ TY.obj.hom := rfl
    have eTU' : TU'.obj.hom = (U.1.ι ≫ Y.hom) ≫
        Spec.map (CommRingCat.ofHom (ULift.ringEquiv : ULift.{0} ℂ ≃+* ℂ).toRingHom) := rfl
    have eTA : TA.obj.hom = ComplexPoint.affineSpecStructureMap Γ(U.1.toScheme, ⊤) ≫
        Spec.map (CommRingCat.ofHom (ULift.ringEquiv : ULift.{0} ℂ ≃+* ℂ).toRingHom) := rfl
    have w0 : (Scheme.isoSpec U.1.toScheme).inv ≫ (U.1.ι ≫ Y.hom) =
        ComplexPoint.affineSpecStructureMap Γ(U.1.toScheme, ⊤) := by
      have h := Scheme.isoSpec_inv_naturality (U.1.ι ≫ Y.hom)
      rw [← h]
      simp only [Scheme.isoSpec_Spec_inv, ← Spec.map_comp]
      congr 1
    let α : TY.restrict U.1 ≅ TU' :=
      { hom := ObjectProperty.homMk (Over.isoMk (Iso.refl _) (by
          show (U.1.ι ≫ Y.hom) ≫
              Spec.map (CommRingCat.ofHom (ULift.ringEquiv : ULift.{0} ℂ ≃+* ℂ).toRingHom) =
            U.1.ι ≫ (Y.hom ≫
              Spec.map (CommRingCat.ofHom (ULift.ringEquiv : ULift.{0} ℂ ≃+* ℂ).toRingHom))
          rw [Category.assoc])).hom
        inv := ObjectProperty.homMk (Over.isoMk (Iso.refl _) (by
          show U.1.ι ≫ (Y.hom ≫
              Spec.map (CommRingCat.ofHom (ULift.ringEquiv : ULift.{0} ℂ ≃+* ℂ).toRingHom)) =
            (U.1.ι ≫ Y.hom) ≫
              Spec.map (CommRingCat.ofHom (ULift.ringEquiv : ULift.{0} ℂ ≃+* ℂ).toRingHom)
          rw [Category.assoc])).inv
        hom_inv_id := by
          ext1
          apply Over.OverMorphism.ext
          show (Iso.refl U.1.toScheme).hom ≫ (Iso.refl U.1.toScheme).inv = 𝟙 _
          simp
        inv_hom_id := by
          ext1
          apply Over.OverMorphism.ext
          show (Iso.refl U.1.toScheme).inv ≫ (Iso.refl U.1.toScheme).hom = 𝟙 _
          simp }
    have hw0hom : (Scheme.isoSpec U.1.toScheme).hom ≫
        ComplexPoint.affineSpecStructureMap Γ(U.1.toScheme, ⊤) = U.1.ι ≫ Y.hom := by
      rw [← w0]
      simp only [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
    have hwβ : (Scheme.isoSpec U.1.toScheme).hom ≫ TA.obj.hom = TU'.obj.hom := by
      rw [eTA, eTU']
      calc (Scheme.isoSpec U.1.toScheme).hom ≫
            (ComplexPoint.affineSpecStructureMap Γ(U.1.toScheme, ⊤) ≫
              Spec.map (CommRingCat.ofHom (ULift.ringEquiv : ULift.{0} ℂ ≃+* ℂ).toRingHom))
          = ((Scheme.isoSpec U.1.toScheme).hom ≫
              ComplexPoint.affineSpecStructureMap Γ(U.1.toScheme, ⊤)) ≫
            Spec.map (CommRingCat.ofHom (ULift.ringEquiv : ULift.{0} ℂ ≃+* ℂ).toRingHom) :=
            (Category.assoc _ _ _).symm
        _ = (U.1.ι ≫ Y.hom) ≫
            Spec.map (CommRingCat.ofHom (ULift.ringEquiv : ULift.{0} ℂ ≃+* ℂ).toRingHom) :=
            congrArg (fun f => f ≫ Spec.map (CommRingCat.ofHom (ULift.ringEquiv : ULift.{0} ℂ ≃+* ℂ).toRingHom)) hw0hom
    have hwβinv : (Scheme.isoSpec U.1.toScheme).inv ≫ TU'.obj.hom = TA.obj.hom := by
      rw [eTU', eTA]
      calc (Scheme.isoSpec U.1.toScheme).inv ≫
            ((U.1.ι ≫ Y.hom) ≫
              Spec.map (CommRingCat.ofHom (ULift.ringEquiv : ULift.{0} ℂ ≃+* ℂ).toRingHom))
          = ((Scheme.isoSpec U.1.toScheme).inv ≫ (U.1.ι ≫ Y.hom)) ≫
            Spec.map (CommRingCat.ofHom (ULift.ringEquiv : ULift.{0} ℂ ≃+* ℂ).toRingHom) :=
            (Category.assoc _ _ _).symm
        _ = ComplexPoint.affineSpecStructureMap Γ(U.1.toScheme, ⊤) ≫
            Spec.map (CommRingCat.ofHom (ULift.ringEquiv : ULift.{0} ℂ ≃+* ℂ).toRingHom) :=
            congrArg (fun f => f ≫ Spec.map (CommRingCat.ofHom (ULift.ringEquiv : ULift.{0} ℂ ≃+* ℂ).toRingHom)) w0
    let β : TU' ≅ TA :=
      { hom := ObjectProperty.homMk (Over.homMk (Scheme.isoSpec U.1.toScheme).hom hwβ)
        inv := ObjectProperty.homMk (Over.homMk (Scheme.isoSpec U.1.toScheme).inv hwβinv)
        hom_inv_id := by
          ext1
          apply Over.OverMorphism.ext
          show (Scheme.isoSpec U.1.toScheme).hom ≫ (Scheme.isoSpec U.1.toScheme).inv = 𝟙 _
          exact Iso.hom_inv_id _
        inv_hom_id := by
          ext1
          apply Over.OverMorphism.ext
          show (Scheme.isoSpec U.1.toScheme).inv ≫ (Scheme.isoSpec U.1.toScheme).hom = 𝟙 _
          exact Iso.inv_hom_id _ }
    obtain ⟨eaff, heaff⟩ := bridgeAffineAnalytificationHomeomorph Γ(U.1.toScheme, ⊤)
    let isoOver : Over.mk (ComplexPoint.affineSpecStructureMap Γ(U.1.toScheme, ⊤)) ≅
        ComplexPoint.openScheme Y U.1 :=
      Over.isoMk (Scheme.isoSpec U.1.toScheme).symm w0
    let eU : (ComplexAnalytic.analytification.obj (TY.restrict U.1)).toLocallyRingedSpace.toTopCat ≃ₜ
        ComplexPoint (ComplexPoint.openScheme Y U.1) :=
      Homeomorph.trans (Homeomorph.trans
        (Homeomorph.trans
          (TopCat.homeoOfIso (LocallyRingedSpace.forgetToTop.mapIso
            (ComplexAnalytic.AnalyticSpace.forgetToLocallyRingedSpace.mapIso
              (ComplexAnalytic.analytification.mapIso α))))
          (TopCat.homeoOfIso (LocallyRingedSpace.forgetToTop.mapIso
            (ComplexAnalytic.AnalyticSpace.forgetToLocallyRingedSpace.mapIso
              (ComplexAnalytic.analytification.mapIso β)))))
        eaff)
      { toEquiv :=
          { toFun := AlgebraicGeometry.Point.map isoOver.hom
            invFun := AlgebraicGeometry.Point.map isoOver.inv
            left_inv := fun z => by
              simp [← AlgebraicGeometry.Point.map_comp_apply]
            right_inv := fun z => by
              simp [← AlgebraicGeometry.Point.map_comp_apply] }
        continuous_toFun := AlgebraicGeometry.Point.continuous_map _
        continuous_invFun := AlgebraicGeometry.Point.continuous_map _ }
    refine ⟨eU, fun y => ?_⟩
    set y2 := (ComplexAnalytic.analytification.map β.hom).toLRSHom.base
      ((ComplexAnalytic.analytification.map α.hom).toLRSHom.base y) with hy2
    have hα : (ComplexAnalytic.analytificationπLRS TU').base
        ((ComplexAnalytic.analytification.map α.hom).toLRSHom.base y) =
        α.hom.hom.left.base ((ComplexAnalytic.analytificationπLRS (TY.restrict U.1)).base y) :=
      congrFun (congrArg (fun f => f.base)
        (ComplexAnalytic.analytificationπLRS_naturality α.hom)) y
    have hβ : (ComplexAnalytic.analytificationπLRS TA).base y2 =
        β.hom.hom.left.base ((ComplexAnalytic.analytificationπLRS TU').base
          ((ComplexAnalytic.analytification.map α.hom).toLRSHom.base y)) :=
      congrFun (congrArg (fun f => f.base)
        (ComplexAnalytic.analytificationπLRS_naturality β.hom)) _
    have step4 : (eU y).underlying =
        (Scheme.isoSpec U.1.toScheme).inv.base ((eaff y2).underlying) := by
      show (AlgebraicGeometry.Point.map isoOver.hom (eaff y2)).underlying = _
      rw [AlgebraicGeometry.Point.underlying_map]
      rfl
    rw [step4, ← heaff y2, hβ]
    show (ComplexAnalytic.analytificationπLRS (TY.restrict U.1)).base y =
      (Scheme.isoSpec U.1.toScheme).inv.base
        ((Scheme.isoSpec U.1.toScheme).hom.base
          ((ComplexAnalytic.analytificationπLRS TU').base
            ((ComplexAnalytic.analytification.map α.hom).toLRSHom.base y)))
    rw [hα]
    show (ComplexAnalytic.analytificationπLRS (TY.restrict U.1)).base y =
      (Scheme.isoSpec U.1.toScheme).inv.base
        ((Scheme.isoSpec U.1.toScheme).hom.base
          ((ComplexAnalytic.analytificationπLRS (TY.restrict U.1)).base y))
    exact (congrFun (congrArg (fun f => f.base)
      (Scheme.isoSpec U.1.toScheme).hom_inv_id) _).symm
  choose eU heU using hU
  have hex : ∀ y : (ComplexAnalytic.analytification.obj TY).toLocallyRingedSpace.toTopCat,
      ∃ U : Ysch.affineOpens, (ComplexAnalytic.analytificationπLRS TY).base y ∈ U.1 :=
    fun y => ComplexAnalytic.exists_affineOpens_mem Ysch _
  have hexZ : ∀ z : ComplexPoint Y, ∃ U : Ysch.affineOpens, z ∈ AlgebraicGeometry.Point.overOpen U.1 :=
    fun z => ComplexAnalytic.exists_affineOpens_mem Ysch z.underlying
  let Φ : (ComplexAnalytic.analytification.obj TY).toLocallyRingedSpace.toTopCat →
      ComplexPoint Y := fun y =>
    let U := Classical.choose (hex y)
    AlgebraicGeometry.Point.map (ComplexPoint.openInclusion Y U.1)
      (eU U ((ComplexAnalytic.analytificationRestrictIso TY U.1).inv.toLRSHom.base
        ⟨y, Classical.choose_spec (hex y)⟩))
  let Ψ : ComplexPoint Y →
      (ComplexAnalytic.analytification.obj TY).toLocallyRingedSpace.toTopCat := fun z =>
    let U := Classical.choose (hexZ z)
    ((ComplexAnalytic.analytificationRestrictIso TY U.1).hom.toLRSHom.base
      ((eU U).symm ((ComplexPoint.openHomeomorph Y U.1).symm
        ⟨z, Classical.choose_spec (hexZ z)⟩))).1
  have hΦU : ∀ (V : Ysch.affineOpens)
      (y : (ComplexAnalytic.analytification.obj TY).toLocallyRingedSpace.toTopCat)
      (hy : (ComplexAnalytic.analytificationπLRS TY).base y ∈ V.1),
      (AlgebraicGeometry.Point.map (ComplexPoint.openInclusion Y V.1)
        (eU V ((ComplexAnalytic.analytificationRestrictIso TY V.1).inv.toLRSHom.base
          ⟨y, hy⟩))).underlying =
        (ComplexAnalytic.analytificationπLRS TY).base y := by
    intro V y hy
    rw [AlgebraicGeometry.Point.underlying_map]
    have h1 : (ComplexAnalytic.analytificationπLRS (TY.restrict V.1)).base
        ((ComplexAnalytic.analytificationRestrictIso TY V.1).inv.toLRSHom.base ⟨y, hy⟩) =
        ⟨(ComplexAnalytic.analytificationπLRS TY).base y, hy⟩ := by
      have h := congrFun (congrArg (fun f => f.base)
        (ComplexAnalytic.analytificationRestrictIso_hom_comp TY V.1))
        ((ComplexAnalytic.analytificationRestrictIso TY V.1).inv.toLRSHom.base ⟨y, hy⟩)
      have h2 : (ComplexAnalytic.analytificationRestrictIso TY V.1).hom.toLRSHom.base
          ((ComplexAnalytic.analytificationRestrictIso TY V.1).inv.toLRSHom.base ⟨y, hy⟩) =
          (⟨y, hy⟩ : ((ComplexAnalytic.analytification.obj TY).restrict
            (ComplexAnalytic.analytificationPreimage TY V.1)).toLocallyRingedSpace.toTopCat) :=
        congrFun (congrArg (fun f => f.base)
          (ComplexAnalytic.analytificationRestrictIso TY V.1).inv_hom_id) _
      have h' : (ComplexAnalytic.restrictπ (ComplexAnalytic.analytificationπ TY) V.1).left.base
          ((ComplexAnalytic.analytificationRestrictIso TY V.1).hom.toLRSHom.base
            ((ComplexAnalytic.analytificationRestrictIso TY V.1).inv.toLRSHom.base ⟨y, hy⟩)) =
          (ComplexAnalytic.analytificationπLRS (TY.restrict V.1)).base
            ((ComplexAnalytic.analytificationRestrictIso TY V.1).inv.toLRSHom.base ⟨y, hy⟩) := h
      rw [h2] at h'
      apply Subtype.ext
      rw [← h']
      exact ComplexAnalytic.base_restrictHom _ _ _
    rw [← heU V, h1]
    rfl
  have hΦ : ∀ (U : Ysch.affineOpens)
      (y : (ComplexAnalytic.analytification.obj TY).toLocallyRingedSpace.toTopCat)
      (hy : (ComplexAnalytic.analytificationπLRS TY).base y ∈ U.1),
      Φ y = AlgebraicGeometry.Point.map (ComplexPoint.openInclusion Y U.1)
        (eU U ((ComplexAnalytic.analytificationRestrictIso TY U.1).inv.toLRSHom.base
          ⟨y, hy⟩)) := by
    intro U y hy
    apply ComplexPoint.underlying_injective_of_locallyOfFiniteType
    rw [hΦU U y hy]
    exact hΦU (Classical.choose (hex y)) y (Classical.choose_spec (hex y))
  have hΨU : ∀ (U : Ysch.affineOpens) (z : ComplexPoint Y) (hz : z ∈ AlgebraicGeometry.Point.overOpen U.1),
      (ComplexAnalytic.analytificationπLRS TY).base
        (((ComplexAnalytic.analytificationRestrictIso TY U.1).hom.toLRSHom.base
          ((eU U).symm ((ComplexPoint.openHomeomorph Y U.1).symm ⟨z, hz⟩))).1) =
        z.underlying := by
    intro U z hz
    have h1 : (ComplexAnalytic.analytificationπLRS (TY.restrict U.1)).base
        ((eU U).symm ((ComplexPoint.openHomeomorph Y U.1).symm ⟨z, hz⟩)) =
        ((ComplexPoint.openHomeomorph Y U.1).symm ⟨z, hz⟩).underlying := by
      have h := heU U ((eU U).symm ((ComplexPoint.openHomeomorph Y U.1).symm ⟨z, hz⟩))
      rw [(eU U).apply_symm_apply] at h
      exact h
    have h2 : (ComplexAnalytic.analytificationπLRS TY).base
        (((ComplexAnalytic.analytificationRestrictIso TY U.1).hom.toLRSHom.base
          ((eU U).symm ((ComplexPoint.openHomeomorph Y U.1).symm ⟨z, hz⟩))).1) =
        (U.1.ι).base ((ComplexAnalytic.analytificationπLRS (TY.restrict U.1)).base
          ((eU U).symm ((ComplexPoint.openHomeomorph Y U.1).symm ⟨z, hz⟩))) := by
      have h := congrFun (congrArg (fun f => f.base)
        (ComplexAnalytic.analytificationRestrictIso_hom_comp TY U.1))
        ((eU U).symm ((ComplexPoint.openHomeomorph Y U.1).symm ⟨z, hz⟩))
      have h' : (ComplexAnalytic.restrictπ (ComplexAnalytic.analytificationπ TY) U.1).left.base
          ((ComplexAnalytic.analytificationRestrictIso TY U.1).hom.toLRSHom.base
            ((eU U).symm ((ComplexPoint.openHomeomorph Y U.1).symm ⟨z, hz⟩))) =
          (ComplexAnalytic.analytificationπLRS (TY.restrict U.1)).base
            ((eU U).symm ((ComplexPoint.openHomeomorph Y U.1).symm ⟨z, hz⟩)) := h
      have h4 := ComplexAnalytic.base_restrictHom (ComplexAnalytic.analytificationπ TY).left U.1
        ((ComplexAnalytic.analytificationRestrictIso TY U.1).hom.toLRSHom.base
          ((eU U).symm ((ComplexPoint.openHomeomorph Y U.1).symm ⟨z, hz⟩)))
      have h5 := congrArg Subtype.val h'
      exact h4.symm.trans h5
    have h3 : AlgebraicGeometry.Point.map (ComplexPoint.openInclusion Y U.1)
        ((ComplexPoint.openHomeomorph Y U.1).symm ⟨z, hz⟩) = z := by
      have h := congrArg Subtype.val
        ((ComplexPoint.openHomeomorph Y U.1).apply_symm_apply ⟨z, hz⟩)
      exact h
    have h4 : (U.1.ι).base (((ComplexPoint.openHomeomorph Y U.1).symm ⟨z, hz⟩).underlying) =
        (AlgebraicGeometry.Point.map (ComplexPoint.openInclusion Y U.1)
          ((ComplexPoint.openHomeomorph Y U.1).symm ⟨z, hz⟩)).underlying := by
      rw [AlgebraicGeometry.Point.underlying_map] <;> rfl
    rw [h2, h1, h4, h3]
  have hmem : ∀ (U : Ysch.affineOpens) (z : ComplexPoint Y) (hz : z ∈ AlgebraicGeometry.Point.overOpen U.1),
      (((ComplexAnalytic.analytificationRestrictIso TY U.1).hom.toLRSHom.base
        ((eU U).symm ((ComplexPoint.openHomeomorph Y U.1).symm ⟨z, hz⟩))).1) ∈
        ComplexAnalytic.analytificationPreimage TY U.1 := by
    intro U z hz
    show (ComplexAnalytic.analytificationπLRS TY).base
      (((ComplexAnalytic.analytificationRestrictIso TY U.1).hom.toLRSHom.base
        ((eU U).symm ((ComplexPoint.openHomeomorph Y U.1).symm ⟨z, hz⟩))).1) ∈ U.1
    rw [hΨU U z hz]
    exact hz
  have hΦΨ : ∀ (U : Ysch.affineOpens) (z : ComplexPoint Y) (hz : z ∈ AlgebraicGeometry.Point.overOpen U.1),
      AlgebraicGeometry.Point.map (ComplexPoint.openInclusion Y U.1)
        (eU U ((ComplexAnalytic.analytificationRestrictIso TY U.1).inv.toLRSHom.base
          ⟨(((ComplexAnalytic.analytificationRestrictIso TY U.1).hom.toLRSHom.base
            ((eU U).symm ((ComplexPoint.openHomeomorph Y U.1).symm ⟨z, hz⟩))).1), hmem U z hz⟩)) = z := by
    intro U z hz
    have hinv : (ComplexAnalytic.analytificationRestrictIso TY U.1).inv.toLRSHom.base
        ⟨(((ComplexAnalytic.analytificationRestrictIso TY U.1).hom.toLRSHom.base
          ((eU U).symm ((ComplexPoint.openHomeomorph Y U.1).symm ⟨z, hz⟩))).1), hmem U z hz⟩ =
        (eU U).symm ((ComplexPoint.openHomeomorph Y U.1).symm ⟨z, hz⟩) := by
      apply (ComplexAnalytic.AnalyticSpace.bijective_base_of_isIso
        (ComplexAnalytic.analytificationRestrictIso TY U.1).hom).1
      have h2 := congrFun (congrArg (fun f => f.base)
        (ComplexAnalytic.analytificationRestrictIso TY U.1).inv_hom_id)
        (⟨(((ComplexAnalytic.analytificationRestrictIso TY U.1).hom.toLRSHom.base
          ((eU U).symm ((ComplexPoint.openHomeomorph Y U.1).symm ⟨z, hz⟩))).1), hmem U z hz⟩ :
          ((ComplexAnalytic.analytification.obj TY).restrict
            (ComplexAnalytic.analytificationPreimage TY U.1)).toLocallyRingedSpace.toTopCat)
      exact h2.trans (Subtype.eta _ (hmem U z hz))
    rw [hinv, (eU U).apply_symm_apply]
    have h3 : AlgebraicGeometry.Point.map (ComplexPoint.openInclusion Y U.1)
        ((ComplexPoint.openHomeomorph Y U.1).symm ⟨z, hz⟩) = z := by
      have h := congrArg Subtype.val
        ((ComplexPoint.openHomeomorph Y U.1).apply_symm_apply ⟨z, hz⟩)
      exact h
    rw [h3]
  have hleft : ∀ z : ComplexPoint Y, Φ (Ψ z) = z := by
    intro z
    have hπΨ : (ComplexAnalytic.analytificationπLRS TY).base (Ψ z) = z.underlying :=
      hΨU (Classical.choose (hexZ z)) z (Classical.choose_spec (hexZ z))
    have hmemΨ : Ψ z ∈ ComplexAnalytic.analytificationPreimage TY (Classical.choose (hexZ z)).1 := by
      show (ComplexAnalytic.analytificationπLRS TY).base (Ψ z) ∈ (Classical.choose (hexZ z)).1
      rw [hπΨ]
      exact Classical.choose_spec (hexZ z)
    calc Φ (Ψ z) = AlgebraicGeometry.Point.map
          (ComplexPoint.openInclusion Y (Classical.choose (hexZ z)).1)
          (eU (Classical.choose (hexZ z))
            ((ComplexAnalytic.analytificationRestrictIso TY (Classical.choose (hexZ z)).1).inv.toLRSHom.base
              ⟨Ψ z, hmemΨ⟩)) :=
        hΦ (Classical.choose (hexZ z)) (Ψ z) hmemΨ
      _ = z := hΦΨ (Classical.choose (hexZ z)) z (Classical.choose_spec (hexZ z))
  have hΨ : ∀ (U : Ysch.affineOpens) (z : ComplexPoint Y) (hz : z ∈ AlgebraicGeometry.Point.overOpen U.1),
      Ψ z = (((ComplexAnalytic.analytificationRestrictIso TY U.1).hom.toLRSHom.base
        ((eU U).symm ((ComplexPoint.openHomeomorph Y U.1).symm ⟨z, hz⟩))).1) := by
    intro U z hz
    have hπΨ : (ComplexAnalytic.analytificationπLRS TY).base (Ψ z) = z.underlying :=
      hΨU (Classical.choose (hexZ z)) z (Classical.choose_spec (hexZ z))
    haveI : LocallyOfFiniteType (ComplexPoint.openScheme Y U.1).hom := by
      change LocallyOfFiniteType (U.1.ι ≫ Y.hom)
      infer_instance
    have hmemΨU : Ψ z ∈ ComplexAnalytic.analytificationPreimage TY U.1 := by
      show (ComplexAnalytic.analytificationπLRS TY).base (Ψ z) ∈ U.1
      rw [hπΨ]
      exact hz
    have hinv : (ComplexAnalytic.analytificationRestrictIso TY U.1).inv.toLRSHom.base
        ⟨Ψ z, hmemΨU⟩ =
        (eU U).symm ((ComplexPoint.openHomeomorph Y U.1).symm ⟨z, hz⟩) := by
      apply (eU U).injective
      simp only [(eU U).apply_symm_apply]
      apply ComplexPoint.underlying_injective_of_locallyOfFiniteType
      rw [← heU U]
      apply Subtype.ext
      have h' : (ComplexAnalytic.restrictπ (ComplexAnalytic.analytificationπ TY) U.1).left.base
          ((ComplexAnalytic.analytificationRestrictIso TY U.1).hom.toLRSHom.base
            ((ComplexAnalytic.analytificationRestrictIso TY U.1).inv.toLRSHom.base ⟨Ψ z, hmemΨU⟩)) =
          (ComplexAnalytic.analytificationπLRS (TY.restrict U.1)).base
            ((ComplexAnalytic.analytificationRestrictIso TY U.1).inv.toLRSHom.base ⟨Ψ z, hmemΨU⟩) :=
        congrFun (congrArg (fun f => f.base)
          (ComplexAnalytic.analytificationRestrictIso_hom_comp TY U.1)) _
      have h4 : (ComplexAnalytic.analytificationRestrictIso TY U.1).hom.toLRSHom.base
          ((ComplexAnalytic.analytificationRestrictIso TY U.1).inv.toLRSHom.base ⟨Ψ z, hmemΨU⟩) =
          (⟨Ψ z, hmemΨU⟩ : ((ComplexAnalytic.analytification.obj TY).restrict
            (ComplexAnalytic.analytificationPreimage TY U.1)).toLocallyRingedSpace.toTopCat) :=
        congrFun (congrArg (fun f => f.base)
          (ComplexAnalytic.analytificationRestrictIso TY U.1).inv_hom_id) _
      have h5 := congrArg Subtype.val h'
      rw [h4] at h5
      have h10 := ComplexAnalytic.base_restrictHom (ComplexAnalytic.analytificationπ TY).left U.1
        ⟨Ψ z, hmemΨU⟩
      have h3 : AlgebraicGeometry.Point.map (ComplexPoint.openInclusion Y U.1)
          ((ComplexPoint.openHomeomorph Y U.1).symm ⟨z, hz⟩) = z := by
        have h := congrArg Subtype.val
          ((ComplexPoint.openHomeomorph Y U.1).apply_symm_apply ⟨z, hz⟩)
        exact h
      exact h5.symm.trans (h10.trans (hπΨ.trans ((congrArg AlgebraicGeometry.Point.underlying h3.symm).trans
        (by rw [AlgebraicGeometry.Point.underlying_map] <;> rfl))))
    have h7 : (ComplexAnalytic.analytificationRestrictIso TY U.1).hom.toLRSHom.base ((ComplexAnalytic.analytificationRestrictIso TY U.1).inv.toLRSHom.base ⟨Ψ z, hmemΨU⟩) =
        (⟨Ψ z, hmemΨU⟩ :
          ((ComplexAnalytic.analytification.obj TY).restrict
            (ComplexAnalytic.analytificationPreimage TY U.1)).toLocallyRingedSpace.toTopCat) :=
      congrFun (congrArg (fun f => f.base)
        (ComplexAnalytic.analytificationRestrictIso TY U.1).inv_hom_id) _
    rw [hinv] at h7
    exact congrArg Subtype.val h7.symm
  have hright : ∀ y : (ComplexAnalytic.analytification.obj TY).toLocallyRingedSpace.toTopCat,
      Ψ (Φ y) = y := by
    intro y
    have hπΦ : (Φ y).underlying =
        (ComplexAnalytic.analytificationπLRS TY).base y :=
      hΦU (Classical.choose (hex y)) y (Classical.choose_spec (hex y))
    set V := Classical.choose (hexZ (Φ y)) with hVdef
    have hzV : Φ y ∈ AlgebraicGeometry.Point.overOpen V.1 :=
      Classical.choose_spec (hexZ (Φ y))
    have hπV : (ComplexAnalytic.analytificationπLRS TY).base y ∈ V.1 := hπΦ ▸ hzV
    haveI : LocallyOfFiniteType (ComplexPoint.openScheme Y V.1).hom := by
      change LocallyOfFiniteType (V.1.ι ≫ Y.hom)
      infer_instance
    have hinv : (ComplexAnalytic.analytificationRestrictIso TY V.1).inv.toLRSHom.base
        ⟨y, hπV⟩ =
        (eU V).symm ((ComplexPoint.openHomeomorph Y V.1).symm ⟨Φ y, hzV⟩) := by
      apply (eU V).injective
      simp only [(eU V).apply_symm_apply]
      apply ComplexPoint.underlying_injective_of_locallyOfFiniteType
      rw [← heU V]
      apply Subtype.ext
      show (V.1.ι).base ((ComplexAnalytic.analytificationπLRS (TY.restrict V.1)).base
          ((ComplexAnalytic.analytificationRestrictIso TY V.1).inv.toLRSHom.base ⟨y, hπV⟩)) =
        (V.1.ι).base (((ComplexPoint.openHomeomorph Y V.1).symm ⟨Φ y, hzV⟩).underlying)
      have h' : (ComplexAnalytic.restrictπ (ComplexAnalytic.analytificationπ TY) V.1).left.base
          ((ComplexAnalytic.analytificationRestrictIso TY V.1).hom.toLRSHom.base
            ((ComplexAnalytic.analytificationRestrictIso TY V.1).inv.toLRSHom.base ⟨y, hπV⟩)) =
          (ComplexAnalytic.analytificationπLRS (TY.restrict V.1)).base
            ((ComplexAnalytic.analytificationRestrictIso TY V.1).inv.toLRSHom.base ⟨y, hπV⟩) :=
        congrFun (congrArg (fun f => f.base)
          (ComplexAnalytic.analytificationRestrictIso_hom_comp TY V.1)) _
      have h4 : (ComplexAnalytic.analytificationRestrictIso TY V.1).hom.toLRSHom.base
          ((ComplexAnalytic.analytificationRestrictIso TY V.1).inv.toLRSHom.base ⟨y, hπV⟩) =
          (⟨y, hπV⟩ : ((ComplexAnalytic.analytification.obj TY).restrict
            (ComplexAnalytic.analytificationPreimage TY V.1)).toLocallyRingedSpace.toTopCat) :=
        congrFun (congrArg (fun f => f.base)
          (ComplexAnalytic.analytificationRestrictIso TY V.1).inv_hom_id) _
      have h5 := congrArg Subtype.val h'
      rw [h4] at h5
      have h10 := ComplexAnalytic.base_restrictHom (ComplexAnalytic.analytificationπ TY).left V.1
        ⟨y, hπV⟩
      have h3 : AlgebraicGeometry.Point.map (ComplexPoint.openInclusion Y V.1)
          ((ComplexPoint.openHomeomorph Y V.1).symm ⟨Φ y, hzV⟩) = Φ y := by
        have h := congrArg Subtype.val
          ((ComplexPoint.openHomeomorph Y V.1).apply_symm_apply ⟨Φ y, hzV⟩)
        exact h
      exact h5.symm.trans (h10.trans (hπΦ.symm.trans
        ((congrArg AlgebraicGeometry.Point.underlying h3.symm).trans
          (by rw [AlgebraicGeometry.Point.underlying_map] <;> rfl))))
    show (((ComplexAnalytic.analytificationRestrictIso TY V.1).hom.toLRSHom.base
      ((eU V).symm ((ComplexPoint.openHomeomorph Y V.1).symm ⟨Φ y, hzV⟩))).1) = y
    rw [← hinv]
    have h6 : (ComplexAnalytic.analytificationRestrictIso TY V.1).hom.toLRSHom.base
        ((ComplexAnalytic.analytificationRestrictIso TY V.1).inv.toLRSHom.base ⟨y, hπV⟩) =
        (⟨y, hπV⟩ : ((ComplexAnalytic.analytification.obj TY).restrict
          (ComplexAnalytic.analytificationPreimage TY V.1)).toLocallyRingedSpace.toTopCat) :=
      congrFun (congrArg (fun f => f.base)
        (ComplexAnalytic.analytificationRestrictIso TY V.1).inv_hom_id) _
    exact congrArg Subtype.val h6
  have hcontΦ : Continuous Φ := by
    apply continuous_of_continuousOn_iUnion_of_isOpen
      (s := fun U : Ysch.affineOpens =>
        (ComplexAnalytic.analytificationπLRS TY).base ⁻¹' (U.1 : Set Ysch))
    · intro U
      rw [continuousOn_iff_continuous_restrict]
      show Continuous (fun y : ((ComplexAnalytic.analytificationπLRS TY).base ⁻¹' (U.1 : Set Ysch)) => Φ y.1)
      have hfun : (fun y : ((ComplexAnalytic.analytificationπLRS TY).base ⁻¹' (U.1 : Set Ysch)) =>
          Φ y.1) =
          fun y => AlgebraicGeometry.Point.map (ComplexPoint.openInclusion Y U.1)
            (eU U ((ComplexAnalytic.analytificationRestrictIso TY U.1).inv.toLRSHom.base y)) :=
        funext fun y => hΦ U y.1 y.2
      rw [hfun]
      exact (AlgebraicGeometry.Point.continuous_map _).comp
        ((eU U).continuous_toFun.comp
          (TopCat.homeoOfIso (LocallyRingedSpace.forgetToTop.mapIso
            (ComplexAnalytic.AnalyticSpace.forgetToLocallyRingedSpace.mapIso
              (ComplexAnalytic.analytificationRestrictIso TY U.1).symm))).continuous_toFun)
    · intro U
      exact U.1.isOpen.preimage (ComplexAnalytic.analytificationπLRS TY).base.hom.continuous
    · apply Set.eq_univ_of_forall
      intro y
      obtain ⟨U, hU⟩ := hex y
      exact Set.mem_iUnion_of_mem U hU
  have hcontΨ : Continuous Ψ := by
    apply continuous_of_continuousOn_iUnion_of_isOpen
      (s := fun U : Ysch.affineOpens => AlgebraicGeometry.Point.overOpen U.1)
    · intro U
      rw [continuousOn_iff_continuous_restrict]
      show Continuous (fun z : (AlgebraicGeometry.Point.overOpen U.1 : Set (ComplexPoint Y)) => Ψ z.1)
      have hfun : (fun z : (AlgebraicGeometry.Point.overOpen U.1 : Set (ComplexPoint Y)) =>
          Ψ z.1) =
          fun z => (((ComplexAnalytic.analytificationRestrictIso TY U.1).hom.toLRSHom.base
            ((eU U).symm ((ComplexPoint.openHomeomorph Y U.1).symm z))).1) :=
        funext fun z => hΨ U z.1 z.2
      rw [hfun]
      exact continuous_subtypeVal.comp
        ((TopCat.homeoOfIso (LocallyRingedSpace.forgetToTop.mapIso
          (ComplexAnalytic.AnalyticSpace.forgetToLocallyRingedSpace.mapIso
            (ComplexAnalytic.analytificationRestrictIso TY U.1)))).continuous_toFun.comp
          ((eU U).symm.continuous_toFun.comp
            (ComplexPoint.openHomeomorph Y U.1).symm.continuous_toFun))
    · intro U
      exact AlgebraicGeometry.Point.isOpen_overOpen _
    · apply Set.eq_univ_of_forall
      intro z
      obtain ⟨U, hU⟩ := hexZ z
      exact Set.mem_iUnion_of_mem U hU
  refine ⟨{ toEquiv := { toFun := Φ, invFun := Ψ, left_inv := hright, right_inv := hleft }, continuous_toFun := hcontΦ, continuous_invFun := hcontΨ }, ?_⟩
  intro y
  exact (hΦU (Classical.choose (hex y)) y (Classical.choose_spec (hex y))).symm

/-- Descent square for the projective analytification bridge: the descended comparison
composed with the closed immersion equals evaluation on the closed analytic subspace. -/
private theorem bridgeDescentSquare (N : ℕ) {X : Scheme}
    (i : X ⟶ ProjectiveSpace (Fin (N + 1)) (Spec (CommRingCat.of ℂ))) [IsClosedImmersion i]
    (hI : SheafOfModules.IsCoherent i.ker.toModules) :
    let Y : Over (Spec (CommRingCat.of ℂ)) :=
      Over.mk (ProjectiveSpace.toBase (Fin (N + 1)) (Spec (CommRingCat.of ℂ)))
    letI : SmoothOfRelativeDimension N Y.hom :=
      projective_space_smooth_relative_dimension N
    letI : SecondCountableTopology (ComplexPoint Y) :=
      ChartedSpace.secondCountable_of_sigmaCompact (Fin N → ℂ) (ComplexPoint Y)
    let ambient : AnalyticSpace ℂ :=
      AnalyticSpace.toSpace (ContinuousLinearEquiv.refl ℂ (Fin N → ℂ)) ⟨ComplexPoint Y⟩
    let Jan : Manifold.IdealSheaf ambient.𝒪 :=
      «ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.gaga_global_sections.ideal_analytification»
        N i.ker hI
    (closed_subscheme_analytification_for_closed_immersion N i).sourceHom ≫ i.toLRSHom =
      (AnalyticSpace.closedSubspaceι ambient Jan).1 ≫ complexPointEvaluationHom Y N := by
  intro Y ambient Jan
  letI : SmoothOfRelativeDimension N Y.hom := projective_space_smooth_relative_dimension N
  letI : SecondCountableTopology (ComplexPoint Y) :=
    ChartedSpace.secondCountable_of_sigmaCompact (Fin N → ℂ) (ComplexPoint Y)
  let d := closed_subscheme_analytification_for_closed_immersion N i
  let j : (projectiveIdealAnalyticSubspace N i.ker hI).toLocallyRingedSpace ⟶
      complexPointLocallyRingedSpace Y N :=
    (AnalyticSpace.closedSubspaceι ambient Jan).1
  let b := complexPointEvaluationHom Y N
  obtain ⟨hbase, hgerm, -⟩ := (Classical.choose_spec
    (Classical.choose_spec (closed_subscheme_quotient_descent N i.ker hI)).1.2).1
  have hcomm := (Classical.choose_spec
    (closed_subscheme_quotient_descent N i.ker hI)).1.1
  have hinv_i : (asIso i.toImage).inv ≫ i =
      i.ker.subschemeι := by
    have h : i.toImage ≫ i.ker.subschemeι = i :=
      Scheme.Hom.toImage_imageι i
    calc (asIso i.toImage).inv ≫ i
        = (asIso i.toImage).inv ≫
          (i.toImage ≫ i.ker.subschemeι) := by rw [h]
      _ = i.ker.subschemeι := by
          show (asIso i.toImage).inv ≫
            ((asIso i.toImage).hom ≫ i.ker.subschemeι) =
            i.ker.subschemeι
          simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have hbaseEq : (d.sourceHom ≫ i.toLRSHom).base = (j ≫ b).base := by
    ext w
    show i.base (d.sourceHom.base w) = b.base (j.base w)
    calc i.base (d.sourceHom.base w)
        = i.base ((asIso i.toImage).inv.base (d.descendedHom.base w)) := by
          rw [d.sourceHom_eq_comp] <;> rfl
      _ = i.ker.subschemeι.base (d.descendedHom.base w) :=
          congrFun (congrArg (fun f => f.base) hinv_i) _
      _ = i.ker.subschemeι.base
            ((Classical.choose (closed_subscheme_quotient_descent N
              i.ker hI) w).underlying) := by
          rw [d.descendedHom_eq]
          exact congrArg _ (hbase w)
      _ = b.base (j.base w) := by
          have h1 : i.ker.subschemeι.base
              ((Classical.choose (closed_subscheme_quotient_descent N
                i.ker hI) w).underlying) =
              (AlgebraicGeometry.Point.map
                ((Over.homMk i.ker.subschemeι rfl :
                  Over.mk (i.ker.subschemeι ≫ Y.hom) ⟶ Y))
                (Classical.choose (closed_subscheme_quotient_descent N
                  i.ker hI) w)).underlying := by
            rw [AlgebraicGeometry.Point.underlying_map]
            rfl
          rw [h1]
          exact (congrArg AlgebraicGeometry.Point.underlying (hcomm w)).trans
            (CategoryTheory.ConcreteCategory.congr_hom
              (complexPointEvaluationHom_base Y N) _).symm
  refine LocallyRingedSpace.hom_stalk_ext _ _ hbaseEq ?_
  intro w
  ext σ
  obtain ⟨U, hyU, s, rfl⟩ :=
    TopCat.Presheaf.exists_germ_eq (F := (ProjectiveSpace (Fin (N + 1))
      (Spec (CommRingCat.of ℂ))).presheaf) σ
  rw [CategoryTheory.ConcreteCategory.comp_apply, TopCat.Presheaf.stalkCongr_hom_germ]
  have hpt : d.sourceHom.base w =
      (asIso i.toImage).inv.base (d.descendedHom.base w) := by
    rw [d.sourceHom_eq_comp] <;> rfl
  have hopen : (asIso i.toImage).inv ⁻¹ᵁ (i ⁻¹ᵁ U) =
      i.ker.subschemeι ⁻¹ᵁ U :=
    (TopologicalSpace.Opens.map_comp_obj _ _ U).symm.trans
      (congrArg (fun f => (TopologicalSpace.Opens.map f).obj U)
        (congrArg (fun f => f.base) hinv_i))
  have hgerminv : ∀ (hy' : (asIso i.toImage).inv.base (d.descendedHom.base w) ∈
        i ⁻¹ᵁ U),
      (asIso i.toImage).inv.toLRSHom.stalkMap (d.descendedHom.base w)
        (X.presheaf.germ (i ⁻¹ᵁ U)
          ((asIso i.toImage).inv.base (d.descendedHom.base w)) hy'
          (i.toLRSHom.c.app (op U) s)) =
      i.ker.subscheme.toLocallyRingedSpace.presheaf.germ
        (i.ker.subschemeι ⁻¹ᵁ U) (d.descendedHom.base w)
        (by
          show i.ker.subschemeι.base (d.descendedHom.base w) ∈ U
          rw [← congrFun (congrArg (fun f => f.base) hinv_i) (d.descendedHom.base w)]
          exact hy')
        (i.ker.subschemeι.app U s) := by
    intro hy'
    have h1 := LocallyRingedSpace.stalkMap_germ_apply
      (asIso i.toImage).inv.toLRSHom (i ⁻¹ᵁ U) (d.descendedHom.base w) hy'
      (i.toLRSHom.c.app (op U) s)
    have hgermeq : ∀ (x : i.ker.subscheme)
        (hx : x ∈ i.ker.subschemeι ⁻¹ᵁ U)
        (hx' : x ∈ (asIso i.toImage).inv ⁻¹ᵁ (i ⁻¹ᵁ U)),
        i.ker.subscheme.toLocallyRingedSpace.presheaf.germ
          ((asIso i.toImage).inv ⁻¹ᵁ (i ⁻¹ᵁ U)) x hx'
          ((asIso i.toImage).inv.toLRSHom.c.app (op (i ⁻¹ᵁ U))
            (i.toLRSHom.c.app (op U) s)) =
        i.ker.subscheme.toLocallyRingedSpace.presheaf.germ
          (i.ker.subschemeι ⁻¹ᵁ U) x hx
          (i.ker.subschemeι.app U s) := by
      intro x hx hx'
      have e1 : i.ker.subscheme.toLocallyRingedSpace.presheaf.germ
          ((asIso i.toImage).inv ⁻¹ᵁ (i ⁻¹ᵁ U)) x hx'
          ((asIso i.toImage).inv.toLRSHom.c.app (op (i ⁻¹ᵁ U))
            (i.toLRSHom.c.app (op U) s)) =
          ((asIso i.toImage).inv ≫ i).toLRSHom.stalkMap x
            ((ProjectiveSpace (Fin (N + 1)) (Spec (CommRingCat.of ℂ))).presheaf.germ U
              (((asIso i.toImage).inv ≫ i).toLRSHom.base x)
              (by exact hx') s) :=
        (LocallyRingedSpace.stalkMap_germ_apply ((asIso i.toImage).inv ≫ i).toLRSHom U x (by exact hx') s).symm
      have e2 : i.ker.subscheme.toLocallyRingedSpace.presheaf.germ
          (i.ker.subschemeι ⁻¹ᵁ U) x hx
          (i.ker.subschemeι.app U s) =
          (i.ker.subschemeι.toLRSHom).stalkMap x
            ((ProjectiveSpace (Fin (N + 1)) (Spec (CommRingCat.of ℂ))).presheaf.germ U ((i.ker.subschemeι.toLRSHom).base x)
              (by exact hx) s) :=
        (LocallyRingedSpace.stalkMap_germ_apply i.ker.subschemeι.toLRSHom U x (by exact hx) s).symm
      rw [e1, e2]
      congr
      · unfold Scheme.Hom.image
        have hpt : (((asIso i.toImage).inv ≫ i).toLRSHom.base) x =
            (i.ker.subschemeι.toLRSHom.base) x :=
          congrFun (congrArg (fun f => f.base) hinv_i) x
        generalize hp : (((asIso i.toImage).inv ≫ i).toLRSHom.base) x = p
        generalize hq : (i.ker.subschemeι.toLRSHom.base) x = q
        rw [hp] at hpt
        rw [hq] at hpt
        subst hpt
        exact HEq.rfl
      · congr with x
        congr 1
        rw [hinv_i]
      · exact proof_irrel_heq hx' hx
    have hmapsec : i.ker.subscheme.toLocallyRingedSpace.presheaf.map
        (eqToHom (congrArg Opposite.op hopen))
        ((asIso i.toImage).inv.toLRSHom.c.app (op (i ⁻¹ᵁ U))
          (i.toLRSHom.c.app (op U) s)) =
        i.ker.subschemeι.app U s := by
      apply closed_subscheme_quotient_descent_lrs_germext
        ((TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing
          (F := i.ker.subscheme.toLocallyRingedSpace.presheaf)).mp
          i.ker.subscheme.IsSheaf)
      intro x hx
      rw [AnalyticSpace.GlueOver.germ_map_eqToHom]
      exact hgermeq x hx (by
        show i.base ((asIso i.toImage).inv.base x) ∈ U
        rw [show i.base ((asIso i.toImage).inv.base x) =
          i.ker.subschemeι.base x from
          congrFun (congrArg (fun f => f.base) hinv_i) x]
        exact hx)
    rw [← AnalyticSpace.GlueOver.germ_map_eqToHom _ (congrArg Opposite.op hopen) _ _ _] at h1
    rwa [hmapsec] at h1
  have hzproof : (AnalyticSpace.closedSubspaceι ambient Jan).1.base w ∈
      (Opens.map (TopCat.ofHom ⟨Point.underlying,
        ComplexPoint.continuous_underlying_to_zariski Y⟩)).obj U := by
    show AlgebraicGeometry.Point.underlying
      ((AnalyticSpace.closedSubspaceι ambient Jan).1.base w) ∈ U
    rw [← hcomm w, AlgebraicGeometry.Point.underlying_map]
    show i.ker.subschemeι.base
      ((Classical.choose (closed_subscheme_quotient_descent N
        i.ker hI) w).underlying) ∈ U
    rw [← hbase w, ← d.descendedHom_eq]
    rw [← congrFun (congrArg (fun f => f.base) hinv_i) (d.descendedHom.base w)]
    show i.base ((asIso i.toImage).inv.base
      (d.descendedHom.base w)) ∈ U
    rw [← hpt]
    exact hyU
  have hL : ((d.sourceHom ≫ i.toLRSHom).stalkMap w)
      ((ProjectiveSpace (Fin (N + 1)) (Spec (CommRingCat.of ℂ))).presheaf.germ U ((d.sourceHom ≫ i.toLRSHom).base w) hyU s) =
      (AnalyticSpace.closedSubspaceι ambient Jan).1.stalkMap w
        ((Manifold.structureSheaf ℂ (Fin N → ℂ) (ComplexPoint Y)).presheaf.germ
          ((Opens.map (TopCat.ofHom ⟨Point.underlying,
            ComplexPoint.continuous_underlying_to_zariski Y⟩)).obj U)
          ((AnalyticSpace.closedSubspaceι ambient Jan).1.base w) hzproof
          ((pointwiseEvaluationSheafMorphism Y N ≫
            (TopCat.Sheaf.pushforward CommRingCat
              (TopCat.ofHom ⟨Point.underlying,
                ComplexPoint.continuous_underlying_to_zariski Y⟩)).map
              (holomorphicStructureSheafHironakaIso (ComplexPoint Y)).hom).hom.app (op U) s)) := by
    have hgermpoint : HEq (X.presheaf.germ (i ⁻¹ᵁ U) (d.sourceHom.base w) hyU
        (i.toLRSHom.c.app (op U) s))
        (X.presheaf.germ (i ⁻¹ᵁ U)
          ((asIso i.toImage).inv.base (d.descendedHom.base w))
          (by
            show i.base ((asIso i.toImage).inv.base
              (d.descendedHom.base w)) ∈ U
            rw [← hpt]
            exact hyU)
          (i.toLRSHom.c.app (op U) s)) := by
      congr
      · funext x
        congr 1
        congr 1
      · exact proof_irrel_heq _ _
    calc ((d.sourceHom ≫ i.toLRSHom).stalkMap w)
          ((ProjectiveSpace (Fin (N + 1)) (Spec (CommRingCat.of ℂ))).presheaf.germ U ((d.sourceHom ≫ i.toLRSHom).base w) hyU s)
        = d.sourceHom.stalkMap w
            (X.presheaf.germ (i ⁻¹ᵁ U) (d.sourceHom.base w) hyU
              (i.toLRSHom.c.app (op U) s)) := by
          simp only [LocallyRingedSpace.stalkMap_comp]
          show d.sourceHom.stalkMap w
            (i.toLRSHom.stalkMap (d.sourceHom.base w)
              ((ProjectiveSpace (Fin (N + 1)) (Spec (CommRingCat.of ℂ))).presheaf.germ U
                (i.toLRSHom.base (d.sourceHom.base w)) hyU s)) = _
          erw [LocallyRingedSpace.stalkMap_germ_apply]
      _ = d.descendedHom.stalkMap w
            (i.ker.subscheme.toLocallyRingedSpace.presheaf.germ
              (i.ker.subschemeι ⁻¹ᵁ U) (d.descendedHom.base w)
              (by
                show i.ker.subschemeι.base (d.descendedHom.base w) ∈ U
                rw [← congrFun (congrArg (fun f => f.base) hinv_i) (d.descendedHom.base w)]
                show i.base ((asIso i.toImage).inv.base
                  (d.descendedHom.base w)) ∈ U
                rw [← hpt]
                exact hyU)
              (i.ker.subschemeι.app U s)) := by
          have hbinv : ∀ hf : ((d.descendedHom ≫
                (asIso i.toImage).inv.toLRSHom).base w) ∈ i ⁻¹ᵁ U,
              ((d.descendedHom ≫ (asIso i.toImage).inv.toLRSHom).stalkMap w)
                (X.presheaf.germ (i ⁻¹ᵁ U)
                  (((d.descendedHom ≫ (asIso i.toImage).inv.toLRSHom).base w)) hf
                  (i.toLRSHom.c.app (op U) s)) =
              d.descendedHom.stalkMap w
                (i.ker.subscheme.toLocallyRingedSpace.presheaf.germ
                  (i.ker.subschemeι ⁻¹ᵁ U) (d.descendedHom.base w)
                  (by
                    show i.ker.subschemeι.base (d.descendedHom.base w) ∈ U
                    rw [← congrFun (congrArg (fun f => f.base) hinv_i) (d.descendedHom.base w)]
                    show i.base ((asIso i.toImage).inv.base
                      (d.descendedHom.base w)) ∈ U
                    rw [← hpt]
                    exact hyU)
                  (i.ker.subschemeι.app U s)) := by
            intro hf
            rw [LocallyRingedSpace.stalkMap_comp]
            show d.descendedHom.stalkMap w
              (((asIso i.toImage).inv.toLRSHom.stalkMap (d.descendedHom.base w))
                (X.presheaf.germ (i ⁻¹ᵁ U)
                  (((d.descendedHom ≫ (asIso i.toImage).inv.toLRSHom).base w)) hf
                  (i.toLRSHom.c.app (op U) s))) = _
            exact congrArg _ (hgerminv hf)
          exact cast (congrArg (fun f => ∀ hf : f.base w ∈ i ⁻¹ᵁ U,
              f.stalkMap w (X.presheaf.germ (i ⁻¹ᵁ U) (f.base w) hf
                  (i.toLRSHom.c.app (op U) s)) =
                d.descendedHom.stalkMap w
                  (i.ker.subscheme.toLocallyRingedSpace.presheaf.germ
                    (i.ker.subschemeι ⁻¹ᵁ U) (d.descendedHom.base w)
                    (by
                      show i.ker.subschemeι.base (d.descendedHom.base w) ∈ U
                      rw [← congrFun (congrArg (fun f => f.base) hinv_i) (d.descendedHom.base w)]
                      show i.base ((asIso i.toImage).inv.base
                        (d.descendedHom.base w)) ∈ U
                      rw [← hpt]
                      exact hyU)
                    (i.ker.subschemeι.app U s))) d.sourceHom_eq_comp.symm) hbinv hyU
      _ = (AnalyticSpace.closedSubspaceι ambient Jan).1.stalkMap w
            ((Manifold.structureSheaf ℂ (Fin N → ℂ) (ComplexPoint Y)).presheaf.germ
              ((Opens.map (TopCat.ofHom ⟨Point.underlying,
                ComplexPoint.continuous_underlying_to_zariski Y⟩)).obj U)
              ((AnalyticSpace.closedSubspaceι ambient Jan).1.base w) hzproof
              ((pointwiseEvaluationSheafMorphism Y N ≫
                (TopCat.Sheaf.pushforward CommRingCat
                  (TopCat.ofHom ⟨Point.underlying,
                    ComplexPoint.continuous_underlying_to_zariski Y⟩)).map
                  (holomorphicStructureSheafHironakaIso (ComplexPoint Y)).hom).hom.app (op U) s)) := by
          have hdsproof : (ConcreteCategory.hom d.descendedHom.base) w ∈
              i.ker.subschemeι ⁻¹ᵁ U := by
            show i.ker.subschemeι.base (d.descendedHom.base w) ∈ U
            rw [← congrFun (congrArg (fun f => f.base) hinv_i) (d.descendedHom.base w)]
            show i.base ((asIso i.toImage).inv.base (d.descendedHom.base w)) ∈ U
            rw [← hpt]
            exact hyU
          convert hgerm U s w _ hzproof using 2
          congr
          · exact d.descendedHom_eq
          · exact d.descendedHom_eq
          · have hpt : (ConcreteCategory.hom d.descendedHom.base) w =
                (ConcreteCategory.hom
                  (Classical.choose (Classical.choose_spec
                    (closed_subscheme_quotient_descent N i.ker hI)).1.2).base) w :=
              congrFun (congrArg (fun f => f.base) d.descendedHom_eq) w
            generalize hp : (ConcreteCategory.hom d.descendedHom.base) w = p
            generalize hq : (ConcreteCategory.hom
              (Classical.choose (Classical.choose_spec
                (closed_subscheme_quotient_descent N i.ker hI)).1.2).base) w = q
            rw [hp] at hpt
            rw [hq] at hpt
            subst hpt
            exact HEq.rfl
          · exact d.descendedHom_eq
          · exact d.descendedHom_eq
          · exact d.descendedHom_eq
          · exact d.descendedHom_eq
          · funext x
            congr 1
            congr 1
            exact congrFun (congrArg (fun f => f.base) d.descendedHom_eq) w
          · exact d.descendedHom_eq
          · exact d.descendedHom_eq
          · exact d.descendedHom_eq
          · exact d.descendedHom_eq
          · exact proof_irrel_heq hdsproof
              ((congrFun (congrArg (fun f => f.base) d.descendedHom_eq) w) ▸ hdsproof :
                (ConcreteCategory.hom
                  (Classical.choose (Classical.choose_spec
                    (closed_subscheme_quotient_descent N i.ker hI)).1.2).base) w ∈
                  i.ker.subschemeι ⁻¹ᵁ U)
          · exact (congrFun (congrArg (fun f => f.base) d.descendedHom_eq) w) ▸ hdsproof
  have hyU' : (j ≫ b).base w ∈ U := by
    rw [← hbaseEq]
    exact hyU
  have hR : ((j ≫ b).stalkMap w)
      ((ProjectiveSpace (Fin (N + 1)) (Spec (CommRingCat.of ℂ))).presheaf.germ U ((j ≫ b).base w) hyU' s) =
      (AnalyticSpace.closedSubspaceι ambient Jan).1.stalkMap w
        ((Manifold.structureSheaf ℂ (Fin N → ℂ) (ComplexPoint Y)).presheaf.germ
          ((Opens.map (TopCat.ofHom ⟨Point.underlying,
            ComplexPoint.continuous_underlying_to_zariski Y⟩)).obj U)
          ((AnalyticSpace.closedSubspaceι ambient Jan).1.base w) hzproof
          ((pointwiseEvaluationSheafMorphism Y N ≫
            (TopCat.Sheaf.pushforward CommRingCat
              (TopCat.ofHom ⟨Point.underlying,
                ComplexPoint.continuous_underlying_to_zariski Y⟩)).map
              (holomorphicStructureSheafHironakaIso (ComplexPoint Y)).hom).hom.app (op U) s)) := by
    simp only [LocallyRingedSpace.stalkMap_comp, CategoryTheory.ConcreteCategory.comp_apply]
    show j.stalkMap w (b.stalkMap (j.base w)
      ((ProjectiveSpace (Fin (N + 1)) (Spec (CommRingCat.of ℂ))).presheaf.germ U (b.base (j.base w)) hyU' s)) = _
    exact congrArg _ (bridgeEvaluationGerm N U s
      ((AnalyticSpace.closedSubspaceι ambient Jan).1.base w) hzproof).symm
  exact hL.trans hR.symm
  show (j ≫ b).base w ∈ U
  rw [← hbaseEq]
  exact hyU

/-- For a complex scheme `X` with a closed projective presentation `P`, the analytification of
`X` is isomorphic, as a locally ringed space over `X`, to the Hironaka closed analytic subspace
of the complex points of the ambient projective space cut out by the analytic extension of the
kernel ideal of `P`, with its descended evaluation morphism to `X`. -/
@[blueprint "projective_analytification_hironaka_bridge"]
theorem projectiveAnalytification_hironaka_bridge
    {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of ℂ))
    (P : ProjectiveSpace.Presentation f)
    (hP : SheafOfModules.IsCoherent P.immersion.ker.toModules) :
    haveI := P.isClosedImmersion
    have hlft : LocallyOfFiniteType (Over.mk f).hom := by
      change LocallyOfFiniteType f
      rw [← P.immersion_toBase]
      infer_instance
    let d := closed_subscheme_analytification_for_closed_immersion
      P.ambientDimension P.immersion
    ∃ e : (ComplexAnalytic.analytification.obj
        (schemeLFTOfOverComplex (Over.mk f) hlft)).toLocallyRingedSpace ≅ _,
      e.hom ≫ d.sourceHom =
        (ComplexAnalytic.analytificationπ (schemeLFTOfOverComplex (Over.mk f) hlft)).left := by
  classical
  haveI : IsClosedImmersion P.immersion := P.isClosedImmersion
  have hYlft : LocallyOfFiniteType
      (ProjectiveSpace.toBase (Fin (P.ambientDimension + 1)) (Spec (CommRingCat.of ℂ))) := by
    infer_instance
  have hlftX : LocallyOfFiniteType f := by
    rw [← P.immersion_toBase]; infer_instance
  let Y : Over (Spec (CommRingCat.of ℂ)) :=
    Over.mk (ProjectiveSpace.toBase (Fin (P.ambientDimension + 1)) (Spec (CommRingCat.of ℂ)))
  haveI : SmoothOfRelativeDimension P.ambientDimension Y.hom := by
    simpa [Y] using projective_space_smooth_relative_dimension P.ambientDimension
  let TY := schemeLFTOfOverComplex Y hYlft
  let TX := schemeLFTOfOverComplex (Over.mk f) hlftX
  have hw : P.immersion ≫ (ProjectiveSpace.toBase (Fin (P.ambientDimension + 1))
        (Spec (CommRingCat.of ℂ)) ≫
        Spec.map (CommRingCat.ofHom (ULift.ringEquiv : ULift ℂ ≃+* ℂ).toRingHom)) =
      f ≫ Spec.map (CommRingCat.ofHom (ULift.ringEquiv : ULift ℂ ≃+* ℂ).toRingHom) := by
    rw [← Category.assoc, P.immersion_toBase]
  let I : TX ⟶ TY := ObjectProperty.homMk (Over.homMk P.immersion (by
    have e1 : TY.obj.hom =
        ProjectiveSpace.toBase (Fin (P.ambientDimension + 1)) (Spec (CommRingCat.of ℂ)) ≫
        Spec.map (CommRingCat.ofHom (ULift.ringEquiv : ULift ℂ ≃+* ℂ).toRingHom) := rfl
    have e2 : TX.obj.hom = f ≫
        Spec.map (CommRingCat.ofHom (ULift.ringEquiv : ULift ℂ ≃+* ℂ).toRingHom) := rfl
    rw [e1, e2]; exact hw))
  let a : (ComplexAnalytic.analytification.obj TX).toLocallyRingedSpace ⟶
      (ComplexAnalytic.analytification.obj TY).toLocallyRingedSpace :=
    (ComplexAnalytic.analytification.map I).toLRSHom
  let πX := ComplexAnalytic.analytificationπLRS TX
  let πY := ComplexAnalytic.analytificationπLRS TY
  have hnat : a ≫ πY = πX ≫ P.immersion.toLRSHom :=
    ComplexAnalytic.analytificationπLRS_naturality I
  let B := complexPointLocallyRingedSpace Y P.ambientDimension
  let b : B ⟶ (ProjectiveSpace (Fin (P.ambientDimension + 1)) (Spec (CommRingCat.of ℂ))).toLocallyRingedSpace :=
    complexPointEvaluationHom Y P.ambientDimension
  let hI : SheafOfModules.IsCoherent P.immersion.ker.toModules :=
    closed_immersion_kernel_ideal_coherent P.ambientDimension P.immersion
  let Q : AnalyticSpace ℂ := projectiveIdealAnalyticSubspace P.ambientDimension P.immersion.ker hI
  haveI : SecondCountableTopology (ComplexPoint Y) :=
    ChartedSpace.secondCountable_of_sigmaCompact (Fin P.ambientDimension → ℂ) (ComplexPoint Y)
  let ambient : AnalyticSpace ℂ :=
    AnalyticSpace.toSpace (ContinuousLinearEquiv.refl ℂ (Fin P.ambientDimension → ℂ))
      ⟨ComplexPoint Y⟩
  let Jan : Manifold.IdealSheaf ambient.𝒪 :=
    «ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.gaga_global_sections.ideal_analytification»
      P.ambientDimension P.immersion.ker hI
  let j : Q.toLocallyRingedSpace ⟶ B := (AnalyticSpace.closedSubspaceι ambient Jan).1
  let d := closed_subscheme_analytification_for_closed_immersion P.ambientDimension P.immersion
  obtain ⟨eY, heY⟩ := bridgeProjectiveAnalytificationHomeomorph P.ambientDimension
  obtain ⟨isoY, hisoYcomp, -⟩ := smoothComplexPointComparisonIso Y P.ambientDimension hYlft eY heY
  have hqeq : isoY.inv ≫ πY = b :=
    (congrArg (isoY.inv ≫ ·) hisoYcomp.symm).trans (Iso.inv_hom_id_assoc isoY _)
  have hdesc : d.sourceHom ≫ P.immersion.toLRSHom = j ≫ b :=
    bridgeDescentSquare P.ambientDimension P.immersion hI
  haveI : IsClosedImmersion I.hom.left := P.isClosedImmersion
  have germ_congr_c : ∀ {W Z : LocallyRingedSpace} {φ₁ φ₂ : W ⟶ Z} (heq : φ₁ = φ₂)
      (V : TopologicalSpace.Opens Z.toTopCat) (u : Z.presheaf.obj (op V)) (pt : W.toTopCat)
      (hpt : pt ∈ (Opens.map φ₁.base).obj V),
      W.presheaf.germ ((Opens.map φ₁.base).obj V) pt hpt ((φ₁.c.app (op V)) u) =
        W.presheaf.germ ((Opens.map φ₂.base).obj V) pt (by rw [← heq]; exact hpt)
          ((φ₂.c.app (op V)) u) := by
    intro W Z φ₁ φ₂ heq V u pt hpt
    subst heq
    rfl
  have hker_a : ∀ y : (ComplexAnalytic.analytification.obj TX).toLocallyRingedSpace.toTopCat,
      RingHom.ker (a.stalkMap y).hom =
        Ideal.map (πY.stalkMap (a.base y)).hom
          (P.immersion.toLRSHom.pushforwardStalkIdeal (πY.base (a.base y))) := by
    intro y
    have hind : Topology.IsInducing a.base :=
      (ComplexAnalytic.isClosedEmbedding_analytification_map I).isInducing
    have h1 := ComplexAnalytic.pushforwardStalkIdeal_analytification_map I (a.base y)
    have h2 := (ComplexAnalytic.analytification.map I).toLRSHom.pushforwardStalkIdeal_eq_ker
      hind y
    exact h2.symm.trans h1
  have hker_j : ∀ x : Q.toLocallyRingedSpace.toTopCat,
      RingHom.ker (j.stalkMap x).hom =
        AnalyticSpace.QuotientSpace.stalkIdeal B Jan (j.base x) := by
    intro x
    exact AnalyticSpace.QuotientSpace.ker_stalkMap_ι B Jan ⟨j.base x, x.2⟩
  have hJan : ∀ z : B.toTopCat,
      Jan.stalkIdeal z = Ideal.map (b.stalkMap z).hom
        (P.immersion.toLRSHom.pushforwardStalkIdeal (b.base z)) :=
    bridgeAnalyticStalkIdeal P.ambientDimension P.immersion hI
  have hpt_π : ∀ t : (ComplexAnalytic.analytification.obj TY).toLocallyRingedSpace.toTopCat,
      πY.base t = b.base (isoY.hom.base t) := by
    intro t
    exact (congrFun (congrArg (fun f => f.base) hisoYcomp) t).symm
  have hpt_b : ∀ x : Q.toLocallyRingedSpace.toTopCat,
      b.base (j.base x) = πY.base ((j ≫ isoY.inv).base x) := by
    intro x
    exact (congrFun (congrArg (fun f => f.base) hqeq) (j.base x)).symm
  have hinj_isoInv : ∀ z : B.toTopCat,
      Function.Injective (isoY.inv.stalkMap z).hom := by
    intro z
    haveI : CategoryTheory.IsIso (isoY.inv.stalkMap z) := inferInstance
    exact (CategoryTheory.ConcreteCategory.isIso_iff_bijective (isoY.inv.stalkMap z)).mp inferInstance |>.1
  have hsurj_isoInv : ∀ z : B.toTopCat,
      Function.Surjective (isoY.inv.stalkMap z).hom := by
    intro z
    haveI : CategoryTheory.IsIso (isoY.inv.stalkMap z) := inferInstance
    exact (CategoryTheory.ConcreteCategory.isIso_iff_bijective (isoY.inv.stalkMap z)).mp inferInstance |>.2
  have hsame : ∀ (x : Q.toLocallyRingedSpace.toTopCat)
      (y : (ComplexAnalytic.analytification.obj TX).toLocallyRingedSpace.toTopCat)
      (h : a.base y = (j ≫ isoY.inv).base x),
      Ideal.map ((TopCat.Presheaf.stalkCongr
          (ComplexAnalytic.analytification.obj TY).toLocallyRingedSpace.presheaf
          (h ▸ rfl)).hom).hom
          (RingHom.ker (a.stalkMap y).hom) =
        RingHom.ker ((j ≫ isoY.inv).stalkMap x).hom := by
    intro x y h
    have hRHS : RingHom.ker ((j ≫ isoY.inv).stalkMap x).hom =
        Ideal.map (πY.stalkMap ((j ≫ isoY.inv).base x)).hom
          (P.immersion.toLRSHom.pushforwardStalkIdeal
            (πY.base ((j ≫ isoY.inv).base x))) := by
      apply le_antisymm
      · intro σ hσ
        rw [RingHom.mem_ker] at hσ
        obtain ⟨W, hW, t, rfl⟩ := TopCat.Presheaf.exists_germ_eq _ σ
        have hg0 : Q.toLocallyRingedSpace.presheaf.germ
            ((Opens.map (j ≫ isoY.inv).base).obj W) x hW
            (((j ≫ isoY.inv).c.app (op W)) t) = 0 := by
          have h2 : ((j ≫ isoY.inv).stalkMap x)
              ((ComplexAnalytic.analytification.obj TY).toLocallyRingedSpace.presheaf.germ W
                ((j ≫ isoY.inv).base x) hW t) = 0 := hσ
          erw [LocallyRingedSpace.stalkMap_germ_apply] at h2
          exact h2
        have hker : B.presheaf.germ ((Opens.map isoY.inv.base).obj W) (j.base x) hW
            ((isoY.inv.c.app (op W)) t) ∈ RingHom.ker (j.stalkMap x).hom := by
          rw [RingHom.mem_ker]
          show (j.stalkMap x) (B.presheaf.germ ((Opens.map isoY.inv.base).obj W) (j.base x) hW
            ((isoY.inv.c.app (op W)) t)) = 0
          erw [LocallyRingedSpace.stalkMap_germ_apply]
          have hcc : ((j ≫ isoY.inv).c.app (op W)) t =
              (j.c.app (op ((Opens.map isoY.inv.base).obj W)))
                ((isoY.inv.c.app (op W)) t) := by
            rw [LocallyRingedSpace.comp_c_app]; exact CategoryTheory.ConcreteCategory.comp_apply _ _ _
          rw [hcc] at hg0
          exact hg0
        rw [hker_j x] at hker
        have hker' : B.presheaf.germ ((Opens.map isoY.inv.base).obj W) (j.base x) hW
            ((isoY.inv.c.app (op W)) t) ∈ Jan.stalkIdeal (j.base x) := hker
        rw [hJan] at hker'
        have hcomp_germ : ∀ (U : (ProjectiveSpace (Fin (P.ambientDimension + 1))
              (Spec (CommRingCat.of ℂ))).Opens)
            (s0 : (ProjectiveSpace (Fin (P.ambientDimension + 1))
              (Spec (CommRingCat.of ℂ))).presheaf.obj (op U))
            (hU1 : πY.base ((j ≫ isoY.inv).base x) ∈ U) (hU2 : b.base (j.base x) ∈ U),
            (isoY.inv.stalkMap (j.base x)) ((πY.stalkMap ((j ≫ isoY.inv).base x))
                ((ProjectiveSpace (Fin (P.ambientDimension + 1))
                  (Spec (CommRingCat.of ℂ))).presheaf.germ U
                  (πY.base ((j ≫ isoY.inv).base x)) hU1 s0)) =
              (b.stalkMap (j.base x))
                ((ProjectiveSpace (Fin (P.ambientDimension + 1))
                  (Spec (CommRingCat.of ℂ))).presheaf.germ U (b.base (j.base x)) hU2 s0) := by
          intro U s0 hU1 hU2
          erw [LocallyRingedSpace.stalkMap_germ_apply, LocallyRingedSpace.stalkMap_germ_apply,
            LocallyRingedSpace.stalkMap_germ_apply]
          have hcc : ((isoY.inv ≫ πY).c.app (op U)) s0 =
              (isoY.inv.c.app (op ((Opens.map πY.base).obj U)))
                ((πY.c.app (op U)) s0) := by
            rw [LocallyRingedSpace.comp_c_app]; exact CategoryTheory.ConcreteCategory.comp_apply _ _ _
          rw [← hcc,
            show (B.presheaf.germ ((Opens.map isoY.inv.base).obj ((Opens.map πY.base).obj U))
                (j.base x) (by
                  show πY.base ((j ≫ isoY.inv).base x) ∈ U
                  exact hU1) (((isoY.inv ≫ πY).c.app (op U)) s0)) =
              B.presheaf.germ ((Opens.map b.base).obj U) (j.base x) (by
                  show b.base (j.base x) ∈ U
                  exact hU2) ((b.c.app (op U)) s0)
              from germ_congr_c hqeq U s0 (j.base x) (by
                  show πY.base ((j ≫ isoY.inv).base x) ∈ U
                  exact hU1)]
        have heq : Ideal.map (isoY.inv.stalkMap (j.base x)).hom
              (Ideal.map (πY.stalkMap ((j ≫ isoY.inv).base x)).hom
                (P.immersion.toLRSHom.pushforwardStalkIdeal
                  (πY.base ((j ≫ isoY.inv).base x)))) =
            Ideal.map (b.stalkMap (j.base x)).hom
              (P.immersion.toLRSHom.pushforwardStalkIdeal (b.base (j.base x))) := by
          apply le_antisymm
          · apply Ideal.map_le_iff_le_comap.mpr
            apply Ideal.map_le_iff_le_comap.mpr
            intro ρ hρ
            apply Ideal.mem_comap.mpr
            apply Ideal.mem_comap.mpr
            obtain ⟨U, hU, s0, hs0, hρeq⟩ :=
              P.immersion.toLRSHom.exists_germ_eq_of_mem_pushforwardStalkIdeal _ ρ hρ
            have hU2 : b.base (j.base x) ∈ U := (hpt_b x).symm ▸ hU
            have heqρ : ((isoY.inv.stalkMap (j.base x)).hom)
                (((πY.stalkMap ((j ≫ isoY.inv).base x)).hom) ρ) =
                ((b.stalkMap (j.base x)).hom)
                  ((ProjectiveSpace (Fin (P.ambientDimension + 1))
                    (Spec (CommRingCat.of ℂ))).presheaf.germ U (b.base (j.base x)) hU2 s0) := by
              rw [← hρeq]
              exact hcomp_germ U s0 hU hU2
            exact heqρ.symm ▸ Ideal.mem_map_of_mem _
              (P.immersion.toLRSHom.germ_mem_pushforwardStalkIdeal _ _ _ hs0)
          · apply Ideal.map_le_iff_le_comap.mpr
            intro ρ hρ
            apply Ideal.mem_comap.mpr
            obtain ⟨U, hU, s0, hs0, hρeq⟩ :=
              P.immersion.toLRSHom.exists_germ_eq_of_mem_pushforwardStalkIdeal _ ρ hρ
            have hU1 : πY.base ((j ≫ isoY.inv).base x) ∈ U := (hpt_b x) ▸ hU
            have heqρ : ((b.stalkMap (j.base x)).hom) ρ =
                ((isoY.inv.stalkMap (j.base x)).hom)
                  (((πY.stalkMap ((j ≫ isoY.inv).base x)).hom)
                    ((ProjectiveSpace (Fin (P.ambientDimension + 1))
                      (Spec (CommRingCat.of ℂ))).presheaf.germ U
                      (πY.base ((j ≫ isoY.inv).base x)) hU1 s0)) := by
              rw [← hρeq]
              exact (hcomp_germ U s0 hU1 hU).symm
            exact heqρ.symm ▸ Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _
              (P.immersion.toLRSHom.germ_mem_pushforwardStalkIdeal _ _ _ hs0))
        have h1 : B.presheaf.germ ((Opens.map isoY.inv.base).obj W) (j.base x) hW
              ((isoY.inv.c.app (op W)) t) ∈
            Ideal.map (isoY.inv.stalkMap (j.base x)).hom
              (Ideal.map (πY.stalkMap ((j ≫ isoY.inv).base x)).hom
                (P.immersion.toLRSHom.pushforwardStalkIdeal
                  (πY.base ((j ≫ isoY.inv).base x)))) := by
          erw [heq]
          exact hker'
        have h2 : (ComplexAnalytic.analytification.obj TY).toLocallyRingedSpace.presheaf.germ W
              ((j ≫ isoY.inv).base x) hW t ∈
            Ideal.comap (isoY.inv.stalkMap (j.base x)).hom
              (Ideal.map (isoY.inv.stalkMap (j.base x)).hom
                (Ideal.map (πY.stalkMap ((j ≫ isoY.inv).base x)).hom
                  (P.immersion.toLRSHom.pushforwardStalkIdeal
                    (πY.base ((j ≫ isoY.inv).base x))))) := by
          apply Ideal.mem_comap.mpr
          erw [show ((isoY.inv.stalkMap (j.base x)).hom)
                ((ComplexAnalytic.analytification.obj TY).toLocallyRingedSpace.presheaf.germ W
                  ((j ≫ isoY.inv).base x) hW t) =
              B.presheaf.germ ((Opens.map isoY.inv.base).obj W) (j.base x) hW
                ((isoY.inv.c.app (op W)) t) from
              LocallyRingedSpace.stalkMap_germ_apply _ _ _ _ _]
          exact h1
        have hcomap : Ideal.comap (isoY.inv.stalkMap (j.base x)).hom
              (Ideal.map (isoY.inv.stalkMap (j.base x)).hom
                (Ideal.map (πY.stalkMap ((j ≫ isoY.inv).base x)).hom
                  (P.immersion.toLRSHom.pushforwardStalkIdeal
                    (πY.base ((j ≫ isoY.inv).base x))))) =
            Ideal.map (πY.stalkMap ((j ≫ isoY.inv).base x)).hom
              (P.immersion.toLRSHom.pushforwardStalkIdeal
                (πY.base ((j ≫ isoY.inv).base x))) := by
          have h1 := Ideal.comap_map_of_surjective (isoY.inv.stalkMap (j.base x)).hom
            (fun ρ => hsurj_isoInv (j.base x) ρ)
            (I := Ideal.map (πY.stalkMap ((j ≫ isoY.inv).base x)).hom
              (P.immersion.toLRSHom.pushforwardStalkIdeal (πY.base ((j ≫ isoY.inv).base x))))
          rw [Ideal.comap_bot_of_injective (isoY.inv.stalkMap (j.base x)).hom (hinj_isoInv (j.base x)), sup_bot_eq] at h1
          exact h1
        rwa [hcomap] at h2
      · apply Ideal.map_le_iff_le_comap.mpr
        intro ρ' hρ'
        obtain ⟨U, hU, s0, hs0, hρ'eq⟩ :=
          P.immersion.toLRSHom.exists_germ_eq_of_mem_pushforwardStalkIdeal _ ρ' hρ'
        have hmem1 : (ProjectiveSpace (Fin (P.ambientDimension + 1))
              (Spec (CommRingCat.of ℂ))).presheaf.germ U (b.base (j.base x))
            ((by show b.base (j.base x) ∈ U; rw [hpt_b x]; exact hU)) s0 ∈
            P.immersion.toLRSHom.pushforwardStalkIdeal (b.base (j.base x)) :=
          P.immersion.toLRSHom.germ_mem_pushforwardStalkIdeal _ _ _ hs0
        have hmem2 : (b.stalkMap (j.base x)).hom
            ((ProjectiveSpace (Fin (P.ambientDimension + 1))
              (Spec (CommRingCat.of ℂ))).presheaf.germ U (b.base (j.base x))
              ((by
                show b.base (j.base x) ∈ U
                rw [hpt_b x]
                exact hU)) s0) ∈ Jan.stalkIdeal (j.base x) := by
          rw [hJan]
          exact Ideal.mem_map_of_mem _ hmem1
        have hker0 : (j.stalkMap x).hom ((b.stalkMap (j.base x)).hom
            ((ProjectiveSpace (Fin (P.ambientDimension + 1))
              (Spec (CommRingCat.of ℂ))).presheaf.germ U (b.base (j.base x))
              ((hpt_b x).symm ▸ hU) s0)) = 0 := by
          have hmem : (b.stalkMap (j.base x)).hom
              ((ProjectiveSpace (Fin (P.ambientDimension + 1))
                (Spec (CommRingCat.of ℂ))).presheaf.germ U (b.base (j.base x))
                ((hpt_b x).symm ▸ hU) s0) ∈ RingHom.ker (j.stalkMap x).hom := by
            rw [hker_j x]
            exact hmem2
          exact RingHom.mem_ker.mp hmem
        apply Ideal.mem_comap.mpr
        rw [RingHom.mem_ker, ← hρ'eq]
        show ((j ≫ isoY.inv).stalkMap x) ((πY.stalkMap ((j ≫ isoY.inv).base x))
            ((ProjectiveSpace (Fin (P.ambientDimension + 1))
              (Spec (CommRingCat.of ℂ))).presheaf.germ U
              (πY.base ((j ≫ isoY.inv).base x)) hU s0)) = 0
        erw [LocallyRingedSpace.stalkMap_germ_apply, LocallyRingedSpace.stalkMap_comp]
        show (j.stalkMap x) ((isoY.inv.stalkMap (j.base x))
            ((ComplexAnalytic.analytification.obj TY).toLocallyRingedSpace.presheaf.germ
              ((Opens.map πY.base).obj U) ((j ≫ isoY.inv).base x) hU
              ((πY.c.app (op U)) s0))) = 0
        erw [LocallyRingedSpace.stalkMap_germ_apply]
        have hcc : ((isoY.inv ≫ πY).c.app (op U)) s0 =
            (isoY.inv.c.app (op ((Opens.map πY.base).obj U)))
              ((πY.c.app (op U)) s0) := by
          rw [LocallyRingedSpace.comp_c_app]; exact CategoryTheory.ConcreteCategory.comp_apply _ _ _
        rw [← hcc,
          show (B.presheaf.germ ((Opens.map isoY.inv.base).obj ((Opens.map πY.base).obj U))
              (j.base x) (by
                show πY.base ((j ≫ isoY.inv).base x) ∈ U
                exact hU) (((isoY.inv ≫ πY).c.app (op U)) s0)) =
            B.presheaf.germ ((Opens.map b.base).obj U) (j.base x)
              ((by
                show b.base (j.base x) ∈ U
                rw [hpt_b x]
                exact hU)) ((b.c.app (op U)) s0)
            from germ_congr_c hqeq U s0 (j.base x) (by
                show πY.base ((j ≫ isoY.inv).base x) ∈ U
                exact hU)]
        erw [← LocallyRingedSpace.stalkMap_germ_apply]
        exact hker0
    have hLHS : Ideal.map ((TopCat.Presheaf.stalkCongr
            (ComplexAnalytic.analytification.obj TY).toLocallyRingedSpace.presheaf
            (h ▸ rfl)).hom).hom
            (RingHom.ker (a.stalkMap y).hom) =
        Ideal.map (πY.stalkMap ((j ≫ isoY.inv).base x)).hom
          (P.immersion.toLRSHom.pushforwardStalkIdeal
            (πY.base ((j ≫ isoY.inv).base x))) := by
      apply le_antisymm
      · rw [hker_a y,
          show Ideal.map ((TopCat.Presheaf.stalkCongr
                (ComplexAnalytic.analytification.obj TY).toLocallyRingedSpace.presheaf
                (h ▸ rfl)).hom).hom
              (Ideal.map (πY.stalkMap (a.base y)).hom
                (P.immersion.toLRSHom.pushforwardStalkIdeal (πY.base (a.base y)))) =
            Ideal.map (((TopCat.Presheaf.stalkCongr
                (ComplexAnalytic.analytification.obj TY).toLocallyRingedSpace.presheaf
                (h ▸ rfl)).hom).hom.comp (πY.stalkMap (a.base y)).hom)
              (P.immersion.toLRSHom.pushforwardStalkIdeal (πY.base (a.base y))) from
            Ideal.map_map _ _]
        apply Ideal.map_le_iff_le_comap.mpr
        intro ρ hρ
        apply Ideal.mem_comap.mpr
        obtain ⟨U, hU, s0, hs0, hρeq⟩ :=
          P.immersion.toLRSHom.exists_germ_eq_of_mem_pushforwardStalkIdeal _ ρ hρ
        have hU' : πY.base ((j ≫ isoY.inv).base x) ∈ U := (congrArg πY.base h) ▸ hU
        have heq : (((TopCat.Presheaf.stalkCongr
                (ComplexAnalytic.analytification.obj TY).toLocallyRingedSpace.presheaf
                (h ▸ rfl)).hom).hom.comp (πY.stalkMap (a.base y)).hom) ρ =
            ((πY.stalkMap ((j ≫ isoY.inv).base x)).hom)
              ((ProjectiveSpace (Fin (P.ambientDimension + 1))
                (Spec (CommRingCat.of ℂ))).presheaf.germ U
                (πY.base ((j ≫ isoY.inv).base x)) hU' s0) := by
          rw [← hρeq]
          show (TopCat.Presheaf.stalkCongr
                (ComplexAnalytic.analytification.obj TY).toLocallyRingedSpace.presheaf
                (h ▸ rfl)).hom ((πY.stalkMap (a.base y))
                  ((ProjectiveSpace (Fin (P.ambientDimension + 1))
                    (Spec (CommRingCat.of ℂ))).presheaf.germ U (πY.base (a.base y)) hU s0)) =
              (πY.stalkMap ((j ≫ isoY.inv).base x))
                ((ProjectiveSpace (Fin (P.ambientDimension + 1))
                  (Spec (CommRingCat.of ℂ))).presheaf.germ U
                  (πY.base ((j ≫ isoY.inv).base x)) hU' s0)
          erw [LocallyRingedSpace.stalkMap_germ_apply, LocallyRingedSpace.stalkMap_germ_apply]
          erw [TopCat.Presheaf.stalkCongr_hom_germ _ _ _ _
            (by
              show πY.base ((j ≫ isoY.inv).base x) ∈ U
              exact hU') _]
        exact heq.symm ▸ Ideal.mem_map_of_mem _
          (P.immersion.toLRSHom.germ_mem_pushforwardStalkIdeal _ _ _ hs0)
      · rw [hker_a y]
        apply Ideal.map_le_iff_le_comap.mpr
        intro ρ' hρ'
        apply Ideal.mem_comap.mpr
        obtain ⟨U, hU, s0, hs0, hρ'eq⟩ :=
          P.immersion.toLRSHom.exists_germ_eq_of_mem_pushforwardStalkIdeal _ ρ' hρ'
        have hU' : πY.base (a.base y) ∈ U := (congrArg πY.base h).symm ▸ hU
        have heq : ((πY.stalkMap ((j ≫ isoY.inv).base x)).hom) ρ' =
            ((TopCat.Presheaf.stalkCongr
                (ComplexAnalytic.analytification.obj TY).toLocallyRingedSpace.presheaf
                (h ▸ rfl)).hom).hom ((πY.stalkMap (a.base y)).hom
                ((ProjectiveSpace (Fin (P.ambientDimension + 1))
                  (Spec (CommRingCat.of ℂ))).presheaf.germ U (πY.base (a.base y)) hU' s0)) := by
          rw [← hρ'eq]
          show (πY.stalkMap ((j ≫ isoY.inv).base x))
              ((ProjectiveSpace (Fin (P.ambientDimension + 1))
                (Spec (CommRingCat.of ℂ))).presheaf.germ U
                (πY.base ((j ≫ isoY.inv).base x)) hU s0) =
            (TopCat.Presheaf.stalkCongr
                (ComplexAnalytic.analytification.obj TY).toLocallyRingedSpace.presheaf
                (h ▸ rfl)).hom ((πY.stalkMap (a.base y))
                ((ProjectiveSpace (Fin (P.ambientDimension + 1))
                  (Spec (CommRingCat.of ℂ))).presheaf.germ U (πY.base (a.base y)) hU' s0))
          erw [LocallyRingedSpace.stalkMap_germ_apply, LocallyRingedSpace.stalkMap_germ_apply]
          erw [TopCat.Presheaf.stalkCongr_hom_germ _ _ _ _
            (by
              show πY.base ((j ≫ isoY.inv).base x) ∈ U
              exact hU) _]
        exact heq.symm ▸ Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _
          (P.immersion.toLRSHom.germ_mem_pushforwardStalkIdeal _ _ _ hs0))
    exact hLHS.trans hRHS.symm
  have hcompat : AnalyticSpace.QuotientSpace.Compat (a ≫ isoY.hom) ⊥ Jan := by
    intro y
    have hψb : (a ≫ isoY.hom) ≫ b = πX ≫ P.immersion.toLRSHom := by
      rw [CategoryTheory.Category.assoc, hisoYcomp]
      exact hnat
    show Ideal.map ((a ≫ isoY.hom).stalkMap y).hom
        (Jan.stalkIdeal ((a ≫ isoY.hom).base y)) ≤
      AnalyticSpace.QuotientSpace.stalkIdeal
        (ComplexAnalytic.analytification.obj TX).toLocallyRingedSpace ⊥ y
    rw [show AnalyticSpace.QuotientSpace.stalkIdeal
          (ComplexAnalytic.analytification.obj TX).toLocallyRingedSpace
          (⊥ : Manifold.IdealSheaf
            (ComplexAnalytic.analytification.obj TX).toLocallyRingedSpace.𝒪) y = ⊥ from
        Manifold.IdealSheaf.stalkIdeal_bot y, hJan]
    erw [show Ideal.map ((a ≫ isoY.hom).stalkMap y).hom
          (Ideal.map (b.stalkMap ((a ≫ isoY.hom).base y)).hom
            (P.immersion.toLRSHom.pushforwardStalkIdeal
              (b.base ((a ≫ isoY.hom).base y)))) =
        Ideal.map (((a ≫ isoY.hom).stalkMap y).hom.comp
            (b.stalkMap ((a ≫ isoY.hom).base y)).hom) _ from Ideal.map_map _ _]
    apply Ideal.map_le_iff_le_comap.mpr
    intro ρ hρ
    simp only [Ideal.mem_comap, Ideal.mem_bot, RingHom.comp_apply]
    obtain ⟨W, hW, s0, hs0, hρeq⟩ :=
      P.immersion.toLRSHom.exists_germ_eq_of_mem_pushforwardStalkIdeal _ ρ hρ
    have step1 : (b.stalkMap ((a ≫ isoY.hom).base y)).hom ρ =
        B.presheaf.germ ((Opens.map b.base).obj W) ((a ≫ isoY.hom).base y) hW
          ((b.c.app (op W)) s0) := by
      rw [← hρeq]
      exact LocallyRingedSpace.stalkMap_germ_apply b W _ hW s0
    show ((a ≫ isoY.hom).stalkMap y) ((b.stalkMap ((a ≫ isoY.hom).base y)).hom ρ) = 0
    calc ((a ≫ isoY.hom).stalkMap y) ((b.stalkMap ((a ≫ isoY.hom).base y)).hom ρ)
        = ((a ≫ isoY.hom).stalkMap y)
            (B.presheaf.germ ((Opens.map b.base).obj W) ((a ≫ isoY.hom).base y) hW
              ((b.c.app (op W)) s0)) := congrArg _ step1
      _ = (ComplexAnalytic.analytification.obj TX).toLocallyRingedSpace.presheaf.germ
            ((Opens.map (a ≫ isoY.hom).base).obj ((Opens.map b.base).obj W)) y
            (by
              show b.base ((a ≫ isoY.hom).base y) ∈ W
              exact hW)
            (((a ≫ isoY.hom).c.app (op ((Opens.map b.base).obj W)))
              ((b.c.app (op W)) s0)) :=
          LocallyRingedSpace.stalkMap_germ_apply _ _ _ _ _
      _ = 0 := by
          rw [show ((a ≫ isoY.hom).c.app (op ((Opens.map b.base).obj W)))
                ((b.c.app (op W)) s0) =
              (((a ≫ isoY.hom) ≫ b).c.app (op W)) s0 from by
              erw [LocallyRingedSpace.comp_c_app]
              exact CategoryTheory.ConcreteCategory.comp_apply _ _ _,
            show (ComplexAnalytic.analytification.obj TX).toLocallyRingedSpace.presheaf.germ
                ((Opens.map (a ≫ isoY.hom).base).obj ((Opens.map b.base).obj W)) y
                (by
                  show b.base ((a ≫ isoY.hom).base y) ∈ W
                  exact hW)
                ((((a ≫ isoY.hom) ≫ b).c.app (op W)) s0) =
              (ComplexAnalytic.analytification.obj TX).toLocallyRingedSpace.presheaf.germ
                ((Opens.map (πX ≫ P.immersion.toLRSHom).base).obj W) y _
                (((πX ≫ P.immersion.toLRSHom).c.app (op W)) s0)
              from germ_congr_c hψb W s0 y (by
                show b.base ((a ≫ isoY.hom).base y) ∈ W
                exact hW),
            show ((πX ≫ P.immersion.toLRSHom).c.app (op W)) s0 =
              (πX.c.app (op ((Opens.map P.immersion.toLRSHom.base).obj W)))
                ((P.immersion.toLRSHom.c.app (op W)) s0) from by
              erw [LocallyRingedSpace.comp_c_app]
              exact CategoryTheory.ConcreteCategory.comp_apply _ _ _,
            hs0]
          exact (congrArg _ (map_zero _)).trans (map_zero _)
  haveI : CategoryTheory.IsIso (AnalyticSpace.QuotientSpace.ι
      (ComplexAnalytic.analytification.obj TX).toLocallyRingedSpace
      (⊥ : Manifold.IdealSheaf
        (ComplexAnalytic.analytification.obj TX).toLocallyRingedSpace.𝒪)) :=
    AnalyticSpace.QuotientSpace.isIso_ι_of_stalkIdeal_eq_bot _ _
      (fun x => Manifold.IdealSheaf.stalkIdeal_bot x)
  let ehom : (ComplexAnalytic.analytification.obj TX).toLocallyRingedSpace ⟶
      Q.toLocallyRingedSpace :=
    (asIso (AnalyticSpace.QuotientSpace.ι
      (ComplexAnalytic.analytification.obj TX).toLocallyRingedSpace
      (⊥ : Manifold.IdealSheaf
        (ComplexAnalytic.analytification.obj TX).toLocallyRingedSpace.𝒪))).inv ≫
      AnalyticSpace.QuotientSpace.map (a ≫ isoY.hom) ⊥ Jan hcompat
  have hehom_j : ehom ≫ j = a ≫ isoY.hom := by
    have hid : (asIso (AnalyticSpace.QuotientSpace.ι
          (ComplexAnalytic.analytification.obj TX).toLocallyRingedSpace
          (⊥ : Manifold.IdealSheaf
            (ComplexAnalytic.analytification.obj TX).toLocallyRingedSpace.𝒪))).inv ≫
        AnalyticSpace.QuotientSpace.ι
          (ComplexAnalytic.analytification.obj TX).toLocallyRingedSpace
          (⊥ : Manifold.IdealSheaf
            (ComplexAnalytic.analytification.obj TX).toLocallyRingedSpace.𝒪) =
        𝟙 _ := CategoryTheory.IsIso.inv_hom_id _
    have hmap := AnalyticSpace.QuotientSpace.map_comp_ι (a ≫ isoY.hom) ⊥ Jan hcompat
    calc ehom ≫ j = (asIso (AnalyticSpace.QuotientSpace.ι
              (ComplexAnalytic.analytification.obj TX).toLocallyRingedSpace
              (⊥ : Manifold.IdealSheaf
                (ComplexAnalytic.analytification.obj TX).toLocallyRingedSpace.𝒪))).inv ≫
            (AnalyticSpace.QuotientSpace.map (a ≫ isoY.hom) ⊥ Jan hcompat ≫
              AnalyticSpace.QuotientSpace.ι B Jan) := by
          show ((asIso (AnalyticSpace.QuotientSpace.ι
                (ComplexAnalytic.analytification.obj TX).toLocallyRingedSpace
                (⊥ : Manifold.IdealSheaf
                  (ComplexAnalytic.analytification.obj TX).toLocallyRingedSpace.𝒪))).inv ≫
              AnalyticSpace.QuotientSpace.map (a ≫ isoY.hom) ⊥ Jan hcompat) ≫
              AnalyticSpace.QuotientSpace.ι B Jan = _
          rw [CategoryTheory.Category.assoc]
      _ = (asIso (AnalyticSpace.QuotientSpace.ι
              (ComplexAnalytic.analytification.obj TX).toLocallyRingedSpace
              (⊥ : Manifold.IdealSheaf
                (ComplexAnalytic.analytification.obj TX).toLocallyRingedSpace.𝒪))).inv ≫
            (AnalyticSpace.QuotientSpace.ι
              (ComplexAnalytic.analytification.obj TX).toLocallyRingedSpace
              (⊥ : Manifold.IdealSheaf
                (ComplexAnalytic.analytification.obj TX).toLocallyRingedSpace.𝒪) ≫
              (a ≫ isoY.hom)) :=
          congrArg _ hmap
      _ = a ≫ isoY.hom := by
          rw [← CategoryTheory.Category.assoc, hid, CategoryTheory.Category.id_comp]
  have hehom_c : ehom ≫ (j ≫ isoY.inv) = a := by
    rw [← CategoryTheory.Category.assoc, hehom_j, CategoryTheory.Category.assoc,
      Iso.hom_inv_id, CategoryTheory.Category.comp_id]
  have hcemb : Topology.IsClosedEmbedding (j ≫ isoY.inv).base := by
    have hjemb : Topology.IsClosedEmbedding j.base := by
      have h1 : Topology.IsClosedEmbedding
          ((AnalyticSpace.closedSubspaceι ambient Jan).1).base := by
        show Topology.IsClosedEmbedding
          (Subtype.val : AnalyticSpace.QuotientSpace.support ambient.toLocallyRingedSpace Jan →
            ambient.toTopCat)
        exact ⟨Topology.IsEmbedding.subtypeVal, by
          rw [Subtype.range_coe]
          exact Jan.isClosed_support⟩
      exact h1
    have hioemb : Topology.IsClosedEmbedding isoY.inv.base :=
      (TopCat.homeoOfIso (LocallyRingedSpace.forgetToTop.mapIso isoY).symm).isClosedEmbedding
    have hcomp : (j ≫ isoY.inv).base = isoY.inv.base ∘ j.base := rfl
    rw [hcomp]
    exact hioemb.comp hjemb
  have hinj_c : Function.Injective (j ≫ isoY.inv).base := hcemb.isEmbedding.injective
  have hrange : Set.range (j ≫ isoY.inv).base = Set.range a.base := by
    ext t
    constructor
    · rintro ⟨x, rfl⟩
      show (j ≫ isoY.inv).base x ∈
        Set.range (ComplexAnalytic.analytification.map I).toLRSHom.base
      rw [ComplexAnalytic.range_analytification_map_of_isClosedImmersion]
      show πY.base ((j ≫ isoY.inv).base x) ∈ Set.range P.immersion.base
      rw [← hpt_b x]
      by_contra hcon
      have htop : P.immersion.toLRSHom.pushforwardStalkIdeal (b.base (j.base x)) = ⊤ :=
        P.immersion.toLRSHom.pushforwardStalkIdeal_eq_top
          P.immersion.isClosedEmbedding.isClosed_range _ hcon
      have hJanTop : Jan.stalkIdeal (j.base x) = ⊤ := by
        rw [hJan, htop]
        exact Ideal.map_top (f := (b.stalkMap (j.base x)).hom)
      have hne : Jan.stalkIdeal (j.base x) ≠ ⊤ := x.2
      exact hne hJanTop
    · intro ht
      have hrange_a := ComplexAnalytic.range_analytification_map_of_isClosedImmersion I
      have ht2 : πY.base t ∈ Set.range P.immersion.base := by
        have hmem : t ∈ Set.range (ComplexAnalytic.analytification.map I).toLRSHom.base := ht
        rw [hrange_a] at hmem
        exact hmem
      obtain ⟨s, hs⟩ := ht2
      have hbz : b.base (isoY.hom.base t) ∈ Set.range P.immersion.base := by
        rw [← hpt_π t]
        exact ⟨s, hs⟩
      have hpush_ne : P.immersion.toLRSHom.pushforwardStalkIdeal
          (b.base (isoY.hom.base t)) ≠ ⊤ := by
        obtain ⟨s, hs⟩ := hbz
        intro htop
        have h1mem : (1 : _) ∈ P.immersion.toLRSHom.pushforwardStalkIdeal
            (b.base (isoY.hom.base t)) := by
          rw [htop]
          simp
        have h1mem' : (1 : (ProjectiveSpace (Fin (P.ambientDimension + 1))
              (Spec (CommRingCat.of ℂ))).presheaf.stalk (P.immersion.base s)) ∈
            P.immersion.toLRSHom.pushforwardStalkIdeal (P.immersion.base s) := by
          rw [hs]
          exact h1mem
        erw [P.immersion.toLRSHom.pushforwardStalkIdeal_eq_ker
          P.immersion.isClosedEmbedding.isInducing s, RingHom.mem_ker, map_one] at h1mem'
        exact one_ne_zero h1mem'
      have hzsupp : isoY.hom.base t ∈ Jan.support := by
        show Jan.stalkIdeal (isoY.hom.base t) ≠ ⊤
        intro htop
        haveI : IsLocalRing (ambient.𝒪.presheaf.stalk (isoY.hom.base t)) :=
          inferInstanceAs (IsLocalRing (B.presheaf.stalk (isoY.hom.base t)))
        have hle : Jan.stalkIdeal (isoY.hom.base t) ≤
            IsLocalRing.maximalIdeal (B.presheaf.stalk (isoY.hom.base t)) := by
          rw [hJan]
          apply Ideal.map_le_iff_le_comap.mpr
          intro ρ hρ
          have hρmax : ρ ∈ IsLocalRing.maximalIdeal
              ((ProjectiveSpace (Fin (P.ambientDimension + 1))
                (Spec (CommRingCat.of ℂ))).presheaf.stalk (b.base (isoY.hom.base t))) := by
            rw [IsLocalRing.mem_maximalIdeal]
            intro hunit
            exact hpush_ne (Ideal.eq_top_of_isUnit_mem _ hρ hunit)
          apply Ideal.mem_comap.mpr
          apply (IsLocalRing.mem_maximalIdeal _).mpr
          intro hunit
          exact ((IsLocalRing.mem_maximalIdeal _).mp hρmax)
            ((b.prop (isoY.hom.base t)).map_nonunit _ hunit)
        have h1mem : (1 : _) ∈ Jan.stalkIdeal (isoY.hom.base t) := by
          rw [htop]
          simp
        have hle1 := hle h1mem
        exact ((IsLocalRing.mem_maximalIdeal (1 : B.presheaf.stalk (isoY.hom.base t))).mp hle1) isUnit_one
      refine ⟨(⟨isoY.hom.base t, hzsupp⟩ :
        AnalyticSpace.QuotientSpace.support B Jan), ?_⟩
      show (j ≫ isoY.inv).base ⟨isoY.hom.base t, hzsupp⟩ = t
      exact congrFun (congrArg (fun f => f.base) isoY.hom_inv_id) t
  have hsurj_c : ∀ x : Q.toLocallyRingedSpace.toTopCat,
      Function.Surjective ((j ≫ isoY.inv).stalkMap x).hom := by
    intro x
    have h1 : Function.Surjective (j.stalkMap x).hom :=
      AnalyticSpace.QuotientSpace.stalkMap_surjective B Jan ⟨j.base x, x.2⟩
    have h2 : Function.Surjective (isoY.inv.stalkMap (j.base x)).hom :=
      fun τ => hsurj_isoInv (j.base x) τ
    intro σ
    obtain ⟨τ, hτ⟩ := h1 σ
    obtain ⟨ρ, hρ⟩ := h2 τ
    refine ⟨ρ, ?_⟩
    show ((j ≫ isoY.inv).stalkMap x) ρ = σ
    rw [LocallyRingedSpace.stalkMap_comp]
    show (j.stalkMap x) ((isoY.inv.stalkMap (j.base x)) ρ) = σ
    rw [show (isoY.inv.stalkMap (j.base x)) ρ = τ from hρ,
      show (j.stalkMap x) τ = σ from hτ]
  have hstalk_e : ∀ y : (ComplexAnalytic.analytification.obj TX).toLocallyRingedSpace.toTopCat,
      Function.Bijective (ehom.stalkMap y).hom := by
    intro y
    set x := ehom.base y with hxdef
    have hcomp_pt : a.base y = (j ≫ isoY.inv).base x :=
      (congrFun (congrArg (fun f => f.base) hehom_c) y).symm
    set θ := TopCat.Presheaf.stalkCongr
      (ComplexAnalytic.analytification.obj TY).toLocallyRingedSpace.presheaf
      (show Inseparable (a.base y) ((j ≫ isoY.inv).base x) from
        hcomp_pt ▸ Inseparable.refl _) with hθdef
    have hθξ : ∀ ξ, θ.hom (θ.inv ξ) = ξ := by
      intro ξ
      have hcong := CategoryTheory.ConcreteCategory.congr_hom θ.inv_hom_id ξ
      exact hcong
    have hae : ∀ τ : (ComplexAnalytic.analytification.obj TY).toLocallyRingedSpace.presheaf.stalk
          (a.base y),
        (ehom.stalkMap y).hom (((j ≫ isoY.inv).stalkMap x).hom (θ.hom τ)) =
          (a.stalkMap y).hom τ := by
      intro τ
      obtain ⟨W, hW, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq _ τ
      show (ehom.stalkMap y) (((j ≫ isoY.inv).stalkMap x) (θ.hom
          ((ComplexAnalytic.analytification.obj TY).toLocallyRingedSpace.presheaf.germ W
            (a.base y) hW s))) =
        (a.stalkMap y)
          ((ComplexAnalytic.analytification.obj TY).toLocallyRingedSpace.presheaf.germ W
            (a.base y) hW s)
      erw [TopCat.Presheaf.stalkCongr_hom_germ _ _ _ _ (by rw [← hcomp_pt]; exact hW) _,
        LocallyRingedSpace.stalkMap_germ_apply,
        LocallyRingedSpace.stalkMap_germ_apply, LocallyRingedSpace.stalkMap_germ_apply]
      rw [show ((ehom.c.app (op ((Opens.map (j ≫ isoY.inv).base).obj W)))
            (((j ≫ isoY.inv).c.app (op W)) s)) =
          ((ehom ≫ (j ≫ isoY.inv)).c.app (op W)) s from by
          rw [LocallyRingedSpace.comp_c_app]; exact CategoryTheory.ConcreteCategory.comp_apply _ _ _]
      exact germ_congr_c hehom_c W s y (show (ehom ≫ (j ≫ isoY.inv)).base y ∈ W from
        (congrFun (congrArg (fun f => f.base) hehom_c) y) ▸ hW)
    constructor
    · intro σ1 σ2 hσ
      obtain ⟨ξ1, hξ1⟩ := hsurj_c x σ1
      obtain ⟨ξ2, hξ2⟩ := hsurj_c x σ2
      have e1 : (ehom.stalkMap y).hom σ1 = (a.stalkMap y).hom (θ.inv ξ1) := by
        rw [← hξ1]
        nth_rewrite 1 [← hθξ ξ1]
        exact hae _
      have e2 : (ehom.stalkMap y).hom σ2 = (a.stalkMap y).hom (θ.inv ξ2) := by
        rw [← hξ2]
        nth_rewrite 1 [← hθξ ξ2]
        exact hae _
      have hτeq : (a.stalkMap y).hom (θ.inv ξ1) = (a.stalkMap y).hom (θ.inv ξ2) := by
        rw [← e1, ← e2]
        exact hσ
      have hkerτ : θ.inv ξ1 - θ.inv ξ2 ∈ RingHom.ker (a.stalkMap y).hom := by
        rw [RingHom.mem_ker, map_sub, hτeq, sub_self]
      have hmem : θ.hom (θ.inv ξ1 - θ.inv ξ2) ∈
          RingHom.ker ((j ≫ isoY.inv).stalkMap x).hom := by
        erw [← hsame x y hcomp_pt]
        exact Ideal.mem_map_of_mem _ hkerτ
      rw [map_sub, hθξ, hθξ] at hmem
      have hξeq : ((j ≫ isoY.inv).stalkMap x).hom ξ1 =
          ((j ≫ isoY.inv).stalkMap x).hom ξ2 := by
        have h0 := RingHom.mem_ker.mp hmem
        rw [map_sub, sub_eq_zero] at h0
        exact h0
      rw [hξ1, hξ2] at hξeq
      exact hξeq
    · intro σ
      obtain ⟨τ, hτ⟩ := ComplexAnalytic.surjective_stalkMap_analytification_map I y σ
      refine ⟨((j ≫ isoY.inv).stalkMap x).hom (θ.hom τ), ?_⟩
      rw [hae τ]
      exact hτ
  have hemb : Topology.IsOpenEmbedding ehom.base := by
    have hsurj_e : Function.Surjective ehom.base := by
      intro x
      obtain ⟨y, hy⟩ : (j ≫ isoY.inv).base x ∈ Set.range a.base := hrange ▸ ⟨x, rfl⟩
      refine ⟨y, hinj_c ?_⟩
      have h1 : (j ≫ isoY.inv).base (ehom.base y) = a.base y :=
        congrFun (congrArg (fun f => f.base) hehom_c) y
      rw [h1]
      exact hy
    have hinj_e : Function.Injective ehom.base := by
      intro y1 y2 hy
      have h1 : a.base y1 = a.base y2 := by
        have e1 : (j ≫ isoY.inv).base (ehom.base y1) = a.base y1 :=
          congrFun (congrArg (fun f => f.base) hehom_c) y1
        have e2 : (j ≫ isoY.inv).base (ehom.base y2) = a.base y2 :=
          congrFun (congrArg (fun f => f.base) hehom_c) y2
        rw [← e1, ← e2, hy]
      exact (ComplexAnalytic.isClosedEmbedding_analytification_map I).isEmbedding.injective h1
    have hind_e : Topology.IsInducing ehom.base := by
      have h1 : Topology.IsInducing a.base :=
        (ComplexAnalytic.isClosedEmbedding_analytification_map I).isInducing
      have h2 : Topology.IsInducing (j ≫ isoY.inv).base := hcemb.isInducing
      constructor
      rw [h1.eq_induced, h2.eq_induced, induced_compose]
      have hfun : (j ≫ isoY.inv).base ∘ ehom.base = a.base := by
        funext y
        exact congrFun (congrArg (fun f => f.base) hehom_c) y
      rw [hfun]
    exact ⟨⟨hind_e, hinj_e⟩, by rw [Set.range_eq_univ.mpr hsurj_e]; exact isOpen_univ⟩
  have hstalkIso : ∀ y : (ComplexAnalytic.analytification.obj TX).toLocallyRingedSpace.toTopCat,
      CategoryTheory.IsIso (ehom.stalkMap y) :=
    fun y => (CategoryTheory.ConcreteCategory.isIso_iff_bijective _).2 (hstalk_e y)
  haveI : LocallyRingedSpace.IsOpenImmersion ehom :=
    LocallyRingedSpace.IsOpenImmersion.of_stalk_iso ehom hemb
  have hsurj_e : Function.Surjective ehom.base := by
    intro x
    obtain ⟨y, hy⟩ : (j ≫ isoY.inv).base x ∈ Set.range a.base := hrange ▸ ⟨x, rfl⟩
    refine ⟨y, hinj_c ?_⟩
    have h1 : (j ≫ isoY.inv).base (ehom.base y) = a.base y :=
      congrFun (congrArg (fun f => f.base) hehom_c) y
    rw [h1]
    exact hy
  let e : (ComplexAnalytic.analytification.obj TX).toLocallyRingedSpace ≅
      Q.toLocallyRingedSpace :=
    LocallyRingedSpace.IsOpenImmersion.isoOfRangeEq ehom (𝟙 Q.toLocallyRingedSpace) (by
      rw [Set.range_eq_univ.mpr hsurj_e]
      exact (Set.range_eq_univ.mpr (fun x => ⟨x, rfl⟩)).symm)
  have he_hom : e.hom = ehom := by
    have hfac := LocallyRingedSpace.IsOpenImmersion.isoOfRangeEq_hom_fac ehom
      (𝟙 Q.toLocallyRingedSpace) (by
        rw [Set.range_eq_univ.mpr hsurj_e]
        exact (Set.range_eq_univ.mpr (fun x => ⟨x, rfl⟩)).symm)
    simpa using hfac
  haveI : CategoryTheory.Mono P.immersion.toLRSHom := by
    constructor
    intro W φ₁ φ₂ hφ
    have hbase : φ₁.base = φ₂.base := by
      apply CategoryTheory.ConcreteCategory.hom_ext
      intro t
      apply P.immersion.isClosedEmbedding.injective
      exact congrFun (congrArg (fun f => f.base) hφ) t
    refine LocallyRingedSpace.hom_stalk_ext φ₁ φ₂ hbase (fun t => ?_)
    ext σ
    obtain ⟨W', hW', s0, rfl⟩ := TopCat.Presheaf.exists_germ_eq _ σ
    rw [CategoryTheory.ConcreteCategory.comp_apply,
      TopCat.Presheaf.stalkCongr_hom_germ _ _ _ _
        (show φ₂.base t ∈ W' from
          (CategoryTheory.ConcreteCategory.congr_hom hbase t) ▸ hW') _,
      LocallyRingedSpace.stalkMap_germ_apply, LocallyRingedSpace.stalkMap_germ_apply]
    have hmem : φ₁.base t ∈ W' := hW'
    obtain ⟨V₀, hV₀aff, hbV₀, hV₀le⟩ :=
      (Scheme.isBasis_affineOpens X).exists_subset_of_mem_open hmem W'.2
    obtain ⟨V, hVaff, hVeq⟩ := hV₀aff
    subst hVeq
    have hVW' : V ≤ W' := fun pt hpt => hV₀le hpt
    have hind : Topology.IsInducing P.immersion.base :=
      P.immersion.isClosedEmbedding.isInducing
    have hVopen2 : @IsOpen _ (TopologicalSpace.induced ⇑P.immersion.base inferInstance)
        (V : Set X) := hind.eq_induced ▸ V.isOpen
    obtain ⟨U₁, hU₁open, hU₁eq⟩ := isOpen_induced_iff.mp hVopen2
    set U₁o : (ProjectiveSpace (Fin (P.ambientDimension + 1))
      (Spec (CommRingCat.of ℂ))).Opens := ⟨U₁, hU₁open⟩ with hU₁odef
    have hmemU₁ : P.immersion.base (φ₁.base t) ∈ U₁o := by
      show φ₁.base t ∈ P.immersion.base ⁻¹' U₁
      rw [hU₁eq]
      exact hbV₀
    obtain ⟨U₀', hU₀'aff, hmem₀, hle₀⟩ :=
      (Scheme.isBasis_affineOpens (ProjectiveSpace (Fin (P.ambientDimension + 1))
        (Spec (CommRingCat.of ℂ)))).exists_subset_of_mem_open hmemU₁ U₁o.2
    obtain ⟨U₀, hU₀aff, hU₀eq⟩ := hU₀'aff
    subst hU₀eq
    have hVU₁' : (Opens.map P.immersion.base).obj U₀ ≤ V := by
      intro pt hpt
      show pt ∈ V
      have hpt1 : P.immersion.base pt ∈ U₁ := hle₀ hpt
      have hpt2 : pt ∈ P.immersion.base ⁻¹' U₁ := hpt1
      rwa [hU₁eq] at hpt2
    have hle2 : (Opens.map P.immersion.base).obj U₀ ≤ W' :=
      fun pt hpt => hVW' (hVU₁' hpt)
    set s1 : X.presheaf.obj (op V) := (X.presheaf.map (homOfLE hVW').op).hom s0 with hs1def
    obtain ⟨s2, hs2⟩ := P.immersion.app_surjective U₀ hU₀aff
      ((X.presheaf.map (homOfLE hle2).op).hom s0)
    have hs1res2 : (X.presheaf.map (homOfLE hVU₁').op).hom s1 =
        (P.immersion.toLRSHom.c.app (op U₀)) s2 := by
      have hmc := CategoryTheory.ConcreteCategory.congr_hom
        (X.presheaf.map_comp (homOfLE hVW').op (homOfLE hVU₁').op) s0
      simp only [CategoryTheory.ConcreteCategory.comp_apply] at hmc
      calc (X.presheaf.map (homOfLE hVU₁').op).hom s1
          = (X.presheaf.map (homOfLE hle2).op).hom s0 := by
            rw [hs1def]
            exact hmc.symm
        _ = (P.immersion.toLRSHom.c.app (op U₀)) s2 := hs2.symm
    have hgerm12 : X.presheaf.germ V (φ₁.base t) hbV₀ s1 =
        X.presheaf.germ ((Opens.map P.immersion.base).obj U₀) (φ₁.base t) (hmem₀)
          ((P.immersion.toLRSHom.c.app (op U₀)) s2) := by
      rw [← hs1res2]
      exact (TopCat.Presheaf.germ_res_apply _ (homOfLE hVU₁') (φ₁.base t) hmem₀ s1).symm
    have step1 : W.presheaf.germ ((Opens.map φ₁.base).obj W') t hW'
          ((φ₁.c.app (op W')) s0) =
        W.presheaf.germ ((Opens.map φ₁.base).obj V) t hbV₀
          ((φ₁.c.app (op V)) s1) := by
      have hnat := CategoryTheory.ConcreteCategory.congr_hom
        (φ₁.c.naturality (homOfLE hVW').op) s0
      simp only [CategoryTheory.ConcreteCategory.comp_apply] at hnat
      have hnat' : (W.presheaf.map
            (homOfLE (fun pt hpt => hVW' hpt)).op) ((φ₁.c.app (op W')) s0) =
          (φ₁.c.app (op V)) ((X.presheaf.map (homOfLE hVW').op) s0) := hnat.symm
      rw [← TopCat.Presheaf.germ_res_apply _ (homOfLE (show (Opens.map φ₁.base).obj V ≤ (Opens.map φ₁.base).obj W' from
          fun pt hpt => hVW' hpt)) t hbV₀
        ((φ₁.c.app (op W')) s0), hnat']
    have step2 : W.presheaf.germ ((Opens.map φ₂.base).obj W') t
          (by
            show φ₂.base t ∈ W'
            rw [← CategoryTheory.ConcreteCategory.congr_hom hbase t]
            exact hW') ((φ₂.c.app (op W')) s0) =
        W.presheaf.germ ((Opens.map φ₂.base).obj V) t
          (by
            show φ₂.base t ∈ V
            rw [← CategoryTheory.ConcreteCategory.congr_hom hbase t]
            exact hbV₀)
          ((φ₂.c.app (op V)) s1) := by
      have hnat := CategoryTheory.ConcreteCategory.congr_hom
        (φ₂.c.naturality (homOfLE hVW').op) s0
      simp only [CategoryTheory.ConcreteCategory.comp_apply] at hnat
      have hnat' : (W.presheaf.map
            (homOfLE (fun pt hpt => hVW' hpt)).op) ((φ₂.c.app (op W')) s0) =
          (φ₂.c.app (op V)) ((X.presheaf.map (homOfLE hVW').op) s0) := hnat.symm
      rw [← TopCat.Presheaf.germ_res_apply _ (homOfLE (show (Opens.map φ₂.base).obj V ≤ (Opens.map φ₂.base).obj W' from
          fun pt hpt => hVW' hpt)) t
        ((by
            show φ₂.base t ∈ V
            erw [show φ₂.base t = φ₁.base t from
              (CategoryTheory.ConcreteCategory.congr_hom hbase t).symm]
            exact hbV₀)) ((φ₂.c.app (op W')) s0), hnat']
    have hmid1 : W.presheaf.germ ((Opens.map φ₁.base).obj V) t hbV₀
          ((φ₁.c.app (op V)) s1) =
        W.presheaf.germ
          ((Opens.map (φ₁ ≫ P.immersion.toLRSHom).base).obj U₀) t
          (by show P.immersion.base (φ₁.base t) ∈ U₀; exact hmem₀)
          (((φ₁ ≫ P.immersion.toLRSHom).c.app (op U₀)) s2) := by
      have hst1 : (φ₁.stalkMap t) (X.presheaf.germ V (φ₁.base t) hbV₀ s1) =
          W.presheaf.germ ((Opens.map φ₁.base).obj V) t hbV₀ ((φ₁.c.app (op V)) s1) :=
        LocallyRingedSpace.stalkMap_germ_apply φ₁ V t hbV₀ s1
      have hst2 : (φ₁.stalkMap t)
            (X.presheaf.germ ((Opens.map P.immersion.base).obj U₀) (φ₁.base t) hmem₀
              ((P.immersion.toLRSHom.c.app (op U₀)) s2)) =
          W.presheaf.germ
            ((Opens.map φ₁.base).obj ((Opens.map P.immersion.base).obj U₀)) t
            (by
              show P.immersion.base (φ₁.base t) ∈ U₀
              exact hmem₀)
            ((φ₁.c.app (op ((Opens.map P.immersion.base).obj U₀)))
              ((P.immersion.toLRSHom.c.app (op U₀)) s2)) :=
        LocallyRingedSpace.stalkMap_germ_apply φ₁ _ t _ _
      calc W.presheaf.germ ((Opens.map φ₁.base).obj V) t hbV₀ ((φ₁.c.app (op V)) s1)
          = (φ₁.stalkMap t) (X.presheaf.germ V (φ₁.base t) hbV₀ s1) := hst1.symm
        _ = (φ₁.stalkMap t)
              (X.presheaf.germ ((Opens.map P.immersion.base).obj U₀) (φ₁.base t) hmem₀
                ((P.immersion.toLRSHom.c.app (op U₀)) s2)) := congrArg _ hgerm12
        _ = W.presheaf.germ
              ((Opens.map φ₁.base).obj ((Opens.map P.immersion.base).obj U₀)) t
              (by
                show P.immersion.base (φ₁.base t) ∈ U₀
                exact hmem₀)
              ((φ₁.c.app (op ((Opens.map P.immersion.base).obj U₀)))
                ((P.immersion.toLRSHom.c.app (op U₀)) s2)) := hst2
        _ = W.presheaf.germ
              ((Opens.map (φ₁ ≫ P.immersion.toLRSHom).base).obj U₀) t
              (by show P.immersion.base (φ₁.base t) ∈ U₀; exact hmem₀)
              (((φ₁ ≫ P.immersion.toLRSHom).c.app (op U₀)) s2) := by
            rw [show ((φ₁ ≫ P.immersion.toLRSHom).c.app (op U₀)) s2 =
                (φ₁.c.app (op ((Opens.map P.immersion.base).obj U₀)))
                  ((P.immersion.toLRSHom.c.app (op U₀)) s2) from by
                rw [LocallyRingedSpace.comp_c_app]
                exact CategoryTheory.ConcreteCategory.comp_apply _ _ _]; rfl
    have hmid2 : W.presheaf.germ
          ((Opens.map (φ₂ ≫ P.immersion.toLRSHom).base).obj U₀) t
          (by
            show P.immersion.base (φ₂.base t) ∈ U₀
            rw [← CategoryTheory.ConcreteCategory.congr_hom hbase t]
            exact hmem₀)
          (((φ₂ ≫ P.immersion.toLRSHom).c.app (op U₀)) s2) =
        W.presheaf.germ ((Opens.map φ₂.base).obj V) t
          (by rw [← hbase]; exact hbV₀) ((φ₂.c.app (op V)) s1) := by
      have hcomp : ((φ₂ ≫ P.immersion.toLRSHom).c.app (op U₀)) s2 =
          (φ₂.c.app (op ((Opens.map P.immersion.base).obj U₀)))
            ((P.immersion.toLRSHom.c.app (op U₀)) s2) := by
        rw [LocallyRingedSpace.comp_c_app]; exact CategoryTheory.ConcreteCategory.comp_apply _ _ _
      rw [hcomp]
      have hst : (φ₂.stalkMap t)
            (X.presheaf.germ ((Opens.map P.immersion.base).obj U₀) (φ₂.base t)
              (show P.immersion.base (φ₂.base t) ∈ U₀ from by
                rw [← hbase]; exact hmem₀)
              ((P.immersion.toLRSHom.c.app (op U₀)) s2)) =
          W.presheaf.germ
            ((Opens.map φ₂.base).obj ((Opens.map P.immersion.base).obj U₀)) t _
            ((φ₂.c.app (op ((Opens.map P.immersion.base).obj U₀)))
              ((P.immersion.toLRSHom.c.app (op U₀)) s2)) :=
        LocallyRingedSpace.stalkMap_germ_apply φ₂ _ t _ _
      erw [← hst]
      have hcong : (TopCat.Presheaf.stalkCongr X.presheaf
            (show Inseparable (φ₁.base t) (φ₂.base t) from
              (CategoryTheory.ConcreteCategory.congr_hom hbase t) ▸ Inseparable.refl _)).hom
            (X.presheaf.germ ((Opens.map P.immersion.base).obj U₀) (φ₁.base t)
              (hmem₀) ((P.immersion.toLRSHom.c.app (op U₀)) s2)) =
          X.presheaf.germ ((Opens.map P.immersion.base).obj U₀) (φ₂.base t)
            (show P.immersion.base (φ₂.base t) ∈ U₀ from by rw [← hbase]; exact hmem₀)
            ((P.immersion.toLRSHom.c.app (op U₀)) s2) :=
        TopCat.Presheaf.stalkCongr_hom_germ X.presheaf _ _ _ _ _
      erw [← hcong, ← hgerm12,
        TopCat.Presheaf.stalkCongr_hom_germ _ _ _ _
          (by
            show φ₂.base t ∈ V
            erw [show φ₂.base t = φ₁.base t from
              (CategoryTheory.ConcreteCategory.congr_hom hbase t).symm]
            exact hbV₀) _]
      exact LocallyRingedSpace.stalkMap_germ_apply φ₂ V t _ s1
    have hmid : W.presheaf.germ
          ((Opens.map (φ₁ ≫ P.immersion.toLRSHom).base).obj U₀) t
          (by show P.immersion.base (φ₁.base t) ∈ U₀; exact hmem₀)
          (((φ₁ ≫ P.immersion.toLRSHom).c.app (op U₀)) s2) =
        W.presheaf.germ
          ((Opens.map (φ₂ ≫ P.immersion.toLRSHom).base).obj U₀) t
          (by
            show P.immersion.base (φ₂.base t) ∈ U₀
            rw [← CategoryTheory.ConcreteCategory.congr_hom hbase t]
            exact hmem₀)
          (((φ₂ ≫ P.immersion.toLRSHom).c.app (op U₀)) s2) :=
      germ_congr_c hφ U₀ s2 t (by show P.immersion.base (φ₁.base t) ∈ U₀; exact hmem₀)
    exact step1.trans (hmid1.trans (hmid.trans (hmid2.trans step2.symm)))
  refine ⟨e, ?_⟩
  rw [he_hom]
  apply (CategoryTheory.cancel_mono P.immersion.toLRSHom).mp
  rw [CategoryTheory.Category.assoc, hdesc, ← CategoryTheory.Category.assoc, hehom_j,
    CategoryTheory.Category.assoc, hisoYcomp]
  exact hnat

end HodgeAtoms

end
