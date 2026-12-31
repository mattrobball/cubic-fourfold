module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.coherent_dolbeault_comparison.scheme_lft_of_over_complex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.gaga_global_sections.complex_point_evaluation_hom
public import Oka.Analytification.GAGA.SheafAnalytification
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.SmoothCoordinates
import Oka.Analytification.PresentationStalk
import Oka.Analytification.GAGA.ClosedImmersion
import Oka.Analytification.GAGA.OpenImmersion
import Oka.Analytification.PresentationFlatness
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.holomorphic_form_algebraic.smooth_analytification_modules_on_complex_points.holomorphic_stalk_surjective_from_etale_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.holomorphic_form_algebraic.smooth_analytification_modules_on_complex_points.psi_local_biholomorphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.holomorphic_form_algebraic.smooth_analytification_modules_on_complex_points.comparison_stalk_bijective_from_psi_and_chart
import TauCeti.Analysis.Analytic.MultiIndex.CoordinateDivision
import TauCeti.Analysis.Analytic.Inverse
import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.Restrict
import Oka.Analytification.GAGA.CohomologyComparisonLinear

public section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open scoped NNReal ENNReal Topology

attribute [local instance] overSpecAlgebra

namespace HodgeAtoms

/-- Stalk map of `isoSpec.inv` sends a germ of a global section to `toStalk`. -/
private theorem isoSpec_inv_stalkMap_germ_eq_toStalk
    {X : Scheme.{0}} [IsAffine X] (x : Spec Γ(X, ⊤)) (s : Γ(X, ⊤)) :
    (X.isoSpec.inv.toLRSHom).stalkMap x
        (X.presheaf.germ ⊤ (X.isoSpec.inv.base x) trivial s)
      = StructureSheaf.toStalk (↑Γ(X, ⊤)) x s := by
  refine Eq.trans (LocallyRingedSpace.stalkMap_germ_apply
      (f := X.isoSpec.inv.toLRSHom) (U := ⊤) (x := x) (hx := trivial) s) ?_
  -- `c.app ⊤` is `appTop`; that equals `ΓSpecIso.inv`; germ of that is `toStalk`.
  change (Spec Γ(X, ⊤)).presheaf.germ ⊤ x trivial (X.isoSpec.inv.appTop s) = _
  rw [Scheme.isoSpec_inv_appTop]
  rfl

/-- Peel a three-fold stalk map on a global germ into successive stalk maps. -/
private theorem stalkMap_comp_comp_germ_top
    {A B C D : LocallyRingedSpace.{0}}
    (f : A ⟶ B) (g : B ⟶ C) (h : C ⟶ D) (a : A) (s : D.presheaf.obj (op ⊤)) :
    (f ≫ g ≫ h).stalkMap a (D.presheaf.germ ⊤ ((f ≫ g ≫ h).base a) trivial s)
      = f.stalkMap a
          (g.stalkMap (f.base a)
            (h.stalkMap (g.base (f.base a))
              (D.presheaf.germ ⊤ (h.base (g.base (f.base a))) trivial s))) := by
  have h1 := ConcreteCategory.congr_hom
    (LocallyRingedSpace.stalkMap_comp (f ≫ g) h a)
    (D.presheaf.germ ⊤ ((f ≫ g ≫ h).base a) trivial s)
  refine h1.trans ?_
  have h2 := ConcreteCategory.congr_hom
    (LocallyRingedSpace.stalkMap_comp f g a)
    (h.stalkMap ((f ≫ g).base a)
      (D.presheaf.germ ⊤ ((f ≫ g ≫ h).base a) trivial s))
  -- Bases of composites are definitional; keep endpoints named to avoid unify blow-up.
  change (f ≫ g).stalkMap a
      (h.stalkMap (g.base (f.base a))
        (D.presheaf.germ ⊤ (h.base (g.base (f.base a))) trivial s)) = _
  exact h2

/-- The stalk homomorphism of the comparison over the algebraic scheme is bijective. -/
@[blueprint "smooth_complex_point_comparison_stalk_bijective"]
theorem smoothComplexPointComparisonStalkBijective
    (Y : Over (Spec (CommRingCat.of ℂ))) (m : ℕ) [SmoothOfRelativeDimension m Y.hom]
    (hLFT : LocallyOfFiniteType Y.hom) :
    let T := schemeLFTOfOverComplex Y hLFT
    ∀ (e : (ComplexAnalytic.analytification.obj T).toLocallyRingedSpace.toTopCat ≃ₜ ComplexPoint Y),
      ∀ (q : complexPointLocallyRingedSpace Y m ⟶
          (ComplexAnalytic.analytification.obj T).toLocallyRingedSpace),
        q.base = (TopCat.isoOfHomeo e).inv →
        q ≫ ComplexAnalytic.analytificationπLRS T = complexPointEvaluationHom Y m →
        ∀ z : complexPointLocallyRingedSpace Y m, Function.Bijective (q.stalkMap z).hom := by
  dsimp only
  intro e q hqbase hcomp z
  classical
  -- The underlying complex point and its scheme point.
  let zC : ComplexPoint Y := z
  let y : Y.left := zC.underlying
  -- Step A: a standard smooth affine chart at `y`, with a submersive presentation.
  obtain ⟨V, hVaff, hyV, hVstd⟩ :=
    SmoothOfRelativeDimension.exists_affine_isStandardSmoothOfRelativeDimension Y.hom
      (d := m) (x := y)
  haveI hStd : Algebra.IsStandardSmoothOfRelativeDimension m ℂ Γ(Y.left, V) :=
    (RingHom.isStandardSmoothOfRelativeDimension_algebraMap (n := m) (R := ℂ)
      (S := Γ(Y.left, V))).mp
      (algebraMap_isStandardSmoothOfRelativeDimension Y hVstd)
  obtain ⟨ι, σ, hσfin, hιfin, P, hPdim⟩ :=
    Algebra.IsStandardSmoothOfRelativeDimension.out (n := m) (R := ℂ) (S := Γ(Y.left, V))
  haveI := hιfin
  haveI := hσfin
  haveI : Fintype ι := Fintype.ofFinite ι
  haveI : Fintype σ := Fintype.ofFinite σ
  set n := Fintype.card ι with hn
  set k := Fintype.card σ with hk
  set eι : ULift.{0} (Fin n) ≃ ι :=
    Equiv.ulift.trans (Fintype.equivFinOfCardEq rfl).symm with heι
  set eσ : Fin k ≃ σ := (Fintype.equivFinOfCardEq rfl).symm with heσ
  set P' := P.reindex eι eσ with hP'def
  have hP'dim : P'.dimension = m :=
    (Algebra.Presentation.dimension_reindex P.toPresentation eι eσ).trans hPdim
  have hkn : k ≤ n := by
    have h := P.card_relations_le_card_vars_of_isFinite
    simp only [Nat.card_eq_fintype_card] at h
    exact h
  have hdim : n = m + k := by
    have hd : P'.dimension = n - k := by
      simp [Algebra.Presentation.dimension, Nat.card_eq_fintype_card]
    omega
  -- Evaluation at `z` as a ring homomorphism on `V`, and the point `a'` in `ℂ^n`.
  let evV : Γ(Y.left, V) →+* ℂ :=
    ((Y.left.presheaf.germ V y hyV) ≫ zC.stalkHom).hom
  have hevV : ∀ s : Γ(Y.left, V), evV s = Point.evaluate V s zC := by
    intro s
    rw [Point.evaluate, dite_eq_left (show Point.underlying zC ∈ V from hyV)]
    rfl
  have hevAlg : ∀ c : ℂ, evV (algebraMap ℂ Γ(Y.left, V) c) = c := by
    intro c
    have happ : algebraMap ℂ Γ(Y.left, V) c
        = Y.left.presheaf.map (homOfLE (by simp : V ≤ Y.hom ⁻¹ᵁ ⊤)).op
            ((Y.hom.app ⊤).hom ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv c)) := rfl
    let fY : Y ⟶ Over.mk (𝟙 (Spec (CommRingCat.of ℂ))) :=
      Over.homMk Y.hom (by simp)
    have hmap : Point.map fY zC = 𝟙 (Over.mk (𝟙 (Spec (CommRingCat.of ℂ)))) :=
      Comma.hom_ext _ _ (Over.w zC) (Subsingleton.elim _ _)
    rw [hevV, happ, ← Point.evaluate_res (by simp : V ≤ Y.hom ⁻¹ᵁ ⊤)
      ((Y.hom.app ⊤).hom ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv c)) zC hyV]
    calc Point.evaluate (Y.hom ⁻¹ᵁ ⊤)
          ((Y.hom.app ⊤).hom ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv c)) zC
        = Point.evaluate ⊤ ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv c)
            (Point.map fY zC) := by
          refine Eq.trans ?_ (Point.evaluate_map fY ⊤
            ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv c) zC).symm
          congr
      _ = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
            ((Over.Hom.left (𝟙 (Over.mk (𝟙 (Spec (CommRingCat.of ℂ)))))).appTop
              ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv c)) := by
          rw [hmap]
          exact ComplexPoint.evaluate_top_eq_appTop _ _
      _ = c := by
          simp [AlgebraicGeometry.Scheme.Hom.id_appTop]
  set a' : ULift.{0} (Fin n) → ℂ := fun i => evV (P'.val i) with ha'def
  have heval : ∀ p : MvPolynomial (ULift.{0} (Fin n)) ℂ,
      evV (MvPolynomial.aeval P'.val p) = MvPolynomial.eval a' p := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c =>
      simp only [MvPolynomial.aeval_C, MvPolynomial.eval_C]
      exact hevAlg c
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p i hp => simp [map_mul, hp, ha'def]
  have hrel : ∀ j, MvPolynomial.eval a' (P'.relation j) = 0 := by
    intro j
    rw [← heval]
    simp [P'.aeval_val_relation j]
  have hdet : (Matrix.of fun i j =>
      MvPolynomial.eval a' (MvPolynomial.pderiv (P'.map i) (P'.relation j))).det ≠ 0 := by
    have hunit : IsUnit (evV P'.jacobian) := P'.jacobian_isUnit.map evV
    have hne : evV P'.jacobian ≠ 0 := isUnit_iff_ne_zero.mp hunit
    rw [P'.jacobian_eq_jacobiMatrix_det] at hne
    have hmap : evV (algebraMap P'.Ring Γ(Y.left, V) P'.jacobiMatrix.det)
        = (Matrix.of fun i j =>
            MvPolynomial.eval a' (MvPolynomial.pderiv (P'.map i) (P'.relation j))).det := by
      have hF : evV (algebraMap P'.Ring Γ(Y.left, V) P'.jacobiMatrix.det)
          = (evV.comp (MvPolynomial.aeval P'.val).toRingHom) P'.jacobiMatrix.det := by
        rw [P'.algebraMap_eq]
        rfl
      rw [hF, RingHom.map_det]
      congr 1
      ext i j
      simp [Matrix.map_apply, Algebra.PreSubmersivePresentation.jacobiMatrix_apply, heval]
    rwa [hmap] at hne
  -- Step B: transport the Oka analytification of `V` to the presented zero locus.
  let T := schemeLFTOfOverComplex Y hLFT
  set U : ComplexAnalytic.SchemeLFTℂ := T.restrict V with hUdef
  set g' : Fin k → MvPolynomial (ULift.{0} (Fin n)) ℂ := P'.relation with hg'def
  have hker : ComplexAnalytic.presentationIdeal g' = P'.ker :=
    P'.span_range_relation_eq_ker
  let Epres : ComplexAnalytic.PresentedAlgebra n k g' ≃+* Γ(Y.left, V) :=
    (Ideal.quotEquivOfEq hker).trans P'.quotientEquiv.toRingEquiv
  have hEpresC : ∀ c : ℂ, Epres (ComplexAnalytic.presentedAlgebraMap g' c)
      = algebraMap ℂ Γ(Y.left, V) c := by
    intro c
    show P'.quotientEquiv.toRingEquiv
        (Ideal.quotEquivOfEq hker (ComplexAnalytic.presentedAlgebraMap g' c)) = _
    rw [show ComplexAnalytic.presentedAlgebraMap g' c
        = Ideal.Quotient.mk (ComplexAnalytic.presentationIdeal g')
          (MvPolynomial.C c) from rfl, Ideal.quotEquivOfEq_mk]
    simp [P'.algebraMap_eq]
  letI : Algebra (ULift ℂ) Γ(V.toScheme, ⊤) := overSpecAlgebra U.obj ⊤
  let φΓ : CommRingCat.of (ULift ℂ) ⟶ CommRingCat.of Γ(V.toScheme, ⊤) :=
    CommRingCat.ofHom (algebraMap (ULift ℂ) Γ(V.toScheme, ⊤))
  let EΓ : Γ(V.toScheme, ⊤) ≃+* ComplexAnalytic.PresentedAlgebra n k g' :=
    V.topIso.commRingCatIsoToRingEquiv.trans Epres.symm
  have happU : algebraMap (ULift ℂ) Γ(V.toScheme, ⊤)
      = ((Scheme.Hom.appLE U.obj.hom ⊤ ⊤ (by simp)).hom).comp
          (Scheme.ΓSpecIso (CommRingCat.of (ULift.{0} ℂ))).inv.hom := rfl
  have happLE : (Scheme.Hom.appLE U.obj.hom ⊤ ⊤ (by exact le_top)).hom
      = (U.obj.hom.appTop).hom := by
    have h := Scheme.Hom.appLE_eq_app U.obj.hom (U := ⊤)
    simp only [TopologicalSpace.Opens.map_top] at h
    exact congrArg CommRingCat.Hom.hom h
  have happU' : algebraMap (ULift ℂ) Γ(V.toScheme, ⊤)
      = (U.obj.hom.appTop).hom.comp
          (Scheme.ΓSpecIso (CommRingCat.of (ULift.{0} ℂ))).inv.hom := by
    rw [happU, happLE]
  have happY : algebraMap ℂ Γ(Y.left, V)
      = ((Scheme.Hom.appLE Y.hom ⊤ V (by exact le_top)).hom).comp
          (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom := rfl
  have htop : ∀ c : ULift ℂ,
      V.topIso.commRingCatIsoToRingEquiv (algebraMap (ULift ℂ) Γ(V.toScheme, ⊤) c)
        = algebraMap ℂ Γ(Y.left, V) c.down := by
    intro c
    rw [happU']
    show V.topIso.hom.hom ((U.obj.hom.appTop).hom.comp
      (Scheme.ΓSpecIso (CommRingCat.of (ULift.{0} ℂ))).inv.hom c) = _
    rw [RingHom.comp_apply]
    show V.topIso.hom.hom ((V.ι ≫ T.obj.hom).appTop
      ((Scheme.ΓSpecIso (CommRingCat.of (ULift.{0} ℂ))).inv.hom c)) = _
    have hcomp := ConcreteCategory.congr_hom (Scheme.Hom.comp_appTop V.ι T.obj.hom)
      ((Scheme.ΓSpecIso (CommRingCat.of (ULift.{0} ℂ))).inv.hom c)
    simp only [CommRingCat.hom_comp, RingHom.comp_apply] at hcomp
    rw [hcomp]
    rw [← ConcreteCategory.comp_apply, Scheme.Opens.ι_appTop_topIso_hom]
    show Y.left.presheaf.map (homOfLE (by exact le_top : V ≤ ⊤)).op
        ((Y.hom ≫ Spec.map (CommRingCat.ofHom ULift.ringEquiv.toRingHom)).appTop
          ((Scheme.ΓSpecIso (CommRingCat.of (ULift.{0} ℂ))).inv.hom c)) = _
    rw [Scheme.Hom.comp_appTop]
    simp only [CommRingCat.hom_comp, RingHom.comp_apply]
    have hnat := ConcreteCategory.congr_hom
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom ULift.ringEquiv.toRingHom)) c
    simp only [CommRingCat.hom_comp, RingHom.comp_apply] at hnat
    rw [← hnat, happY]
    simp only [Scheme.Hom.appLE, Scheme.Hom.appTop, happLE, RingHom.comp_apply,
      ULift.ringEquiv]
    show Y.left.presheaf.map (homOfLE (by exact le_top : V ≤ ⊤)).op
        ((Y.hom.app ⊤).hom ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom c.down)) = _
    simp only [CommRingCat.hom_comp, RingHom.comp_apply]
    try rfl
  have hEΓ : ∀ c : ULift ℂ, EΓ (algebraMap (ULift ℂ) Γ(V.toScheme, ⊤) c)
      = ComplexAnalytic.uliftAlgMap (ComplexAnalytic.presentedAlgebraMap g') c := by
    intro c
    have h1 : EΓ (algebraMap (ULift ℂ) Γ(V.toScheme, ⊤) c)
        = Epres.symm (algebraMap ℂ Γ(Y.left, V) c.down) := by
      show Epres.symm (V.topIso.commRingCatIsoToRingEquiv
        (algebraMap (ULift ℂ) Γ(V.toScheme, ⊤) c)) = _
      rw [htop]
    rw [h1]
    show Epres.symm (algebraMap ℂ Γ(Y.left, V) c.down)
      = ComplexAnalytic.presentedAlgebraMap g' c.down
    exact Epres.symm_apply_eq.mpr (hEpresC c.down).symm
  let e1 : ComplexAnalytic.specOver (CommRingCat.ofHom
        (ComplexAnalytic.uliftAlgMap (ComplexAnalytic.presentedAlgebraMap g')))
      ≅ ComplexAnalytic.specOver φΓ :=
    Over.isoMk (Spec.toLocallyRingedSpace.mapIso EΓ.toCommRingCatIso.op) (by
      change Spec.locallyRingedSpaceMap _ ≫ Spec.locallyRingedSpaceMap _ =
        Spec.locallyRingedSpaceMap _
      rw [← Spec.locallyRingedSpaceMap_comp]
      congr 1
      ext c
      simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply]
      exact hEΓ c)
  haveI : IsAffine V.toScheme := hVaff
  let e2 : ComplexAnalytic.specOver φΓ ≅ ComplexAnalytic.schemeToOverSpec.obj U.obj :=
    Over.isoMk (Scheme.forgetToLocallyRingedSpace.mapIso (asIso V.toScheme.toSpecΓ).symm) (by
      rw [ComplexAnalytic.schemeToOverSpec_obj_hom]
      have hsch : (asIso V.toScheme.toSpecΓ).symm.hom ≫ U.obj.hom = Spec.map φΓ := by
        refine (Iso.inv_comp_eq (asIso V.toScheme.toSpecΓ)).mpr ?_
        calc U.obj.hom
            = U.obj.hom ≫ (Spec (CommRingCat.of (ULift.{0} ℂ))).toSpecΓ ≫
                Spec.map (Scheme.ΓSpecIso (CommRingCat.of (ULift.{0} ℂ))).inv := by
              simp only [← Category.assoc, toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]
          _ = (U.obj.left.toSpecΓ ≫ Spec.map U.obj.hom.appTop) ≫
                Spec.map (Scheme.ΓSpecIso (CommRingCat.of (ULift.{0} ℂ))).inv :=
              congrArg (· ≫ Spec.map
                (Scheme.ΓSpecIso (CommRingCat.of (ULift.{0} ℂ))).inv)
                (Scheme.toSpecΓ_naturality U.obj.hom)
          _ = U.obj.left.toSpecΓ ≫ Spec.map φΓ := by
              rw [Category.assoc, ← Spec.map_comp]
              congr 2
              ext c
              show U.obj.hom.appTop
                  ((Scheme.ΓSpecIso (CommRingCat.of (ULift.{0} ℂ))).inv.hom c)
                = algebraMap (ULift ℂ) Γ(V.toScheme, ⊤) c
              rw [happU]
              show (U.obj.hom.app ⊤).hom
                  ((Scheme.ΓSpecIso (CommRingCat.of (ULift.{0} ℂ))).inv.hom c) = _
              rw [happLE]
              rfl
      exact congrArg Scheme.Hom.toLRSHom hsch)
  let π' : ComplexAnalytic.AnalyticSpace.toOverSpec.obj
        (ComplexAnalytic.AnalyticSpace.analytification g')
      ⟶ ComplexAnalytic.schemeToOverSpec.obj U.obj :=
    ComplexAnalytic.analytificationToSpecOver g' ≫ e1.hom ≫ e2.hom
  have hπ' : ComplexAnalytic.IsAnalytification π' :=
    ((ComplexAnalytic.isAnalytification_analytificationToSpec g').of_iso e1).of_iso e2
  let isoAn : ComplexAnalytic.analytification.obj U
      ≅ ComplexAnalytic.AnalyticSpace.analytification g' :=
    ComplexAnalytic.IsAnalytification.isoOfIsAnalytification
      (ComplexAnalytic.isAnalytification_analytificationπ U) hπ'
  have hisoπ : ComplexAnalytic.AnalyticSpace.toOverSpec.map isoAn.hom ≫ π'
      = ComplexAnalytic.analytificationπ U :=
    ComplexAnalytic.IsAnalytification.isoOfIsAnalytification_hom_comp _ _
  -- Step C: points over `z` in the chart analytification.
  have hπw : (ComplexAnalytic.analytificationπ T).left.base (q.base z) = y := by
    have h1 := ConcreteCategory.congr_hom
      (congrArg (fun φ : complexPointLocallyRingedSpace Y m ⟶
        Y.left.toLocallyRingedSpace => φ.base) hcomp) z
    have h3 : (ComplexAnalytic.analytificationπLRS T).base (q.base z)
        = (complexPointEvaluationHom Y m).base z := h1
    rw [complexPointEvaluationHom_base] at h3
    exact h3
  haveI : IsOpenImmersion (T.restrictι V).hom.left :=
    inferInstanceAs (IsOpenImmersion V.ι)
  obtain ⟨wU, hwU⟩ : ∃ wU, (ComplexAnalytic.analytification.map
      (T.restrictι V)).toLRSHom.base wU = q.base z := by
    have hmem : q.base z ∈ ComplexAnalytic.analytificationOpenImmersionPreimage (T.restrictι V) := by
      have h2 : (ComplexAnalytic.analytificationπ T).left.base (q.base z) ∈
          ↑(ComplexAnalytic.opensRangeOver
            (ComplexAnalytic.schemeToOverSpec.map (T.restrictι V).hom)) := by
        rw [hπw]
        exact ⟨⟨y, hyV⟩, rfl⟩
      exact h2
    have h2 : q.base z ∈ Set.range (ComplexAnalytic.analytification.map
        (T.restrictι V)).toLRSHom.base := by
      rw [ComplexAnalytic.range_analytification_map]
      exact hmem
    exact h2
  set yG := isoAn.hom.toLRSHom.base wU with hyGdef
  haveI : CategoryTheory.IsIso ((ComplexAnalytic.analytification.map
      (T.restrictι V)).toLRSHom.stalkMap wU) :=
    ComplexAnalytic.isIso_stalkMap_analytification_map_restrictι (X := T) (U := V) wU
  -- Evaluation of regular functions at an arbitrary complex point over `V`.
  have hevAlgGen : ∀ (w' : ComplexPoint Y) (hw' : w'.underlying ∈ V) (c : ℂ),
      Point.evaluate V (algebraMap ℂ Γ(Y.left, V) c) w' = c := by
    intro w' hw' c
    have happ : algebraMap ℂ Γ(Y.left, V) c
        = Y.left.presheaf.map (homOfLE (by simp : V ≤ Y.hom ⁻¹ᵁ ⊤)).op
            ((Y.hom.app ⊤).hom ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv c)) := rfl
    let fY : Y ⟶ Over.mk (𝟙 (Spec (CommRingCat.of ℂ))) :=
      Over.homMk Y.hom (by simp)
    have hmap : Point.map fY w' = 𝟙 (Over.mk (𝟙 (Spec (CommRingCat.of ℂ)))) :=
      Comma.hom_ext _ _ (Over.w w') (Subsingleton.elim _ _)
    rw [happ, ← Point.evaluate_res (by simp : V ≤ Y.hom ⁻¹ᵁ ⊤)
      ((Y.hom.app ⊤).hom ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv c)) w' hw']
    calc Point.evaluate (Y.hom ⁻¹ᵁ ⊤)
          ((Y.hom.app ⊤).hom ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv c)) w'
        = Point.evaluate ⊤ ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv c)
            (Point.map fY w') := by
          refine Eq.trans ?_ (Point.evaluate_map fY ⊤
            ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv c) w').symm
          congr
      _ = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
            ((Over.Hom.left (𝟙 (Over.mk (𝟙 (Spec (CommRingCat.of ℂ)))))).appTop
              ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv c)) := by
          rw [hmap]
          exact ComplexPoint.evaluate_top_eq_appTop _ _
      _ = c := by
          simp
  have hevalGen : ∀ (w' : ComplexPoint Y) (hw' : w'.underlying ∈ V)
      (p : MvPolynomial (ULift.{0} (Fin n)) ℂ),
      Point.evaluate V (MvPolynomial.aeval P'.val p) w'
        = MvPolynomial.eval (fun i => Point.evaluate V (P'.val i) w') p := by
    intro w' hw' p
    let evV' : Γ(Y.left, V) →+* ℂ :=
      ((Y.left.presheaf.germ V w'.underlying hw') ≫ w'.stalkHom).hom
    have hevVGen : ∀ s : Γ(Y.left, V), Point.evaluate V s w' = evV' s := by
      intro s
      simp only [Point.evaluate, dif_pos hw']
      rfl
    simp only [hevVGen]
    induction p using MvPolynomial.induction_on with
    | C c =>
      simp only [MvPolynomial.aeval_C, MvPolynomial.eval_C]
      rw [← hevVGen]
      exact hevAlgGen w' hw' c
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p i hp => simp [map_mul, hp]
  -- Residue-field comparison: two `ℂ`-valued ring homs on a local ring stalk
  -- agreeing on constants and maximal ideals are equal.
  have hresid : ∀ {A B : Type} [CommRing A] [IsLocalRing A] [CommRing B] [IsLocalRing B]
      (ψ : A →+* B) (hψ : IsLocalHom ψ) (φ : B →+* ℂ) (φ₂ : A →+* ℂ)
      (constA : ℂ →+* A),
      (∀ a, φ a = 0 ↔ a ∈ IsLocalRing.maximalIdeal B) →
      (∀ a, φ₂ a = 0 ↔ a ∈ IsLocalRing.maximalIdeal A) →
      (∀ c', φ (ψ (constA c')) = c') → (∀ c', φ₂ (constA c') = c') →
      ∀ a, φ (ψ a) = φ₂ a := by
    intro A B _ _ _ _ ψ hψ φ φ₂ constA hφ hφ₂ hconst hconst₂ a
    have hker : ∀ x : A, φ (ψ x) = 0 ↔ x ∈ IsLocalRing.maximalIdeal A := by
      intro x
      haveI := hψ
      rw [hφ, IsLocalRing.mem_maximalIdeal, IsLocalRing.mem_maximalIdeal,
        mem_nonunits_iff, mem_nonunits_iff, isUnit_map_iff]
    have hsub : a - constA (φ₂ a) ∈ IsLocalRing.maximalIdeal A := by
      rw [← hφ₂]
      simp [hconst₂]
    have h0 := (hker _).mpr hsub
    simp only [map_sub, hconst] at h0
    exact sub_eq_zero.mp h0
  -- Casts along point equalities in stalks.
  have hcast_germ : ∀ {X : Scheme.{0}} {p p' : X} (h : p = p')
      (s : X.presheaf.obj (op ⊤)),
      cast (congrArg (fun q => ↥(X.presheaf.stalk q)) h)
          (X.presheaf.germ ⊤ p trivial s)
        = X.presheaf.germ ⊤ p' trivial s := by
    intro X p p' h s
    subst h
    rfl
  have hcast_stalkAlgMap : ∀ {X : LocallyRingedSpace.{0}} {R : Type} [CommRing R]
      (β : R →+* X.presheaf.obj (op ⊤)) {p p' : X} (h : p = p') (c : R),
      cast (congrArg (fun q => ↥(X.presheaf.stalk q)) h) (X.stalkAlgMap β p c)
        = X.stalkAlgMap β p' c := by
    intro X R _ β p p' h c
    subst h
    rfl
  have hcast_max : ∀ {X : Scheme.{0}} {p p' : X} (h : p = p')
      (a : X.presheaf.stalk p),
      cast (congrArg (fun q => ↥(X.presheaf.stalk q)) h) a
          ∈ IsLocalRing.maximalIdeal _
        ↔ a ∈ IsLocalRing.maximalIdeal _ := by
    intro X p p' h a
    subst h
    exact Iff.rfl
  have happTop : ∀ {X Y : Scheme.{0}} (f : X ⟶ Y),
      (f.appLE ⊤ ⊤ (by exact le_top)).hom = (f.appTop).hom := by
    intro X Y f
    have h := Scheme.Hom.appLE_eq_app f (U := ⊤)
    simp only [TopologicalSpace.Opens.map_top] at h
    exact congrArg CommRingCat.Hom.hom h
  have hπwGen : ∀ w' : ComplexPoint Y,
      (ComplexAnalytic.analytificationπ T).left.base (q.base w') = w'.underlying := by
    intro w'
    have h1 := ConcreteCategory.congr_hom
      (congrArg (fun φ : complexPointLocallyRingedSpace Y m ⟶
        Y.left.toLocallyRingedSpace => φ.base) hcomp) w'
    have h3 : (ComplexAnalytic.analytificationπLRS T).base (q.base w')
        = (complexPointEvaluationHom Y m).base w' := h1
    rw [complexPointEvaluationHom_base] at h3
    exact h3
  have hstalkHomker : ∀ (w' : ComplexPoint Y)
      (a : Y.left.presheaf.stalk w'.underlying),
      w'.stalkHom.hom a = 0 ↔ a ∈ IsLocalRing.maximalIdeal _ := by
    intro w' a
    haveI : IsLocalHom w'.stalkHom.hom := inferInstance
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    constructor
    · intro h hu
      exact ((hu.map w'.stalkHom.hom).ne_zero h).elim
    · intro hna
      by_contra hne
      exact hna ((isUnit_map_iff w'.stalkHom.hom a).mp (isUnit_iff_ne_zero.mpr hne))
  have hcast_apply : ∀ {p p' : Y.left} (h : p = p')
      (a : Y.left.presheaf.stalk p),
      cast (congrArg (fun q => ↥(Y.left.presheaf.stalk p) →+* ↥(Y.left.presheaf.stalk q)) h)
          (RingHom.id _) a
        = cast (congrArg (fun q => ↥(Y.left.presheaf.stalk q)) h) a := by
    intro p p' h a
    subst h
    rfl
  have hcast_germ_opens : ∀ {X : Scheme.{0}} {U V : X.Opens} (h : U = V) (x : X)
      (hx : x ∈ U) (s : X.presheaf.obj (op U)),
      X.presheaf.germ V x (h ▸ hx) (cast (congrArg (fun W => ↥(X.presheaf.obj (op W))) h) s)
        = X.presheaf.germ U x hx s := by
    intro X U V h x hx s
    subst h
    rfl
  have hΓext : ∀ {X : LocallyRingedSpace.{0}} {s t : X.presheaf.obj (op ⊤)},
      (∀ x, X.presheaf.germ ⊤ x trivial s = X.presheaf.germ ⊤ x trivial t) → s = t := by
    intro X s t h
    apply TopCat.Presheaf.IsSheaf.section_ext X.IsSheaf
    intro x hx
    obtain ⟨V, hxV, iU, iV, he⟩ :=
      TopCat.Presheaf.germ_eq X.presheaf x trivial trivial s t (h x)
    exact ⟨V, iU.le, hxV, he⟩
  have hEpres : ∀ p : MvPolynomial (ULift.{0} (Fin n)) ℂ,
      Epres (Ideal.Quotient.mk _ p) = MvPolynomial.aeval P'.val p := by
    intro p
    show P'.quotientEquiv.toRingEquiv (Ideal.quotEquivOfEq hker (Ideal.Quotient.mk _ p)) = _
    rw [Ideal.quotEquivOfEq_mk]
    simp [P'.algebraMap_eq]
  have hpolyEval : ∀ (y' : ComplexAnalytic.AnalyticSpace.analytification g')
      (p : MvPolynomial (ULift.{0} (Fin n)) ℂ),
      (ComplexAnalytic.AnalyticSpace.analytification g').evalStalk y'
        (ComplexAnalytic.quotientToGerm g' y' (Ideal.Quotient.mk _ p))
        = MvPolynomial.eval (ComplexAnalytic.basePt g' y') p := by
    intro y' p
    show (ComplexAnalytic.AnalyticSpace.analytification g').eval y' trivial
        (ComplexAnalytic.polyToGlobal g' p) = _
    exact ComplexAnalytic.eval_polyToGlobal g' y' p
  have he2stalk : ∀ (x : (Spec Γ(V.toScheme, ⊤)).toLocallyRingedSpace)
      (s : (ComplexAnalytic.schemeToOverSpec.obj U.obj).left.presheaf.obj (op ⊤)),
      e2.hom.left.stalkMap x
          ((ComplexAnalytic.schemeToOverSpec.obj U.obj).left.presheaf.germ ⊤
            (e2.hom.left.base x) trivial s)
        = StructureSheaf.toStalk _ x s := by
    intro x s
    -- `e2.hom.left` is `isoSpec.inv.toLRSHom`; target sheaf is `V.toScheme.presheaf`.
    change (V.toScheme.isoSpec.inv.toLRSHom).stalkMap x
        (V.toScheme.presheaf.germ ⊤ (V.toScheme.isoSpec.inv.base x) trivial s) = _
    exact isoSpec_inv_stalkMap_germ_eq_toStalk x s
  have he1stalk : ∀ (x : (Spec (CommRingCat.of (ComplexAnalytic.PresentedAlgebra n k g'))).toLocallyRingedSpace)
      (s : (ComplexAnalytic.schemeToOverSpec.obj U.obj).left.presheaf.obj (op ⊤)),
      e1.hom.left.stalkMap x
          (StructureSheaf.toStalk _ (e1.hom.left.base x) s)
        = StructureSheaf.toStalk _ x (EΓ.toRingHom s) := by
    intro x s
    -- `e1.hom.left` is `Spec.map EΓ` on the nose as an LRS map.
    change (Spec.locallyRingedSpaceMap (CommRingCat.ofHom EΓ.toRingHom)).stalkMap x
        (StructureSheaf.toStalk _ ((Spec.map (CommRingCat.ofHom EΓ.toRingHom)).base x) s) = _
    exact stalkMap_toStalk_apply (CommRingCat.ofHom EΓ.toRingHom) x s
  have htostalk : ∀ (y' : ComplexAnalytic.AnalyticSpace.analytification g')
      (a : ComplexAnalytic.PresentedAlgebra n k g'),
      (ComplexAnalytic.analytificationToSpec g').stalkMap y'
          (StructureSheaf.toStalk _ ((ComplexAnalytic.analytificationToSpec g').base y') a)
        = ComplexAnalytic.quotientToGerm g' y' a := by
    intro y' a
    exact ComplexAnalytic.toStalk_stalkMap_analytificationToSpec g' y' a
  -- `π'.left` factors as toSpec ≫ e1.left ≫ e2.left (Over.comp_left + analytificationToSpecOver_left).
  have hπ'left : π'.left =
      ComplexAnalytic.analytificationToSpec g' ≫ e1.hom.left ≫ e2.hom.left := by
    show (ComplexAnalytic.analytificationToSpecOver g' ≫ e1.hom ≫ e2.hom).left = _
    rw [Over.comp_left, Over.comp_left, ComplexAnalytic.analytificationToSpecOver_left]
    rfl
  have hπ'germ : ∀ (yG' : ComplexAnalytic.AnalyticSpace.analytification g')
      (s : (ComplexAnalytic.schemeToOverSpec.obj U.obj).left.presheaf.obj (op ⊤)),
      π'.left.stalkMap yG'
          ((ComplexAnalytic.schemeToOverSpec.obj U.obj).left.presheaf.germ ⊤
            (π'.left.base yG') trivial s)
        = ComplexAnalytic.quotientToGerm g' yG' (EΓ.toRingHom s) := by
    intro yG' s
    rw [hπ'left]
    refine (stalkMap_comp_comp_germ_top
      (ComplexAnalytic.analytificationToSpec g') e1.hom.left e2.hom.left yG' s).trans ?_
    -- Push he2/he1/htostalk through the outer stalkMaps by congrArg (avoids rw matching).
    refine Eq.trans (congrArg
        ((ComplexAnalytic.analytificationToSpec g').stalkMap yG' ∘
          e1.hom.left.stalkMap ((ComplexAnalytic.analytificationToSpec g').base yG'))
        (he2stalk (e1.hom.left.base ((ComplexAnalytic.analytificationToSpec g').base yG')) s)) ?_
    refine Eq.trans (congrArg
        ((ComplexAnalytic.analytificationToSpec g').stalkMap yG')
        (he1stalk ((ComplexAnalytic.analytificationToSpec g').base yG') s)) ?_
    exact htostalk yG' (EΓ.toRingHom s)
  have hπstalkGen : ∀ (wU' : ComplexAnalytic.analytification.obj U)
      (s : (ComplexAnalytic.schemeToOverSpec.obj U.obj).left.presheaf.obj (op ⊤)),
      (ComplexAnalytic.analytificationπLRS U).stalkMap wU'
          ((ComplexAnalytic.schemeToOverSpec.obj U.obj).left.presheaf.germ ⊤
            ((ComplexAnalytic.analytificationπLRS U).base wU') trivial s)
        = isoAn.hom.toLRSHom.stalkMap wU'
            (ComplexAnalytic.quotientToGerm g' (isoAn.hom.toLRSHom.base wU')
              (EΓ.toRingHom s)) := by
    intro wU' s
    have hleft : isoAn.hom.toLRSHom ≫ π'.left
        = ComplexAnalytic.analytificationπLRS U :=
      congrArg Over.Hom.left hisoπ
    -- Transport the stalkMap along `hleft`, then peel `isoAn ≫ π'`.
    have h1 := congrArg
        (fun φ : (ComplexAnalytic.analytification.obj U).toLocallyRingedSpace ⟶
            (ComplexAnalytic.schemeToOverSpec.obj U.obj).left =>
          (φ.stalkMap wU').hom
            ((ComplexAnalytic.schemeToOverSpec.obj U.obj).left.presheaf.germ ⊤
              (φ.base wU') trivial s)) hleft.symm
    refine h1.trans ?_
    have h2 := ConcreteCategory.congr_hom
        (LocallyRingedSpace.stalkMap_comp isoAn.hom.toLRSHom π'.left wU')
        ((ComplexAnalytic.schemeToOverSpec.obj U.obj).left.presheaf.germ ⊤
          (π'.left.base (isoAn.hom.toLRSHom.base wU')) trivial s)
    refine h2.trans ?_
    exact congrArg (isoAn.hom.toLRSHom.stalkMap wU') (hπ'germ _ s)
  -- Coordinate classes through EΓ: the i-th generator is the image of X i.
  have hEΓX : ∀ i : ULift.{0} (Fin n),
      EΓ.toRingHom (V.topIso.inv (P'.val i)) =
        Ideal.Quotient.mk (ComplexAnalytic.presentationIdeal g') (MvPolynomial.X i) := by
    intro i
    -- EΓ = topIso.equiv.trans Epres.symm, so EΓ (topIso.inv x) = Epres.symm x.
    have htop : V.topIso.commRingCatIsoToRingEquiv (V.topIso.inv (P'.val i)) = P'.val i := by
      change V.topIso.hom.hom (V.topIso.inv.hom (P'.val i)) = P'.val i
      rw [← ConcreteCategory.comp_apply]
      exact ConcreteCategory.congr_hom (Iso.inv_hom_id V.topIso) (P'.val i)
    show Epres.symm (V.topIso.commRingCatIsoToRingEquiv (V.topIso.inv (P'.val i))) = _
    rw [htop]
    have h1 := hEpres (MvPolynomial.X i)
    simp only [MvPolynomial.aeval_X] at h1
    exact (RingEquiv.symm_apply_eq Epres).mpr h1.symm
  -- π_U(wU) is the point ⟨y, hyV⟩ of V.toScheme.
  have hπUwU : (ComplexAnalytic.analytificationπLRS U).base wU = ⟨y, hyV⟩ := by
    refine Subtype.ext ?_
    -- Naturality of π: V.ι (π_U wU) = π_T (map wU) = y.
    have hnat := ConcreteCategory.congr_hom
        (congrArg (fun φ : ComplexAnalytic.AnalyticSpace.toOverSpec.obj
            (ComplexAnalytic.analytification.obj U) ⟶
            ComplexAnalytic.schemeToOverSpec.obj T.obj => φ.left.base)
          (ComplexAnalytic.analytificationπ_naturality (T.restrictι V))) wU
    have hleft : (ComplexAnalytic.analytificationπ T).left.base
        ((ComplexAnalytic.analytification.map (T.restrictι V)).toLRSHom.base wU) = y := by
      rw [hwU, hπw]
    change (ComplexAnalytic.analytificationπ T).left.base
        ((ComplexAnalytic.analytification.map (T.restrictι V)).toLRSHom.base wU)
      = (T.restrictι V).hom.left.base
          ((ComplexAnalytic.analytificationπ U).left.base wU) at hnat
    rw [hleft] at hnat
    have hr : (T.restrictι V).hom.left = V.ι :=
      ComplexAnalytic.SchemeLFTℂ.restrictι_hom_left (X := T) (U := V)
    rw [hr] at hnat
    -- V.ι on a point of V.toScheme is subtype.val; πLRS = π.left.
    exact hnat.symm
  -- π'.base yG = π_U.base wU (via isoAn) and peels as e2.base (e1.base (toSpec.base)).
  have hπ'base : π'.left.base yG =
      (ComplexAnalytic.analytificationπLRS U).base wU := by
    have hleft : isoAn.hom.toLRSHom ≫ π'.left =
        ComplexAnalytic.analytificationπLRS U :=
      congrArg Over.Hom.left hisoπ
    have h1 := congrArg
        (fun φ : (ComplexAnalytic.analytification.obj U).toLocallyRingedSpace ⟶
            (ComplexAnalytic.schemeToOverSpec.obj U.obj).left => φ.base wU) hleft
    change π'.left.base (isoAn.hom.toLRSHom.base wU) =
        (ComplexAnalytic.analytificationπLRS U).base wU at h1
    rwa [← hyGdef] at h1
  have hpeel : π'.left.base yG =
      e2.hom.left.base (e1.hom.left.base
        ((ComplexAnalytic.analytificationToSpec g').base yG)) := by
    rw [hπ'left]
    rfl
  -- Spec point under yG is comap of EΓ.symm of the Spec point of π_U(wU).
  have htoSpecBase :
      (ComplexAnalytic.analytificationToSpec g').base yG =
        PrimeSpectrum.comap EΓ.symm.toRingHom
          (V.toScheme.isoSpec.hom.base
            ((ComplexAnalytic.analytificationπLRS U).base wU)) := by
    -- isoSpec.hom (π_U) = e1.base (toSpec.base).
    have hmid : V.toScheme.isoSpec.hom.base
          ((ComplexAnalytic.analytificationπLRS U).base wU) =
        e1.hom.left.base ((ComplexAnalytic.analytificationToSpec g').base yG) := by
      have h := congrArg (V.toScheme.isoSpec.hom.base) (hπ'base.symm.trans hpeel)
      refine Eq.trans h ?_
      -- e2.hom.left.base = isoSpec.inv.base; cancel inv ≫ hom = 𝟙.
      change (V.toScheme.isoSpec.inv ≫ V.toScheme.isoSpec.hom).base
          (e1.hom.left.base ((ComplexAnalytic.analytificationToSpec g').base yG)) = _
      rw [Iso.inv_hom_id]
      rfl
    have he1base :
        e1.hom.left.base ((ComplexAnalytic.analytificationToSpec g').base yG) =
          PrimeSpectrum.comap EΓ.toRingHom
            ((ComplexAnalytic.analytificationToSpec g').base yG) := rfl
    have hcomap :
        PrimeSpectrum.comap EΓ.symm.toRingHom
            (PrimeSpectrum.comap EΓ.toRingHom
              ((ComplexAnalytic.analytificationToSpec g').base yG)) =
          (ComplexAnalytic.analytificationToSpec g').base yG := by
      -- comap f (comap g x) = comap (g.comp f) x; here g=EΓ, f=EΓ.symm.
      refine (PrimeSpectrum.comap_comp_apply EΓ.symm.toRingHom EΓ.toRingHom _).symm.trans ?_
      rw [RingEquiv.toRingHom_comp_symm_toRingHom, PrimeSpectrum.comap_id]
    exact hcomap.symm.trans
      (congrArg (PrimeSpectrum.comap EΓ.symm.toRingHom) (hmid.trans he1base)).symm
  -- basePt of yG equals the algebraic evaluation point a'.
  have hbasePt : ComplexAnalytic.basePt g' yG = a' := by
    ext i
    have hvan : evV (P'.val i - algebraMap ℂ Γ(Y.left, V) (a' i)) = 0 := by
      simp [map_sub, hevAlg, ha'def]
    have hin : Ideal.Quotient.mk (ComplexAnalytic.presentationIdeal g')
          (MvPolynomial.X i - MvPolynomial.C (a' i)) ∈
        ((ComplexAnalytic.analytificationToSpec g').base yG).asIdeal := by
      set pSpec := V.toScheme.isoSpec.hom.base
          ((ComplexAnalytic.analytificationπLRS U).base wU)
      have hreduce :
          EΓ.symm.toRingHom
              (Ideal.Quotient.mk _ (MvPolynomial.X i - MvPolynomial.C (a' i))) ∈
            pSpec.asIdeal →
          Ideal.Quotient.mk _ (MvPolynomial.X i - MvPolynomial.C (a' i)) ∈
            ((ComplexAnalytic.analytificationToSpec g').base yG).asIdeal := by
        intro h
        rw [htoSpecBase]
        have hasI := PrimeSpectrum.comap_asIdeal (f := EΓ.symm.toRingHom) pSpec
        change _ ∈ (PrimeSpectrum.comap EΓ.symm.toRingHom pSpec).asIdeal
        rw [hasI]
        exact (Ideal.mem_comap (f := EΓ.symm.toRingHom)).mpr h
      refine hreduce ?_
      -- EΓ.symm(mk(X i - C(a'i))) = topIso.inv(P'.val i - algebraMap(a'i)).
      have hx : EΓ.symm (Ideal.Quotient.mk _ (MvPolynomial.X i)) =
          V.topIso.inv (P'.val i) :=
        (RingEquiv.symm_apply_eq EΓ).mpr (hEΓX i).symm
      have hc : EΓ.symm (Ideal.Quotient.mk _ (MvPolynomial.C (a' i))) =
          V.topIso.inv (algebraMap ℂ Γ(Y.left, V) (a' i)) := by
        have h1 : EΓ (V.topIso.inv (algebraMap ℂ Γ(Y.left, V) (a' i))) =
            Ideal.Quotient.mk _ (MvPolynomial.C (a' i)) := by
          have htop : V.topIso.commRingCatIsoToRingEquiv
              (V.topIso.inv (algebraMap ℂ Γ(Y.left, V) (a' i))) =
            algebraMap ℂ Γ(Y.left, V) (a' i) := by
            change V.topIso.hom.hom (V.topIso.inv.hom _) = _
            rw [← ConcreteCategory.comp_apply]
            exact ConcreteCategory.congr_hom (Iso.inv_hom_id V.topIso) _
          show Epres.symm (V.topIso.commRingCatIsoToRingEquiv
              (V.topIso.inv (algebraMap ℂ Γ(Y.left, V) (a' i)))) = _
          rw [htop]
          exact (RingEquiv.symm_apply_eq Epres).mpr (hEpresC (a' i)).symm
        exact (RingEquiv.symm_apply_eq EΓ).mpr h1.symm
      have hsec : EΓ.symm.toRingHom
            (Ideal.Quotient.mk _ (MvPolynomial.X i - MvPolynomial.C (a' i))) =
          V.topIso.inv (P'.val i - algebraMap ℂ Γ(Y.left, V) (a' i)) := by
        have hmk :
            Ideal.Quotient.mk (ComplexAnalytic.presentationIdeal g')
                (MvPolynomial.X i - MvPolynomial.C (a' i)) =
              Ideal.Quotient.mk _ (MvPolynomial.X i) -
                Ideal.Quotient.mk _ (MvPolynomial.C (a' i)) :=
          map_sub (Ideal.Quotient.mk _) _ _
        rw [hmk]
        change EΓ.symm (_ - _) = V.topIso.inv.hom (_ - _)
        rw [map_sub, hx, hc, map_sub]
      rw [hsec, show pSpec = V.toScheme.isoSpec.hom.base ⟨y, hyV⟩ from
        congrArg (V.toScheme.isoSpec.hom.base) hπUwU]
      -- Vanishing section ∈ Spec prime at ⟨y,hyV⟩ (germ non-unit from eval 0).
      set diff : Γ(Y.left, V) :=
        P'.val i - algebraMap ℂ Γ(Y.left, V) (a' i)
      set r : Γ(V.toScheme, ⊤) := V.topIso.inv diff
      have hpt :
          V.toScheme.isoSpec.hom.base ⟨y, hyV⟩ =
            V.toScheme.toLocallyRingedSpace.toΓSpecFun ⟨y, hyV⟩ := by
        rw [Scheme.isoSpec_hom]
        rfl
      rw [hpt]
      by_contra hn
      have hnotin : r ∉ (V.toScheme.toLocallyRingedSpace.toΓSpecFun ⟨y, hyV⟩).asIdeal := hn
      have hu : IsUnit (V.toScheme.presheaf.Γgerm ⟨y, hyV⟩ r) :=
        (LocallyRingedSpace.notMem_prime_iff_unit_in_stalk
          (X := V.toScheme.toLocallyRingedSpace) r ⟨y, hyV⟩).mp hnotin
      -- Transport to Y-germ via ι.stalkMap (= stalkIso.inv) and appLE = topIso.inv.
      have hgermY :
          (V.stalkIso ⟨y, hyV⟩).hom
              (V.toScheme.presheaf.Γgerm ⟨y, hyV⟩ r) =
            Y.left.presheaf.germ V y hyV diff := by
        have he : (⊤ : V.toScheme.Opens) ≤ V.ι ⁻¹ᵁ V := by
          intro x _; exact x.property
        have happ : V.ι.appLE V ⊤ he = V.topIso.inv := by
          rw [Scheme.Opens.ι_appLE]
          simp only [Scheme.Opens.topIso]
          congr 1
        have hsm :
            (V.ι.stalkMap ⟨y, hyV⟩).hom
                (Y.left.presheaf.germ V y hyV diff) =
              V.toScheme.presheaf.germ ⊤ ⟨y, hyV⟩ trivial r := by
          have h0 := Scheme.Hom.germ_stalkMap_apply (f := V.ι) V ⟨y, hyV⟩ hyV diff
          refine h0.trans ?_
          have hres := (TopCat.Presheaf.germ_res_apply V.toScheme.presheaf
              (homOfLE he) ⟨y, hyV⟩ trivial (V.ι.app V diff)).symm
          refine hres.trans ?_
          have happLE : (V.toScheme.presheaf.map (homOfLE he).op).hom (V.ι.app V diff) =
              V.topIso.inv.hom diff := by
            change (V.ι.appLE V ⊤ he).hom diff = V.topIso.inv.hom diff
            rw [happ]
          exact congrArg
            (fun s => V.toScheme.presheaf.germ ⊤ ⟨y, hyV⟩ trivial s) happLE
        have hinv :
            (V.stalkIso ⟨y, hyV⟩).inv.hom
                (Y.left.presheaf.germ V y hyV diff) =
              V.toScheme.presheaf.Γgerm ⟨y, hyV⟩ r := by
          rw [Scheme.Opens.stalkIso_inv]
          exact hsm
        -- stalkIso.hom (Γgerm r) = stalkIso.hom (stalkIso.inv (germ V diff)) = germ V diff
        rw [← hinv]
        exact ConcreteCategory.congr_hom (Iso.inv_hom_id (V.stalkIso ⟨y, hyV⟩)) _
      have hzero :
          zC.stalkHom.hom (Y.left.presheaf.germ V y hyV diff) = 0 := by
        change evV diff = 0
        exact hvan
      have hunitY : IsUnit (Y.left.presheaf.germ V y hyV diff) := by
        rw [← hgermY]
        exact hu.map (V.stalkIso ⟨y, hyV⟩).hom.hom
      haveI : IsLocalHom zC.stalkHom.hom := inferInstance
      exact absurd (isUnit_iff_ne_zero.mp (hunitY.map zC.stalkHom.hom))
        (by simp [hzero])
    have hmem :=
      (ComplexAnalytic.mem_analytificationToSpec_base_asIdeal_iff g' yG _).mp hin
    change MvPolynomial.eval (ComplexAnalytic.basePt g' yG)
        (MvPolynomial.X i - MvPolynomial.C (a' i)) = 0 at hmem
    simp only [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C] at hmem
    exact sub_eq_zero.mp hmem
  -- Bijective from Psi (local biholomorphism / division) and etale-chart surjectivity.
  -- Chart setup through hbasePt is available for a later seat that proves the assemble child.
  have hpsi := psiLocalBiholomorphism (g := g') (dep := P'.map) a' hrel hdet
  have hsurjChart := holomorphicStalkSurjectiveFromEtaleChart Y m z
  have _ := hbasePt
  have _ := isoAn
  have _ := wU
  have _ := hwU
  have _ := yG
  exact comparisonStalkBijectiveFromPsiAndChart Y m hLFT e q hqbase hcomp z
    V hVaff hyV P' hdim a' (fun i => hevV (P'.val i)) hrel hdet hpsi hsurjChart

end HodgeAtoms
