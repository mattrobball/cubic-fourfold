module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicGeometry.Hodge.HolomorphicDeRham
public import Mathlib.CategoryTheory.Sites.EpiMono
import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hodge_component.hc_hodge_piece_comparison.smooth_type_maps_to_hodge_filtration.fixed_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.canonical_sheaf_analytification.holomorphic_forms_exterior_power.chart_frame
import TauCeti.Geometry.Manifold.ContMDiff.Analytic
import TauCeti.Geometry.Manifold.ExtChartAt.SelfModel
import TauCeti.Geometry.Manifold.ModelWithCorners.RestrictScalars.Tangent.CoordChange
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.canonical_sheaf_analytification.holomorphic_forms_exterior_power.wedge_alternating
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.dolbeault_sheaf_complex
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.holomorphic_form_sheaf
public import Mathlib.Algebra.Category.Grp.Adjunctions

public section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint CategoryTheory TopologicalSpace Opposite Bundle Filter
open scoped Manifold ContDiff Topology HodgeAtoms.ExteriorPower TauCeti.ComplexManifold

namespace HodgeAtoms

/-- In a preferred trivialization, the exterior pairing pulls back along the tangent
coordinate change to the chart centered at the evaluation point. -/
private theorem preferredExteriorCotangentCoordinates
    (d a : ℕ) (Y : Type) [TopologicalSpace Y] [ChartedSpace (Fin d → ℂ) Y]
    [IsManifold 𝓘(ℂ, Fin d → ℂ) ω Y] :
    let E := Fin d → ℂ
    let M := 𝓘(ℂ, E)
    let Z := (holomorphicExteriorCotangentBundle d a (E := E) (by simp [E]) Y).1
    ∀ (z x : Y) (_ : x ∈ (extChartAt M z).source)
      (w : ⋀[ℂ]^a (E →L[ℂ] ℂ)),
      exteriorCotangentToAlternating a ((Z.localTrivAt z) ⟨x, w⟩).2 =
        (exteriorCotangentToAlternating a w).compContinuousLinearMap
          (tangentCoordChange M z x x) := by
  let E := Fin d → ℂ
  let M : ModelWithCorners ℂ E E := 𝓘(ℂ, E)
  let B := holomorphicExteriorCotangentBundle d a (E := E) (by simp [E]) Y
  let Z := B.1
  let P := Bundle.ContinuousLinearMap.vectorPrebundle (RingHom.id ℂ) E
    (TangentSpace M : Y → Type) ℂ (fun _ : Y => ℂ)
  dsimp only
  intro z x hx w
  have hchart : x ∈ (chartAt E z).source := by simpa only [extChartAt_source] using hx
  have hxP : x ∈ (P.pretrivializationAt z).baseSet := ⟨hchart, Set.mem_univ x⟩
  change exteriorCotangentToAlternating a ((Z.localTrivAt z) ⟨x, w⟩).2 = _
  rw [B.2.2.2.2.2.2.2.2.2.1 z x hxP w]
  change exteriorCotangentToAlternating a (LinearMap.toContinuousLinearMap (exteriorPower.map a
    (P.coordChange (P.pretrivialization_mem_atlas x)
      (P.pretrivialization_mem_atlas z) x).toLinearMap) w) = _
  rw [LinearMap.coe_toContinuousLinearMap']
  have hd : (show E →L[ℂ] E from
      (trivializationAt E (TangentSpace M : Y → Type) z).symmL ℂ x) =
      tangentCoordChange M z x x :=
    TangentBundle.symmL_trivializationAt_eq_core (I := M) hchart
  rw [← hd]
  exact exteriorPairing_preferredCoordChange a E Y z x hchart w

/-- On the complex self model, as totalized values, the tangent transition equals
`fderiv ℂ` of the fixed coordinate transition at the totalized chart image
(the geometric statement holds on the chart overlap). -/
private theorem fixedChartTransition_fderiv_at_chart
    (X : Over (Spec (CommRingCat.of ℂ))) (d : ℕ) [SmoothOfRelativeDimension d X.hom]
    (z z' x : ComplexPoint X) :
    tangentCoordChange 𝓘(ℂ, Fin d → ℂ) z z' x =
      fderiv ℂ (fixedChartTransition X d z' z) (extChartAt 𝓘(ℂ, Fin d → ℂ) z x) := by
  rw [tangentCoordChange_def, ModelWithCorners.range_eq_univ, fderivWithin_univ]
  exact congrArg (fun g : (Fin d → ℂ) → (Fin d → ℂ) =>
    fderiv ℂ g (extChartAt 𝓘(ℂ, Fin d → ℂ) z x))
    (funext fun y => (fixedChartTransition.eq_def X d z' z y).symm)

/-- Centered evaluations of a Kähler form give a holomorphic section in the native total space. -/
private theorem centeredChartEvaluation_contMDiff
    (X : Over (Spec (CommRingCat.of ℂ))) (d a : ℕ) [SmoothOfRelativeDimension d X.hom]
    (U : (Opens (TopCat.of (ComplexPoint X)))ᵒᵖ)
    (θ : Algebra.DeRham.Form ℂ (OpenHolomorphicFunctions X d U) a) :
    let E := Fin d → ℂ
    let Y := ComplexPoint X
    let M := 𝓘(ℂ, E)
    let W := ⋀[ℂ]^a (E →L[ℂ] ℂ)
    let B := holomorphicExteriorCotangentBundle d a (E := E) (by simp [E]) Y
    let Z := B.1
    letI : Z.IsContMDiff M ω := ⟨B.2.1⟩
    ContMDiff M (M.prod 𝓘(ℂ, W)) ω
      (fun x : U.unop => TotalSpace.mk' W (E := Z.Fiber) x.val
        ((exteriorCotangentToAlternating a).symm
          (chartEvaluation X d U x.val a θ (extChartAt M x.val x.val)))) := by
  let E := Fin d → ℂ
  let Y := ComplexPoint X
  let M : ModelWithCorners ℂ E E := 𝓘(ℂ, E)
  let W := ⋀[ℂ]^a (E →L[ℂ] ℂ)
  let A := E [⋀^Fin a]→L[ℂ] ℂ
  let : FiniteDimensional ℂ A := finiteDimensionalContinuousAlternatingMap ℂ E ℂ (Fin a)
  let pairing : W ≃L[ℂ] A := (exteriorCotangentToAlternating (E := E) a).toContinuousLinearEquiv
  let B := holomorphicExteriorCotangentBundle d a (E := E) (by simp [E]) Y
  let Z := B.1
  let c (x : Y) := extChartAt M x
  let f (x : U.unop) : Z.Fiber x.val :=
    pairing.symm (chartEvaluation X d U x.val a θ (c x.val x.val))
  change ContMDiff M (M.prod 𝓘(ℂ, W)) ω (fun x : U.unop => TotalSpace.mk' W x.val (f x))
  intro x
  refine contMDiffAt_totalSpace_iff.mpr ⟨contMDiff_subtypeVal x, ?_⟩
  have hx : x.val ∈ (c x.val).source := mem_extChartAt_source x.val
  have hb : c x.val x.val ∈ chartSectionDomain X d U x.val := by
    refine ⟨(c x.val).map_source hx, ?_⟩
    change (c x.val).symm (c x.val x.val) ∈ U.unop
    simpa only [(c x.val).left_inv hx] using x.property
  have hc : ContMDiffAt M 𝓘(ℂ, E) ω (fun y : U.unop => c x.val y.val) x :=
    (contMDiffAt_extChartAt (I := M) (x := x.val)).comp x (contMDiff_subtypeVal x)
  have ha := analyticOnNhd_chartEvaluation X d U x.val a θ _ hb
  have hfield := ha.contDiffAt.contMDiffAt.comp x hc
  refine (pairing.symm.toContinuousLinearMap.contMDiff.contMDiffAt.comp x hfield)
    |>.congr_of_eventuallyEq ?_
  filter_upwards [continuous_subtypeVal.continuousAt.preimage_mem_nhds
    ((isOpen_extChartAt_source x.val).mem_nhds hx)] with y hy
  symm
  apply pairing.injective
  change pairing (pairing.symm (chartEvaluation X d U x.val a θ (c x.val y.val))) =
    pairing ((Z.localTrivAt x.val) ⟨y.val, f y⟩).2
  rw [pairing.apply_symm_apply]
  have hcoords := preferredExteriorCotangentCoordinates d a Y x.val y.val hy (f y)
  refine Eq.trans ?_ hcoords.symm
  change _ = (pairing (pairing.symm (chartEvaluation X d U y.val a θ
    (c y.val y.val)))).compContinuousLinearMap _
  rw [pairing.apply_symm_apply, fixedChartTransition_fderiv_at_chart]
  have hleft := (c x.val).left_inv hy
  have hy' : c x.val y.val ∈ chartSectionDomain X d U x.val := by
    refine ⟨(c x.val).map_source hy, ?_⟩
    change (c x.val).symm (c x.val y.val) ∈ U.unop
    simpa only [hleft] using y.property
  have hmem : (c x.val).symm (c x.val y.val) ∈ (c y.val).source := by
    rw [hleft]
    exact mem_extChartAt_source y.val
  rw [chartEvaluation_fixedChartTransition X d U y.val x.val a θ hy' hmem]
  change (chartEvaluation X d U y.val a θ (c y.val ((c x.val).symm
    (c x.val y.val)))).compContinuousLinearMap _ = _
  rw [hleft]

/-- A holomorphic section over a single chart has an analytic alternating coordinate field.
Transporting that field back to each point's centered chart recovers its alternating evaluation. -/
private theorem holomorphicSection_chartField
    (X : Over (Spec (CommRingCat.of ℂ))) (d a : ℕ) [SmoothOfRelativeDimension d X.hom]
    [T2Space (ComplexPoint X)] [SecondCountableTopology (ComplexPoint X)]
    (V : Opens (TopCat.of (ComplexPoint X))) (z : V)
    (hV : (V : Set (ComplexPoint X)) ⊆ (extChartAt 𝓘(ℂ, Fin d → ℂ) z.val).source)
    (t : (holomorphicFormSheaf d a (ComplexPoint X)).val.obj (op V)) :
    let c (x : ComplexPoint X) := extChartAt 𝓘(ℂ, Fin d → ℂ) x
    ∃ w : (Fin d → ℂ) → (Fin d → ℂ) [⋀^Fin a]→L[ℂ] ℂ,
      AnalyticOnNhd ℂ w (chartSectionDomain X d (op V) z.val) ∧
      ∀ x : V, holomorphicFormValue d a (ComplexPoint X) V t x =
        (w (c z.val x.val)).compContinuousLinearMap
          (fderiv ℂ (fixedChartTransition X d z.val x.val) (c x.val x.val)) := by
  let E := Fin d → ℂ
  let Y := ComplexPoint X
  let M : ModelWithCorners ℂ E E := 𝓘(ℂ, E)
  let W := ⋀[ℂ]^a (E →L[ℂ] ℂ)
  let A := E [⋀^Fin a]→L[ℂ] ℂ
  let : FiniteDimensional ℂ A := finiteDimensionalContinuousAlternatingMap ℂ E ℂ (Fin a)
  let pairing : W ≃L[ℂ] A := (exteriorCotangentToAlternating (E := E) a).toContinuousLinearEquiv
  let B := holomorphicExteriorCotangentBundle d a (E := E) (by simp [E]) Y
  let Z := B.1
  let : Z.IsContMDiff M ω := ⟨B.2.1⟩
  let c (x : Y) := extChartAt M x
  let cV := extChartAt M z
  let G := TauCeti.holomorphicSectionSheaf M W Z.Fiber
  let s : G.obj.obj (op V) := t
  let k := chartAt E z.val
  let coeff (x : V) :=
    (pairing (s x)).compContinuousLinearMap (tangentCoordChange M z.val x.val x.val)
  let w : E → A := coeff ∘ cV.symm
  have hV' : (V : Set Y) ⊆ k.source := by
    intro x hx
    simpa only [extChartAt_source] using hV hx
  have hcoords (b x : Y) (hx : x ∈ (chartAt E b).source) (v : W) :
      pairing ((Z.localTrivAt b) ⟨x, v⟩).2 = (pairing v).compContinuousLinearMap
        ((trivializationAt E (TangentSpace M : Y → Type) b).symmL ℂ x) := by
    have hx' : x ∈ (c b).source := by simpa only [c, extChartAt_source] using hx
    have hd : (show E →L[ℂ] E from
        (trivializationAt E (TangentSpace M : Y → Type) b).symmL ℂ x) =
        tangentCoordChange M b x x :=
      TangentBundle.symmL_trivializationAt_eq_core (I := M) hx
    exact (preferredExteriorCotangentCoordinates d a Y b x hx' v).trans
      (congrArg ((pairing v).compContinuousLinearMap) hd.symm)
  have hs : ContMDiff M (M.prod 𝓘(ℂ, W)) ω
      (fun x : V => TotalSpace.mk' W x.val (s x)) :=
    TauCeti.holomorphicSectionSheaf.contMDiff s
  have hs' := (chartExteriorFormRegularity d a Y Z pairing hcoords k
    (IsManifold.chart_mem_maximalAtlas (I := M) (n := ω) z.val) V hV' s).1 hs
  have hcoeff : ContMDiff M 𝓘(ℂ, A) ω coeff := by
    refine hs'.congr fun x => ?_
    have h := TangentBundle.symmL_trivializationAt (I := M) (hV' x.property)
    rw [ModelWithCorners.range_eq_univ M, mfderivWithin_univ,
      TauCeti.extChartAt_modelWithCornersSelf_eq] at h
    have hc : tangentCoordChange M z.val x.val x.val = mfderiv M M k.symm (k x.val) :=
      (TangentBundle.symmL_trivializationAt_eq_core (I := M) (hV' x.property)).symm.trans h
    exact congrArg ((pairing (s x)).compContinuousLinearMap) hc
  have htarget : cV.target = chartSectionDomain X d (op V) z.val :=
    V.extChartAt_target_eq z
  refine ⟨w, ?_, ?_⟩
  · intro y hy
    have hyV : y ∈ cV.target := htarget.symm ▸ hy
    have hopen : IsOpen cV.target := htarget.symm ▸ isOpen_chartSectionDomain X d (op V) z.val
    have hsymm := (contMDiffWithinAt_extChartAt_symm_target (I := M) (n := ω) z hyV).contMDiffAt
      (hopen.mem_nhds hyV)
    exact ((hcoeff (cV.symm y)).comp y hsymm).contDiffAt.analyticAt
  · intro x
    have hxV : x ∈ cV.source := (V.mem_extChartAt_source_iff z x).2 (hV x.property)
    have hcV : cV x = c z.val x.val := V.extChartAt_apply z x
    have hwx : w (c z.val x.val) = coeff x := by
      rw [← hcV]
      exact congrArg coeff (cV.left_inv hxV)
    rw [hwx]
    refine Eq.trans ?_ (congrArg (coeff x).compContinuousLinearMap
      (fixedChartTransition_fderiv_at_chart X d x.val z.val x.val))
    change pairing (s x) = ContinuousAlternatingMap.compContinuousLinearMap
      ((pairing (s x)).compContinuousLinearMap (tangentCoordChange M z.val x.val x.val))
      (tangentCoordChange M x.val z.val x.val)
    ext v
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply]
    congr 1
    funext j
    have hx := mem_extChartAt_source (I := M) x.val
    exact ((tangentCoordChange_comp (I := M) (v := v j) ⟨⟨hx, hV x.property⟩, hx⟩).trans
      (tangentCoordChange_self (I := M) hx)).symm

/-- At a point of an inherited real chart, tangent coordinate transport is the underlying real
map of the complex derivative of the ambient chart transition. -/
private theorem realOpenChart_tangentChange
    (X : Over (Spec (CommRingCat.of ℂ))) (d : ℕ) [SmoothOfRelativeDimension d X.hom]
    (U : Opens (ComplexPoint X)) (z : U) {y : Fin d → ℂ}
    (ht : y ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).target) :
    let x := (extChartAt 𝓘(ℝ, Fin d → ℂ) z).symm y
    x.val = (extChartAt 𝓘(ℂ, Fin d → ℂ) z.val).symm y ∧
      ∀ v : Fin d → ℂ, tangentCoordChange 𝓘(ℝ, Fin d → ℂ) z x x v =
        fderiv ℂ (fixedChartTransition X d x.val z.val) y v := by
  let E := Fin d → ℂ
  let Y := ComplexPoint X
  let M : ModelWithCorners ℂ E E := 𝓘(ℂ, E)
  let R : ModelWithCorners ℝ E E := 𝓘(ℝ, E)
  let c (b : Y) := extChartAt M b
  let x : U := (extChartAt R z).symm y
  have hx : x ∈ (extChartAt R z).source := (extChartAt R z).map_target ht
  have hy' : extChartAt R z x = y := (extChartAt R z).right_inv ht
  have hrchart (b : Y) : extChartAt R b = c b := by
    rw [TauCeti.extChartAt_modelWithCornersSelf_eq]
    exact (TauCeti.extChartAt_modelWithCornersSelf_eq (𝕜 := ℂ) b).symm
  have hxval : x.val = (c z.val).symm y := by
    rw [← hrchart]
    exact U.coe_extChartAt_symm_apply z ht
  refine ⟨hxval, ?_⟩
  have hambient_coord : c z.val x.val = y := by
    rw [← hrchart, ← U.extChartAt_apply z x]
    exact hy'
  have heqderiv : tangentCoordChange M z x x = tangentCoordChange M z.val x.val x.val := by
    rw [tangentCoordChange_def, tangentCoordChange_def, ModelWithCorners.range_eq_univ M,
      fderivWithin_univ, fderivWithin_univ, U.extChartAt_apply z x, hambient_coord]
    apply Filter.EventuallyEq.fderiv_eq
    have hct : extChartAt M z = extChartAt R z := by
      rw [TauCeti.extChartAt_modelWithCornersSelf_eq, TauCeti.extChartAt_modelWithCornersSelf_eq]
    have htarget : (extChartAt M z).target = chartSectionDomain X d (op U) z.val :=
      U.extChartAt_target_eq z
    have hopen : IsOpen (extChartAt M z).target :=
      htarget.symm ▸ isOpen_chartSectionDomain X d (op U) z.val
    have hty : y ∈ (extChartAt M z).target := by simpa only [hct] using ht
    filter_upwards [hopen.mem_nhds hty] with w hw
    rw [Function.comp_apply, Function.comp_apply, U.extChartAt_apply, U.coe_extChartAt_symm_apply z hw]
  intro v
  have hsource : x ∈ (chartAt E z).source := by simpa only [extChartAt_source] using hx
  rw [TauCeti.tangentCoordChange_modelWithCornersSelf_restrictScalars_apply ℝ (𝕜' := ℂ)
    ⟨hsource, mem_chart_source E x⟩, heqderiv, fixedChartTransition_fderiv_at_chart, hambient_coord]

/-- Evaluation before sheafification presents holomorphic exterior-cotangent sections locally
as holomorphic de Rham quotient sections. Its normalization is read in the native smooth charts. -/
@[blueprint "holomorphic_de_rham_presheaf_presentation"]
theorem holomorphicDeRhamPresheafPresentation
    (X : Over (Spec (CommRingCat.of ℂ))) (d a : ℕ) [SmoothOfRelativeDimension d X.hom]
    [T2Space (ComplexPoint X)] [SecondCountableTopology (ComplexPoint X)] :
    let Y := ComplexPoint X
    let J := Opens.grothendieckTopology (TopCat.of Y)
    let I := sheafCompose J (forget₂ (ModuleCat.{0} ℂ) AddCommGrpCat.{0})
    let D := dolbeaultSheafComplex (E := Fin d → ℂ) Y a
    let B := holomorphicExteriorCotangentBundle d a (E := Fin d → ℂ) (by simp) Y
    let Z := B.1
    letI : Z.IsContMDiff (modelWithCornersSelf ℂ (Fin d → ℂ)) ω := ⟨B.2.1⟩
    let G := TauCeti.holomorphicSectionSheaf 𝓘(ℂ, Fin d → ℂ)
      (⋀[ℂ]^a ((Fin d → ℂ) →L[ℂ] ℂ)) Z.Fiber
    (e : G ⟶ D.X 0) →
    (∀ (U : Opens Y) (s : G.obj.obj (op U)) (x : U) (v : Fin a → (Fin d → ℂ)),
      (e.hom.app (op U) s).val.val x v = holomorphicFormValue d a Y U s x v) →
    ∃ ρ : holomorphicDeRhamPresheaf X d a ⟶ (I.obj G).obj,
      Presheaf.IsLocallyInjective J ρ ∧ Presheaf.IsLocallySurjective J ρ ∧
      (∀ (U : Opens (TopCat.of Y)) (z : U)
        (θ : Algebra.DeRham.Form ℂ (OpenHolomorphicFunctions X d (op U)) a)
        (y : Fin d → ℂ), y ∈ chartSectionDomain X d (op U) z.val →
        y ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).target →
          TauCeti.RoughForm.inChartAt
            ((e.hom.app (op U) (ρ.app (op U) (Submodule.Quotient.mk θ))).val.val) z y =
              (chartEvaluation X d (op U) z.val a θ y).restrictScalars ℝ) := by
  classical
  dsimp only
  intro e he
  let Y := ComplexPoint X
  let J := Opens.grothendieckTopology (TopCat.of Y)
  let I := sheafCompose J (forget₂ (ModuleCat.{0} ℂ) AddCommGrpCat.{0})
  let B := holomorphicExteriorCotangentBundle d a (E := Fin d → ℂ) (by simp) Y
  let Z := B.1
  let : Z.IsContMDiff (modelWithCornersSelf ℂ (Fin d → ℂ)) ω := ⟨B.2.1⟩
  let G := TauCeti.holomorphicSectionSheaf 𝓘(ℂ, Fin d → ℂ)
    (⋀[ℂ]^a ((Fin d → ℂ) →L[ℂ] ℂ)) Z.Fiber
  let F := holomorphicDeRhamPresheaf X d a
  let c (x : Y) := extChartAt 𝓘(ℂ, Fin d → ℂ) x
  let K (U : (Opens (TopCat.of Y))ᵒᵖ) := chartEvaluationKernel X d U a
  let ev (U : (Opens (TopCat.of Y))ᵒᵖ)
      (θ : Algebra.DeRham.Form ℂ (OpenHolomorphicFunctions X d U) a) (x : U.unop) :=
    chartEvaluation X d U x.val a θ (c x.val x.val)
  let value (U : (Opens (TopCat.of Y))ᵒᵖ) (s : G.obj.obj U) (x : U.unop) :=
    holomorphicFormValue d a Y U.unop s x
  have hb {U : (Opens (TopCat.of Y))ᵒᵖ} (x : U.unop) :
      c x.val x.val ∈ chartSectionDomain X d U x.val := by
    refine ⟨(c x.val).map_source (mem_extChartAt_source x.val), ?_⟩
    change (c x.val).symm (c x.val x.val) ∈ U.unop
    rw [(c x.val).left_inv (mem_extChartAt_source x.val)]
    exact x.property
  have value_ext {U : (Opens (TopCat.of Y))ᵒᵖ} {s t : G.obj.obj U}
      (h : ∀ x, value U s x = value U t x) : s = t :=
    holomorphicFormValueInjective d a Y U.unop (funext h)
  let pairing := exteriorCotangentToAlternating (𝕜 := ℂ) (E := Fin d → ℂ) a
  let fiberValue (U : (Opens (TopCat.of Y))ᵒᵖ)
      (θ : Algebra.DeRham.Form ℂ (OpenHolomorphicFunctions X d U) a) (x : U.unop) :
      Z.Fiber x.val := pairing.symm (ev U θ x)
  let sectionOf (U : (Opens (TopCat.of Y))ᵒᵖ)
      (θ : Algebra.DeRham.Form ℂ (OpenHolomorphicFunctions X d U) a) : G.obj.obj U :=
    TauCeti.holomorphicSectionSheaf.ofContMDiff (fiberValue U θ)
      (centeredChartEvaluation_contMDiff X d a U θ)
  have hsection (U : (Opens (TopCat.of Y))ᵒᵖ)
      (θ : Algebra.DeRham.Form ℂ (OpenHolomorphicFunctions X d U) a) (x : U.unop) :
      value U (sectionOf U θ) x = ev U θ x := by
    change pairing (sectionOf U θ x) = ev U θ x
    rw [show sectionOf U θ x = fiberValue U θ x from
      TauCeti.holomorphicSectionSheaf.ofContMDiff_apply _ _ _]
    exact pairing.apply_symm_apply _
  let L (U : (Opens (TopCat.of Y))ᵒᵖ) :
      Algebra.DeRham.Form ℂ (OpenHolomorphicFunctions X d U) a →ₗ[ℂ] G.obj.obj U :=
    { toFun := sectionOf U
      map_add' := by
        intro θ η
        apply value_ext
        intro x
        change value U (sectionOf U (θ + η)) x = value U (sectionOf U θ + sectionOf U η) x
        rw [hsection]
        refine Eq.trans ?_ (holomorphicFormValue_add d a Y U.unop
          (sectionOf U θ) (sectionOf U η) x).symm
        change ev U (θ + η) x = value U (sectionOf U θ) x + value U (sectionOf U η) x
        rw [hsection, hsection]
        exact congrFun (chartEvaluation_add X d U x.val a θ η) _
      map_smul' := by
        intro r θ
        apply value_ext
        intro x
        have hs (s : G.obj.obj U) : value U (r • s) x = r • value U s x := by
          change exteriorCotangentToAlternating a ((r • s) x) =
            r • exteriorCotangentToAlternating a (s x)
          rw [TauCeti.holomorphicSectionSheaf.smul_apply]
          exact map_smul (exteriorCotangentToAlternating (E := Fin d → ℂ) a) r (s x)
        change value U (sectionOf U (r • θ)) x = value U (r • sectionOf U θ) x
        rw [hsection, hs, hsection]
        exact congrFun (map_smul (chartEvaluation X d U x.val a) r θ) _ }
  have hkernel (U : (Opens (TopCat.of Y))ᵒᵖ) : K U ≤ LinearMap.ker (L U) := by
    intro θ hθ
    apply value_ext
    intro x
    change value U (sectionOf U θ) x = holomorphicFormValue d a Y U.unop 0 x
    rw [hsection, holomorphicFormValue_zero]
    exact (mem_chartEvaluationKernel_iff X d U a θ).1 hθ x.val _ (hb x)
  let Q (U : (Opens (TopCat.of Y))ᵒᵖ) := (K U).liftQ (L U) (hkernel U)
  let φ (U : (Opens (TopCat.of Y))ᵒᵖ) : F.obj U ⟶ (I.obj G).obj.obj U :=
    AddCommGrpCat.ofHom (Q U).toAddMonoidHom
  have hφmk (U : (Opens (TopCat.of Y))ᵒᵖ)
      (θ : Algebra.DeRham.Form ℂ (OpenHolomorphicFunctions X d U) a) (x : U.unop) :
      value U (φ U (Submodule.Quotient.mk θ)) x = ev U θ x :=
    hsection U θ x
  have hφ (U V : (Opens (TopCat.of Y))ᵒᵖ) (i : U ⟶ V) :
      F.map i ≫ φ V = φ U ≫ (I.obj G).obj.map i := by
    apply AddCommGrpCat.ext
    intro q
    obtain ⟨θ, rfl⟩ := Submodule.Quotient.mk_surjective (p := K U) q
    apply value_ext
    intro x
    let x' : U.unop := Opens.inclusion (leOfHom i.unop) x
    change value V (φ V (F.map i (Submodule.Quotient.mk θ))) x =
      value V ((I.obj G).obj.map i (φ U (Submodule.Quotient.mk θ))) x
    have hres (s : G.obj.obj U) :
        value V ((I.obj G).obj.map i s) x = value U s x' := by
      let P := exteriorCotangentToAlternating (𝕜 := ℂ) (E := Fin d → ℂ) a
      exact congrArg P (TauCeti.holomorphicSectionSheaf.map_apply i s x)
    rw [hres]
    change value V (φ V (Submodule.Quotient.mk (formRestriction X d i a θ))) x =
      value U (φ U (Submodule.Quotient.mk θ)) x'
    rw [hφmk, hφmk]
    exact chartEvaluation_formRestriction X d i x.val a θ (hb x)
  let ρ : F ⟶ (I.obj G).obj := ⟨φ, fun {U V} i => hφ U V i⟩
  have hcovered (U : (Opens (TopCat.of Y))ᵒᵖ)
      (θ : Algebra.DeRham.Form ℂ (OpenHolomorphicFunctions X d U) a)
      (z : Y) (y : Fin d → ℂ) (hy : y ∈ chartSectionDomain X d U z) :
      let x : U.unop := ⟨(c z).symm y, hy.2⟩
      chartEvaluation X d U z a θ y = (ev U θ x).compContinuousLinearMap
        (fderiv ℂ (fixedChartTransition X d x.val z) y) := by
    dsimp only
    exact chartEvaluation_fixedChartTransition X d U _ z a θ hy (mem_extChartAt_source _)
  have hinj : Presheaf.IsLocallyInjective J ρ := by
    apply Presheaf.isLocallyInjective_of_injective
    intro U q r h
    obtain ⟨θ, rfl⟩ := Submodule.Quotient.mk_surjective (p := K U) q
    obtain ⟨η, rfl⟩ := Submodule.Quotient.mk_surjective (p := K U) r
    have hp (x : U.unop) : ev U θ x = ev U η x := by
      rw [← hφmk, ← hφmk]
      exact congrArg (fun s => value U s x) h
    apply (Submodule.Quotient.eq (K U)).2
    apply (mem_chartEvaluationKernel_iff X d U a _).2
    intro z y hy
    rw [chartEvaluation_sub, Pi.sub_apply, hcovered U θ z y hy, hcovered U η z y hy, hp, sub_self]
  have hsurj : Presheaf.IsLocallySurjective J ρ := by
    constructor
    intro U s
    apply (Opens.mem_grothendieckTopology _).2
    intro z hz
    let C : Opens (TopCat.of Y) := ⟨(c z).source, isOpen_extChartAt_source z⟩
    let V : Opens (TopCat.of Y) := U ⊓ C
    let i : V ⟶ U := homOfLE inf_le_left
    refine ⟨V, i, ?_, hz, mem_extChartAt_source z⟩
    have hV : (V : Set Y) ⊆ (c z).source := fun _ hx => hx.2
    let t : G.obj.obj (op V) := G.obj.map i.op s
    let zV : V := ⟨z, hz, mem_extChartAt_source z⟩
    obtain ⟨w, hw, hvalue⟩ := holomorphicSection_chartField X d a V zV hV t
    obtain ⟨q, ⟨θ, rfl, _, hθ⟩, _⟩ :=
      holomorphicDeRhamFixedChart X d V z a hV w hw
    refine ⟨Submodule.Quotient.mk θ, ?_⟩
    apply value_ext
    intro x
    change value (op V) (φ (op V) (Submodule.Quotient.mk θ)) x = value (op V) t x
    rw [hφmk]
    refine Eq.trans ?_ (hvalue x).symm
    have hx := hθ x.val _ (hb x)
    change ev (op V) θ x =
      (w (c z ((c x.val).symm (c x.val x.val)))).compContinuousLinearMap
        (fderiv ℂ (fixedChartTransition X d z x.val) (c x.val x.val)) at hx
    rw [(c x.val).left_inv (mem_extChartAt_source x.val)] at hx
    exact hx
  refine ⟨ρ, hinj, hsurj, ?_⟩
  intro U z θ y hy ht
  let R : ModelWithCorners ℝ (Fin d → ℂ) (Fin d → ℂ) := 𝓘(ℝ, Fin d → ℂ)
  let x : U := (extChartAt R z).symm y
  have hx : x ∈ (extChartAt R z).source := (extChartAt R z).map_target ht
  have hy' : extChartAt R z x = y := (extChartAt R z).right_inv ht
  obtain ⟨hxval, harg⟩ := realOpenChart_tangentChange X d U z ht
  ext v
  nth_rw 1 [← hy']
  rw [TauCeti.RoughForm.inChartAt_chart_apply _ _ hx, he]
  change value (op U) (φ (op U) (Submodule.Quotient.mk θ)) x
    (fun j => tangentCoordChange R z x x (v j)) = _
  rw [hφmk, hcovered (op U) θ z.val y hy]
  have hpt : (⟨(c z.val).symm y, hy.2⟩ : U) = x := Subtype.ext hxval.symm
  change ev (op U) θ x (fun j => tangentCoordChange R z x x (v j)) =
    ev (op U) θ ⟨(c z.val).symm y, hy.2⟩
      (fun j => fderiv ℂ (fixedChartTransition X d ((c z.val).symm y) z.val) y (v j))
  change ∀ v : Fin d → ℂ, tangentCoordChange R z x x v =
    fderiv ℂ (fixedChartTransition X d x.val z.val) y v at harg
  refine (congrArg (fun w : Fin a → (Fin d → ℂ) => ev (op U) θ x w)
    (funext fun j => harg (v j))).trans ?_
  exact (congrArg (fun t : U => ev (op U) θ t
    (fun j => fderiv ℂ (fixedChartTransition X d t.val z.val) y (v j))) hpt).symm

end HodgeAtoms
