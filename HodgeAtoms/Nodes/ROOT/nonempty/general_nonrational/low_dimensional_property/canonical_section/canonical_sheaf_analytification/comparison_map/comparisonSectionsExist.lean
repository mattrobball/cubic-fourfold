module

public import HodgeAtoms.Nodes.def.general_analytic_line_bundle_of_invertible_sheaf
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.holomorphic_form_sheaf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.functorial_line_bundle_analytification.pointwise_evaluation_sheaf_morphism
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.canonical_sheaf_analytification.holomorphic_forms_exterior_power.chart_frame
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold.jacobian_manifold_charts_public.separated_analytic_points_t2
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.holomorphic_form_sheaf_public.holomorphicFormSheaf
public import Mathlib.CategoryTheory.FintypeCat
public import Mathlib.CategoryTheory.Limits.Shapes.Preorder.HasIterationOfShape
public import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
public import Mathlib.Topology.Sheaves.Abelian
import TauCeti.Geometry.Manifold.ExtChartAt

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace
open scoped Manifold ContDiff HodgeAtoms.ExteriorPower

namespace HodgeAtoms

/-- The Jacobian-chart construction of holomorphic differential sections, together with
pointwise uniqueness, is the first step of the comparison-map proof. -/
theorem comparisonSectionsExist
    (Y : Over (Spec ↧ℂ)) (m : ℕ)
    [IsSeparated Y.hom] [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom]
    [SmoothOfRelativeDimension m Y.hom] :
    let f : TopCat.of (AlgebraicGeometry.ComplexPoint Y) ⟶ Y.left.toTopCat :=
      TopCat.ofHom ⟨Point.underlying,
        AlgebraicGeometry.ComplexPoint.continuous_underlying_to_zariski Y⟩
    letI : (Opens.map f).IsContinuous (Opens.grothendieckTopology Y.left)
        (Opens.grothendieckTopology (TopCat.of (AlgebraicGeometry.ComplexPoint Y))) := by
      apply Functor.isContinuous_of_coverPreserving
      · exact compatiblePreserving_opens_map f
      · exact coverPreserving_opens_map f
    let φ_comm := Classical.choose (exists_pointwiseEvaluationSheafMorphism Y m)
    let φ_Y : Y.left.ringCatSheaf ⟶
        ((Opens.map f).sheafPushforwardContinuous RingCat
          (Opens.grothendieckTopology Y.left)
          (Opens.grothendieckTopology (TopCat.of (AlgebraicGeometry.ComplexPoint Y)))).obj
          ((sheafCompose _ (forget₂ CommRingCat RingCat)).obj
            (TauCeti.holomorphicStructureSheaf
              (modelWithCornersSelf ℂ (Fin m → ℂ)) (AlgebraicGeometry.ComplexPoint Y))) :=
      (sheafCompose _ (forget₂ CommRingCat RingCat)).map φ_comm
    letI : (PresheafOfModules.pushforward φ_Y.hom).IsRightAdjoint :=
      PresheafOfModules.instIsRightAdjointPushforward _
    letI : (SheafOfModules.pushforward φ_Y).IsRightAdjoint :=
      SheafOfModules.instIsRightAdjointPushforward φ_Y
    let L := AlgebraicGeometry.Scheme.relativeDifferentials ℂ Y.left
    letI : T2Space (AlgebraicGeometry.ComplexPoint Y) := separated_analytic_points_t2 Y
    letI : SecondCountableTopology (AlgebraicGeometry.ComplexPoint Y) :=
      generalAnalyticLineBundle_finite_type_second_countable Y
    let Z := (holomorphicExteriorCotangentBundle m 1
      (E := Fin m → ℂ) (by simp) (AlgebraicGeometry.ComplexPoint Y)).1
    letI : Z.IsContMDiff (modelWithCornersSelf ℂ (Fin m → ℂ)) ω :=
      ⟨(holomorphicExteriorCotangentBundle m 1
        (E := Fin m → ℂ) (by simp) (AlgebraicGeometry.ComplexPoint Y)).2.1⟩
    letI : FiniteDimensional ℂ ((Fin m → ℂ) [⋀^Fin 1]→L[ℂ] ℂ) :=
      finiteDimensionalContinuousAlternatingMap ℂ (Fin m → ℂ) ℂ (Fin 1)
    ∃ s : ∀ (V : Y.left.Opens) (g : Γ(Y.left, V)) (W : Opens (AlgebraicGeometry.ComplexPoint Y)),
        ((W : Set (AlgebraicGeometry.ComplexPoint Y)) ⊆ Point.overOpen V) →
        (holomorphicFormSheaf m 1 (AlgebraicGeometry.ComplexPoint Y)).val.obj (op W),
      (∀ (V : Y.left.Opens) (g : Γ(Y.left, V)) (W : Opens (AlgebraicGeometry.ComplexPoint Y))
        (hW : ((W : Set (AlgebraicGeometry.ComplexPoint Y)) ⊆ Point.overOpen V))
        (z : W) (v : Fin 1 → (Fin m → ℂ)),
        (exteriorCotangentToAlternating (E := Fin m → ℂ) 1
          (TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin m → ℂ)
            (⋀[ℂ]^1 ((Fin m → ℂ) →L[ℂ] ℂ)) Z.Fiber (s V g W hW) z)) v =
        mfderiv 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, ℂ) (Point.evaluate V g) z.val (v 0)) ∧
      (∀ (V : Y.left.Opens) (g : Γ(Y.left, V)) (W : Opens (AlgebraicGeometry.ComplexPoint Y))
        (hW : ((W : Set (AlgebraicGeometry.ComplexPoint Y)) ⊆ Point.overOpen V))
        (s' : (holomorphicFormSheaf m 1 (AlgebraicGeometry.ComplexPoint Y)).val.obj (op W)),
        (∀ (z : W) (v : Fin 1 → (Fin m → ℂ)),
          (exteriorCotangentToAlternating (E := Fin m → ℂ) 1
            (TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin m → ℂ)
              (⋀[ℂ]^1 ((Fin m → ℂ) →L[ℂ] ℂ)) Z.Fiber s' z)) v =
          mfderiv 𝓘(ℂ, Fin m → ℂ) 𝓘(ℂ, ℂ) (Point.evaluate V g) z.val (v 0)) →
        s' = s V g W hW) := by
  classical
  let X := AlgebraicGeometry.ComplexPoint Y
  let : T2Space X := separated_analytic_points_t2 Y
  let : SecondCountableTopology X :=
    generalAnalyticLineBundle_finite_type_second_countable Y
  let E := Fin m → ℂ
  let J : ModelWithCorners ℂ E E := 𝓘(ℂ, E)
  let Jc : ModelWithCorners ℂ ℂ ℂ := 𝓘(ℂ, ℂ)
  let Wₑ := ⋀[ℂ]^1 ((Fin m → ℂ) →L[ℂ] ℂ)
  let Zcore := (holomorphicExteriorCotangentBundle m 1 (E := Fin m → ℂ) (by simp) X).1
  let eLin := exteriorCotangentToAlternating (𝕜 := ℂ) (E := Fin m → ℂ) 1
  let alt (V : Y.left.Opens) (g : Γ(Y.left, V)) (z : X) : E [⋀^Fin 1]→L[ℂ] ℂ :=
    ContinuousAlternatingMap.ofSubsingleton ℂ E ℂ (0 : Fin 1)
      (mfderiv J Jc (Point.evaluate V g) z)
  let fiber (V : Y.left.Opens) (g : Γ(Y.left, V)) (W : Opens X)
      (_hW : (W : Set X) ⊆ Point.overOpen V) (z : W) : Zcore.Fiber z.val :=
    eLin.symm (alt V g z.val)
  have hsmooth (V : Y.left.Opens) (g : Γ(Y.left, V)) (W : Opens X)
      (hW : (W : Set X) ⊆ Point.overOpen V) :
      ContMDiff J (J.prod 𝓘(ℂ, Wₑ)) ω
        (fun z : W => Bundle.TotalSpace.mk' Wₑ (z : X) (fiber V g W hW z)) := by
    intro z0
    let c := chartAt E (z0 : X)
    have hc : c ∈ IsManifold.maximalAtlas J ω X :=
      IsManifold.chart_mem_maximalAtlas (z0 : X)
    let O : Opens X := W ⊓ ⟨c.source, c.open_source⟩
    have hO : (O : Set X) ⊆ c.source := fun y hy => hy.2
    have hz0 : (z0 : X) ∈ (O : Set X) := ⟨z0.property, mem_chart_source E (z0 : X)⟩
    let pairing : Wₑ ≃L[ℂ] (E [⋀^Fin 1]→L[ℂ] ℂ) := eLin.toContinuousLinearEquiv
    let P := Bundle.ContinuousLinearMap.vectorPrebundle (RingHom.id ℂ) E
      (TangentSpace J : X → Type) ℂ (fun _ : X => ℂ)
    have hcoords (x y : X) (hy : y ∈ (chartAt E x).source) (w : Wₑ) :
        pairing ((Zcore.localTrivAt x) ⟨y, w⟩).2 =
          (pairing w).compContinuousLinearMap
            ((trivializationAt E (TangentSpace J : X → Type) x).symmL ℂ y) := by
      have hyP : y ∈ (P.pretrivializationAt x).baseSet := ⟨hy, Set.mem_univ y⟩
      rw [(holomorphicExteriorCotangentBundle m 1 (E := Fin m → ℂ) (by simp) X).2.2.2.2.2.2.2.2.2.1
        x y hyP w]
      change pairing (LinearMap.toContinuousLinearMap (exteriorPower.map 1
        (P.coordChange (P.pretrivialization_mem_atlas y)
          (P.pretrivialization_mem_atlas x) y).toLinearMap) w) = _
      rw [LinearMap.coe_toContinuousLinearMap']
      exact exteriorPairing_preferredCoordChange 1 E X x y hy w
    let sO : (y : O) → Wₑ := fun y => fiber V g W hW ⟨y.1, y.2.1⟩
    have hreg := chartExteriorFormRegularity m 1 X Zcore pairing hcoords c hc O hO
    have hOsec : ContMDiff J (J.prod 𝓘(ℂ, Wₑ)) ω
        (fun y : O => Bundle.TotalSpace.mk' Wₑ (E := Zcore.Fiber) (y : X) (sO y)) := by
      refine (hreg sO).mpr ?_
      let φ : E → ℂ := fun v => Point.evaluate V g (c.symm v)
      have hevalAt (z : X) (hz : z ∈ Point.overOpen V) :
          ContMDiffAt J Jc ω (Point.evaluate V g) z := by
        rw [contMDiffAt_iff_source]
        have hzsource := ComplexPoint.mem_localChart_source Y m z
        have ha := ComplexPoint.analyticAt_localChart_symm_evaluate Y m z
          ((ComplexPoint.localChart Y m z).map_source hzsource) V g
          (by
            rw [(ComplexPoint.localChart Y m z).left_inv hzsource]
            exact hz)
        have hm : ContMDiffAt J Jc ω
            (fun v => Point.evaluate V g ((ComplexPoint.localChart Y m z).symm v))
            ((ComplexPoint.localChart Y m z) z) := ha.contDiffAt.contMDiffAt
        have hchart : extChartAt J z =
            (ComplexPoint.localChart Y m z).toPartialEquiv := by
          simp only [J, extChartAt, OpenPartialHomeomorph.extend,
            modelWithCornersSelf_partialEquiv, PartialEquiv.trans_refl]
          rfl
        rw [hchart]
        exact hm.contMDiffWithinAt
      have hmodel (f : E → ℂ) (z : E) :
          (show E →L[ℂ] ℂ from mfderiv J Jc f z) = fderiv ℂ f z :=
        mfderiv_eq_fderiv.trans (by ext v; rfl)
      have hcomp (L : E →L[ℂ] ℂ) (A : E →L[ℂ] E) :
          (ContinuousAlternatingMap.ofSubsingleton ℂ E ℂ (0 : Fin 1) L).compContinuousLinearMap
              A =
            ContinuousAlternatingMap.ofSubsingleton ℂ E ℂ (0 : Fin 1) (L.comp A) := by
        ext v
        rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
        rfl
      have hwrap : ContMDiff 𝓘(ℂ, E →L[ℂ] ℂ) 𝓘(ℂ, E [⋀^Fin 1]→L[ℂ] ℂ) ω
          (ContinuousAlternatingMap.ofSubsingleton ℂ E ℂ (0 : Fin 1)) :=
        (contMDiff_iff_contDiff).mpr
          (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℂ) (E := E) (F := ℂ)
            (0 : Fin 1)).toContinuousLinearMap.contDiff
      have hφderiv : ContMDiff J 𝓘(ℂ, E →L[ℂ] ℂ) ω
          (fun y : O => fderiv ℂ φ (c y)) := by
        intro y
        have hy : (y : X) ∈ c.source := hO y.property
        have ha : AnalyticAt ℂ φ (c y) :=
          ComplexPoint.analyticAt_localChart_symm_evaluate Y m (z0 : X)
            (c.map_source hy) V g (by
              change c.symm (c y) ∈ Point.overOpen V
              rw [c.left_inv hy]
              exact hW y.property.1)
        have hdiff := (ha.contDiffAt (n := ω)).fderiv_right (m := ω) (by simp)
        have hcY := (contMDiffAt_of_mem_maximalAtlas hc hy).comp y
          (contMDiff_subtypeVal (I := J) (n := ω) y)
        exact hdiff.contMDiffAt.comp y hcY
      have hEq (y : O) :
          (pairing (sO y)).compContinuousLinearMap (mfderiv J J c.symm (c y)) =
            ContinuousAlternatingMap.ofSubsingleton ℂ E ℂ (0 : Fin 1)
              (fderiv ℂ φ (c y)) := by
        have hy : (y : X) ∈ c.source := hO y.property
        have hyV : (y : X) ∈ Point.overOpen V := hW y.property.1
        let L : E →L[ℂ] ℂ := mfderiv J Jc (Point.evaluate V g) (y : X)
        let A : E →L[ℂ] E := mfderiv J J c.symm (c y)
        have hpair : pairing (sO y) =
            ContinuousAlternatingMap.ofSubsingleton ℂ E ℂ (0 : Fin 1) L := by
          change eLin (eLin.symm (alt V g y.val)) = _
          exact eLin.apply_symm_apply _
        have hchain : (show E →L[ℂ] ℂ from mfderiv J Jc φ (c y)) = L.comp A := by
          have hc' : (show E →L[ℂ] ℂ from mfderiv J Jc φ (c y)) =
              (show E →L[ℂ] ℂ from mfderiv J Jc (Point.evaluate V g) (c.symm (c y))).comp A :=
            mfderiv_comp_of_eq
              (f := (c.symm : E → X)) (g := Point.evaluate V g) (x := c y)
              ((hevalAt (y : X) hyV).mdifferentiableAt (by simp))
              ((contMDiffAt_symm_of_mem_maximalAtlas hc (c.map_source hy)).mdifferentiableAt
                (by simp))
              (c.left_inv hy)
          exact hc'.trans
            (congrArg (fun z => (show E →L[ℂ] ℂ from mfderiv J Jc (Point.evaluate V g) z).comp A)
              (c.left_inv hy))
        change (pairing (sO y)).compContinuousLinearMap A = _
        rw [hpair, hcomp]
        congr 1
        exact hchain.symm.trans (hmodel φ (c y))
      intro y
      exact (hwrap.comp hφderiv y).congr_of_eventuallyEq (Filter.Eventually.of_forall hEq)
    have hlift := (contDiffWithinAt_localInvariantProp (I := J)
      (I' := J.prod 𝓘(ℂ, Wₑ)) ω).liftPropAt_iff_comp_inclusion
        (f := fun w : W => Bundle.TotalSpace.mk' Wₑ (w : X) (fiber V g W hW w))
        (inf_le_left : O ≤ W) ⟨(z0 : X), hz0⟩
    exact hlift.mpr (hOsec ⟨(z0 : X), hz0⟩)
  let s : ∀ (V : Y.left.Opens) (g : Γ(Y.left, V)) (W : Opens X),
      ((W : Set X) ⊆ Point.overOpen V) →
        (holomorphicFormSheaf m 1 X).val.obj (op W) :=
    fun V g W hW =>
      TauCeti.holomorphicSectionSheaf.ofContMDiff (fiber V g W hW) (hsmooth V g W hW)
  refine ⟨s, ?_, ?_⟩
  · intro V g W hW z v
    have hto := TauCeti.holomorphicSectionSheaf.ofContMDiff_apply
      (fiber V g W hW) (hsmooth V g W hW) z
    dsimp only [s] at *
    rw [hto]
    rw [LinearEquiv.apply_symm_apply]
    dsimp only [alt]
    rfl
  · intro V g W hW s' hs'
    apply TauCeti.holomorphicSectionSheaf.ext
    intro z
    apply eLin.injective
    ext v
    have hto := TauCeti.holomorphicSectionSheaf.ofContMDiff_apply
      (fiber V g W hW) (hsmooth V g W hW) z
    rw [hs' z v]
    dsimp only [s]
    rw [hto, LinearEquiv.apply_symm_apply]
    dsimp only [alt]
    rfl

end HodgeAtoms
