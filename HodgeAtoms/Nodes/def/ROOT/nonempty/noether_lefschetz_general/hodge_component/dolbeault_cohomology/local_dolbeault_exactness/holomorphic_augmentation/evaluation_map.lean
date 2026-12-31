module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.dolbeault_sheaf_complex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.canonical_sheaf_analytification.holomorphic_forms_exterior_power.wedge_alternating
public import TauCeti.Geometry.Manifold.Complex.StructureSheaf.LineBundle.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.canonical_sheaf_analytification.holomorphic_forms_exterior_power.chart_frame
import TauCeti.Geometry.Manifold.ModelWithCorners.RestrictScalars.Tangent.CoordChange
import TauCeti.Geometry.Manifold.ContMDiff.RestrictScalars
import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.Geometry.Manifold.IsManifold.RestrictScalars
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.dolbeault_sheaf_complex.forms_is_sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.canonical_sheaf_analytification.holomorphic_forms_exterior_power.wedge_alternating.api

public section

open CategoryTheory TopologicalSpace Opposite
open scoped Manifold ContDiff HodgeAtoms.ExteriorPower TauCeti.ComplexManifold Topology

/-- The pointwise alternating-evaluation map into smooth forms is a sheaf morphism
and is injective on sections over each open. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.local_dolbeault_exactness.holomorphic_augmentation.evaluation_map"]
theorem HodgeAtoms.dolbeaultHolomorphicAugmentationEvaluationMap
    (n p : ℕ) (Y : Type) [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [ChartedSpace (Fin n → ℂ) Y] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω Y] :
    let B := HodgeAtoms.holomorphicExteriorCotangentBundle n p
      (E := Fin n → ℂ) (by simp) Y
    let Z := B.1
    letI : Z.IsContMDiff (modelWithCornersSelf ℂ (Fin n → ℂ)) ω := ⟨B.2.1⟩
    let G := TauCeti.holomorphicSectionSheaf 𝓘(ℂ, Fin n → ℂ)
      (⋀[ℂ]^p ((Fin n → ℂ) →L[ℂ] ℂ)) Z.Fiber
    let D := HodgeAtoms.dolbeaultSheafComplex (E := Fin n → ℂ) Y p
    ∃ eᵥ : G ⟶ D.X 0,
      (∀ (U : Opens Y) (s : G.obj.obj (op U)) (x : U) (v : Fin p → (Fin n → ℂ)),
      ((eᵥ.hom.app (op U) s).val.val x v) =
        HodgeAtoms.holomorphicFormValue n p Y U s x v)
      ∧ (∀ U : Opens Y, Function.Injective (eᵥ.hom.app (op U))) := by
  dsimp only
  let B := HodgeAtoms.holomorphicExteriorCotangentBundle n p (E := Fin n → ℂ) (by simp) Y
  let Z := B.1
  let : Z.IsContMDiff (modelWithCornersSelf ℂ (Fin n → ℂ)) ω := ⟨B.2.1⟩
  let G := TauCeti.holomorphicSectionSheaf 𝓘(ℂ, Fin n → ℂ)
    (⋀[ℂ]^p ((Fin n → ℂ) →L[ℂ] ℂ)) Z.Fiber
  let D := HodgeAtoms.dolbeaultSheafComplex (E := Fin n → ℂ) Y p
  classical
  have hval : ∀ (U : Opens Y) (s : G.obj.obj (op U)) (y : ↥U),
      HodgeAtoms.holomorphicFormValue n p Y U s y =
        HodgeAtoms.exteriorCotangentToAlternating (E := Fin n → ℂ) p
          (TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin n → ℂ)
            (⋀[ℂ]^p ((Fin n → ℂ) →L[ℂ] ℂ)) Z.Fiber s y) := by
    intro U s y
    exact HodgeAtoms.holomorphicFormValue_apply n p Y U s y
  have hcoord : ∀ (a b : Y), b ∈ (chartAt (Fin n → ℂ) a).source →
      ∀ w : ⋀[ℂ]^p ((Fin n → ℂ) →L[ℂ] ℂ),
        HodgeAtoms.exteriorCotangentToAlternating p ((Z.localTrivAt a) ⟨b, w⟩).2 =
          (HodgeAtoms.exteriorCotangentToAlternating p w).compContinuousLinearMap
            (tangentCoordChange 𝓘(ℂ, Fin n → ℂ) a b b) := by
    intro a b hb w
    let M : ModelWithCorners ℂ (Fin n → ℂ) (Fin n → ℂ) := 𝓘(ℂ, Fin n → ℂ)
    let P := Bundle.ContinuousLinearMap.vectorPrebundle (RingHom.id ℂ) (Fin n → ℂ)
      (TangentSpace M : Y → Type) ℂ (fun _ : Y => ℂ)
    have hbP : b ∈ (P.pretrivializationAt a).baseSet := ⟨hb, Set.mem_univ b⟩
    change HodgeAtoms.exteriorCotangentToAlternating p ((Z.localTrivAt a) ⟨b, w⟩).2 = _
    rw [B.2.2.2.2.2.2.2.2.2.1 a b hbP w]
    change HodgeAtoms.exteriorCotangentToAlternating p (LinearMap.toContinuousLinearMap
      (exteriorPower.map p (P.coordChange (P.pretrivialization_mem_atlas b)
        (P.pretrivialization_mem_atlas a) b).toLinearMap) w) = _
    rw [LinearMap.coe_toContinuousLinearMap']
    have hd : (show (Fin n → ℂ) →L[ℂ] (Fin n → ℂ) from
        (trivializationAt (Fin n → ℂ) (TangentSpace M : Y → Type) a).symmL ℂ b) =
        tangentCoordChange M a b b :=
      TangentBundle.symmL_trivializationAt_eq_core (I := M) hb
    rw [← hd]
    exact HodgeAtoms.exteriorPairing_preferredCoordChange p (Fin n → ℂ) Y a b hb w
  have hsmooth : ∀ (U : Opens Y) (s : G.obj.obj (op U)),
      TauCeti.IsSmoothForm 𝓘(ℝ, Fin n → ℂ) ∞
        (fun y : ↥U => (HodgeAtoms.holomorphicFormValue n p Y U s y).restrictScalars ℝ) := by
    intro U s
    refine (TauCeti.isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply).mpr ?_
    intro x v
    have hsx := (TauCeti.holomorphicSectionSheaf.contMDiff s) x
    rw [Bundle.contMDiffAt_totalSpace_iff] at hsx
    have hcoordcont : ContMDiffAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, ⋀[ℂ]^p ((Fin n → ℂ) →L[ℂ] ℂ)) ω
        (fun y : ↥U => ((Z.localTrivAt (x : Y)) ⟨(y : Y),
          TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin n → ℂ)
            (⋀[ℂ]^p ((Fin n → ℂ) →L[ℂ] ℂ)) Z.Fiber s y⟩).2) x := hsx.2
    have hgC : ContMDiffAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, ℂ) ω
        (fun y : ↥U => HodgeAtoms.exteriorCotangentToAlternating p
          (((Z.localTrivAt (x : Y)) ⟨(y : Y),
            TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin n → ℂ)
              (⋀[ℂ]^p ((Fin n → ℂ) →L[ℂ] ℂ)) Z.Fiber s y⟩).2) v) x :=
      (ContinuousAlternatingMap.apply ℂ (Fin n → ℂ) ℂ v).contMDiffAt.comp x
        ((HodgeAtoms.exteriorCotangentToAlternating (E := Fin n → ℂ)
          p).toContinuousLinearEquiv.toContinuousLinearMap.contMDiffAt.comp x hcoordcont)
    have hgR : ContMDiffAt 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, ℂ) ∞
        (fun y : ↥U => HodgeAtoms.exteriorCotangentToAlternating p
          (((Z.localTrivAt (x : Y)) ⟨(y : Y),
            TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin n → ℂ)
              (⋀[ℂ]^p ((Fin n → ℂ) →L[ℂ] ℂ)) Z.Fiber s y⟩).2) v) x := by
      have h := (ContMDiffAt.restrictScalars (𝕜 := ℝ) hgC).of_le (m := ∞) (n := ω) le_top
      simpa only [modelWithCornersSelf_restrictScalars] using h
    refine hgR.congr_of_eventuallyEq ?_
    have hlocal : ∀ᶠ y : ↥U in 𝓝 x, (y : Y) ∈ (chartAt (Fin n → ℂ) (x : Y)).source :=
      continuous_subtypeVal.continuousAt.preimage_mem_nhds
        ((chartAt (Fin n → ℂ) (x : Y)).open_source.mem_nhds
          (mem_chart_source (Fin n → ℂ) (x : Y)))
    filter_upwards [hlocal] with y hy
    have hyUext : y ∈ (extChartAt 𝓘(ℂ, Fin n → ℂ) x).source := by
      rw [TopologicalSpace.Opens.mem_extChartAt_source_iff, extChartAt_source]
      exact hy
    have hyU : y ∈ (chartAt (Fin n → ℂ) x).source := by
      rwa [extChartAt_source] at hyUext
    have heqUV : tangentCoordChange 𝓘(ℂ, Fin n → ℂ) x y y =
        tangentCoordChange 𝓘(ℂ, Fin n → ℂ) (x : Y) (y : Y) (y : Y) := by
      rw [tangentCoordChange_def, tangentCoordChange_def, ModelWithCorners.range_eq_univ,
        fderivWithin_univ, fderivWithin_univ, TopologicalSpace.Opens.extChartAt_apply]
      apply Filter.EventuallyEq.fderiv_eq
      have hw0 : extChartAt 𝓘(ℂ, Fin n → ℂ) (x : Y) (y : Y) ∈
          (extChartAt 𝓘(ℂ, Fin n → ℂ) x).target := by
        rw [← TopologicalSpace.Opens.extChartAt_apply]
        exact (extChartAt 𝓘(ℂ, Fin n → ℂ) x).map_source hyUext
      filter_upwards [(isOpen_extChartAt_target (I := 𝓘(ℂ, Fin n → ℂ)) x).mem_nhds hw0]
        with w hw
      show (extChartAt 𝓘(ℂ, Fin n → ℂ) y ∘ (extChartAt 𝓘(ℂ, Fin n → ℂ) x).symm) w =
        (extChartAt 𝓘(ℂ, Fin n → ℂ) (y : Y) ∘ (extChartAt 𝓘(ℂ, Fin n → ℂ) (x : Y)).symm) w
      rw [Function.comp_apply, Function.comp_apply, U.extChartAt_apply,
        U.coe_extChartAt_symm_apply x hw]
    have hsymm : ∀ j : Fin p,
        ((trivializationAt (Fin n → ℂ) (TangentSpace 𝓘(ℝ, Fin n → ℂ)) x).symmL ℝ y) (v j) =
          tangentCoordChange 𝓘(ℂ, Fin n → ℂ) (x : Y) (y : Y) (y : Y) (v j) := by
      intro j
      have h1 : ((trivializationAt (Fin n → ℂ) (TangentSpace 𝓘(ℝ, Fin n → ℂ)) x).symmL ℝ y)
            (v j) =
          tangentCoordChange 𝓘(ℝ, Fin n → ℂ) x y y (v j) :=
        congrArg (fun L : (Fin n → ℂ) →L[ℝ] (Fin n → ℂ) => L (v j))
          (TangentBundle.symmL_trivializationAt_eq_core (I := 𝓘(ℝ, Fin n → ℂ)) hyU)
      rw [h1, TauCeti.tangentCoordChange_modelWithCornersSelf_restrictScalars_apply ℝ
        (𝕜' := ℂ) ⟨hyU, mem_chart_source (Fin n → ℂ) y⟩ (v j), heqUV]
    have hcoordy := hcoord (x : Y) (y : Y) hy
      (TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin n → ℂ)
        (⋀[ℂ]^p ((Fin n → ℂ) →L[ℂ] ℂ)) Z.Fiber s y)
    show (HodgeAtoms.holomorphicFormValue n p Y U s y).restrictScalars ℝ
        ((trivializationAt (Fin n → ℂ) (TangentSpace 𝓘(ℝ, Fin n → ℂ)) x).symmL ℝ y ∘ v) =
      HodgeAtoms.exteriorCotangentToAlternating p
        (((Z.localTrivAt (x : Y)) ⟨(y : Y),
          TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin n → ℂ)
            (⋀[ℂ]^p ((Fin n → ℂ) →L[ℂ] ℂ)) Z.Fiber s y⟩).2) v
    rw [ContinuousAlternatingMap.coe_restrictScalars, hval U s y]
    have hcomp : ((trivializationAt (Fin n → ℂ) (TangentSpace 𝓘(ℝ, Fin n → ℂ)) x).symmL ℝ y ∘ v) =
        tangentCoordChange 𝓘(ℂ, Fin n → ℂ) (x : Y) (y : Y) (y : Y) ∘ v :=
      funext fun j => hsymm j
    refine Eq.trans (congrArg _ hcomp) ?_
    rw [← ContinuousAlternatingMap.compContinuousLinearMap_apply, ← hcoordy]
  have htypePt : ∀ w : (Fin n → ℂ) [⋀^Fin p]→L[ℂ] ℂ,
      (w.restrictScalars ℝ).IsOfType (Complex.I • ContinuousLinearMap.id ℝ (Fin n → ℂ)) p 0 := by
    intro w
    rw [ContinuousAlternatingMap.isOfType_iff]
    refine ⟨rfl, ?_⟩
    ext v
    rw [ContinuousLinearMap.alternatingDerivation_apply]
    simp only [smul_apply, ContinuousLinearMap.id_apply,
      ContinuousAlternatingMap.coe_restrictScalars,
      ContinuousAlternatingMap.map_update_smul, Function.update_eq_self]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    simp only [nsmul_eq_mul, smul_eq_mul, Nat.cast_zero, sub_zero]
    ring
  have htype : ∀ (U : Opens Y) (s : G.obj.obj (op U)),
      (⟨fun y : ↥U => (HodgeAtoms.holomorphicFormValue n p Y U s y).restrictScalars ℝ,
        (hsmooth U s).mem_smoothBundleForms⟩ :
        TauCeti.SmoothForm 𝓘(ℝ, Fin n → ℂ) ↥U ℂ (p + 0)) ∈
      (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin n → ℂ) ↥U).typeForms
        (F := ℂ) p 0 := by
    intro U s
    rw [TauCeti.SmoothAlmostComplexStructure.mem_typeForms,
      TauCeti.SmoothForm.isOfType_iff_forall]
    refine ⟨rfl, fun x => ?_⟩
    rw [TauCeti.SmoothAlmostComplexStructure.toEndomorphism_ofComplexManifold]
    exact htypePt _
  let elem (U : Opens Y) (s : G.obj.obj (op U)) :
      (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin n → ℂ) ↥U).typeForms
        (F := ℂ) p 0 :=
    ⟨⟨fun y => (HodgeAtoms.holomorphicFormValue n p Y U s y).restrictScalars ℝ,
      (hsmooth U s).mem_smoothBundleForms⟩, htype U s⟩
  have elem_ext : ∀ {U : Opens Y}
      {α β : (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold
        (Fin n → ℂ) ↥U).typeForms (F := ℂ) p 0},
      (∀ (y : ↥U) (v : Fin p → Fin n → ℂ), α.val.val y v = β.val.val y v) → α = β := by
    intro U α β h
    apply Subtype.ext
    apply Subtype.ext
    funext y
    ext v
    exact h y v
  let lin : ∀ U : Opens Y, G.obj.obj (op U) →ₗ[ℂ]
      (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin n → ℂ) ↥U).typeForms
        (F := ℂ) p 0 := fun U =>
    { toFun := elem U
      map_add' := by
        intro s t
        apply elem_ext
        intro y v
        show HodgeAtoms.holomorphicFormValue n p Y U (s + t) y v =
          HodgeAtoms.holomorphicFormValue n p Y U s y v +
            HodgeAtoms.holomorphicFormValue n p Y U t y v
        exact congrArg (fun F => F v) (HodgeAtoms.holomorphicFormValue_add n p Y U s t y)
      map_smul' := by
        intro c s
        apply elem_ext
        intro y v
        show HodgeAtoms.holomorphicFormValue n p Y U (c • s) y v =
          c • HodgeAtoms.holomorphicFormValue n p Y U s y v
        rw [hval U (c • s) y, hval U s y, TauCeti.holomorphicSectionSheaf.smul_apply]
        exact congrArg (fun F : (Fin n → ℂ) [⋀^Fin p]→L[ℂ] ℂ => F v)
          (map_smul (HodgeAtoms.exteriorCotangentToAlternating (E := Fin n → ℂ) p) c _) }
  let eᵥ : G ⟶ D.X 0 :=
    ⟨⟨fun U => ModuleCat.ofHom (lin U.unop), by
      intro U V i
      apply ModuleCat.hom_ext
      ext s
      apply elem_ext
      intro x v
      have hmap := HodgeAtoms.dolbeaultFormsPresheaf_map_value (E := Fin n → ℂ) Y p 0
        U.unop V.unop (leOfHom i.unop) (elem U.unop s) x
      have hL : HodgeAtoms.holomorphicFormValue n p Y V.unop (G.obj.map i s) x v =
          HodgeAtoms.holomorphicFormValue n p Y U.unop s
            ⟨(x : Y), leOfHom i.unop x.property⟩ v := by
        rw [hval V.unop (G.obj.map i s) x,
          hval U.unop s ⟨(x : Y), leOfHom i.unop x.property⟩,
          TauCeti.holomorphicSectionSheaf.map_apply]
      exact hL.trans (congrFun (congrArg DFunLike.coe hmap) v).symm⟩⟩
  have hpoint : ∀ (U : Opens Y) (s : G.obj.obj (op U)) (x : ↥U) (v : Fin p → Fin n → ℂ),
      ((eᵥ.hom.app (op U) s).val.val x v) =
        HodgeAtoms.holomorphicFormValue n p Y U s x v := by
    intro U s x v
    show (HodgeAtoms.holomorphicFormValue n p Y U s x).restrictScalars ℝ v =
      HodgeAtoms.holomorphicFormValue n p Y U s x v
    rw [ContinuousAlternatingMap.coe_restrictScalars]
  refine ⟨eᵥ, hpoint, ?_⟩
  intro U s t h
  apply HodgeAtoms.holomorphicFormValueInjective n p Y U
  funext x
  ext v
  rw [← hpoint U s x v, ← hpoint U t x v, h]

end
