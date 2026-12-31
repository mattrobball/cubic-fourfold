module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.dolbeault_sheaf_complex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.canonical_sheaf_analytification.holomorphic_forms_exterior_power.wedge_alternating
public import TauCeti.Geometry.Manifold.Complex.StructureSheaf.LineBundle.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.canonical_sheaf_analytification.holomorphic_forms_exterior_power.chart_frame
import TauCeti.Geometry.Manifold.DifferentialForm.Dolbeault.Opens.Basic
import TauCeti.Analysis.Complex.Wirtinger.Forms
import TauCeti.Geometry.Manifold.DifferentialForm.Opens.ModelSpace
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Geometry.Manifold.ModelWithCorners.RestrictScalars.Basic
import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.canonical_sheaf_analytification.holomorphic_forms_exterior_power.wedge_alternating.api
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.dolbeault_sheaf_complex.api
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.dolbeault_sheaf_complex.differential.api

public section

open CategoryTheory TopologicalSpace Opposite Filter
open scoped Manifold ContDiff Topology HodgeAtoms.ExteriorPower TauCeti.ComplexManifold

/-- The alternating evaluation of any holomorphic exterior-cotangent section is killed by
`∂̄`. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.local_dolbeault_exactness.holomorphic_augmentation.holomorphic_to_kernel"]
theorem HodgeAtoms.dolbeaultHolomorphicAugmentationHolomorphicToKernel
    (n p : ℕ) (Y : Type) [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [ChartedSpace (Fin n → ℂ) Y] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω Y] :
    let B := HodgeAtoms.holomorphicExteriorCotangentBundle n p
      (E := Fin n → ℂ) (by simp) Y
    let Z := B.1
    letI : Z.IsContMDiff (modelWithCornersSelf ℂ (Fin n → ℂ)) ω := ⟨B.2.1⟩
    let G := TauCeti.holomorphicSectionSheaf 𝓘(ℂ, Fin n → ℂ)
      (⋀[ℂ]^p ((Fin n → ℂ) →L[ℂ] ℂ)) Z.Fiber
    let D := HodgeAtoms.dolbeaultSheafComplex (E := Fin n → ℂ) Y p
    (eᵥ : G ⟶ D.X 0) →
    (∀ (U : Opens Y) (s : G.obj.obj (op U)) (x : U) (v : Fin p → (Fin n → ℂ)),
      ((eᵥ.hom.app (op U) s).val.val x v) =
        HodgeAtoms.holomorphicFormValue n p Y U s x v)
    → (∀ (U : Opens Y) (s : G.obj.obj (op U)),
        (D.d 0 1).hom.app (op U) (eᵥ.hom.app (op U) s) = 0) := by
  intro B Z G D eᵥ hev U s
  -- The differential of the Dolbeault sheaf complex on an open is `delBarType`.
  have hred : (D.d 0 1).hom.app (op U) (eᵥ.hom.app (op U) s) =
      (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin n → ℂ) ↥U).delBarType
        (F := ℂ) p 0 (eᵥ.hom.app (op U) s) := by
    rw [show D.d 0 1 =
        HodgeAtoms.dolbeaultSheafDifferential (E := Fin n → ℂ) Y p 0 from
      HodgeAtoms.dolbeaultSheafComplex_d (E := Fin n → ℂ) Y p 0]
    exact HodgeAtoms.dolbeaultSheafDifferential_apply Y p 0 U _
  rw [hred]
  -- Pointwise vanishing of `∂̄α`.
  have hpoint : ∀ (x₀ : ↥U) (w : Fin (p + 1) → (Fin n → ℂ)),
      (((TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin n → ℂ) ↥U).delBar
        ((eᵥ.hom.app (op U) s).val)).val x₀) w = 0 := by
    intro x₀ w
    let c : OpenPartialHomeomorph Y (Fin n → ℂ) := chartAt (Fin n → ℂ) x₀.val
    have hc : c ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin n → ℂ) ω Y :=
      IsManifold.chart_mem_maximalAtlas _
    have hx₀c : x₀.val ∈ c.source := mem_chart_source _ _
    let U' : Opens Y := U ⊓ ⟨c.source, c.open_source⟩
    have hU'c : (U' : Set Y) ⊆ c.source := fun y hy => hy.2
    have hU'U : U' ≤ U := inf_le_left
    -- The normalized chart form of the restricted section is holomorphic.
    let pairing : (⋀[ℂ]^p ((Fin n → ℂ) →L[ℂ] ℂ)) ≃L[ℂ]
        ((Fin n → ℂ) [⋀^Fin p]→L[ℂ] ℂ) :=
      (HodgeAtoms.exteriorCotangentToAlternating (E := Fin n → ℂ) p).toContinuousLinearEquiv
    have hcoords : ∀ (x y : Y), y ∈ (chartAt (Fin n → ℂ) x).source →
        ∀ w' : ⋀[ℂ]^p ((Fin n → ℂ) →L[ℂ] ℂ),
        pairing ((Z.localTrivAt x) ⟨y, w'⟩).2 =
          (pairing w').compContinuousLinearMap
            ((trivializationAt (Fin n → ℂ) (TangentSpace 𝓘(ℂ, Fin n → ℂ) : Y → Type)
              x).symmL ℂ y) := by
      intro x y hy w'
      let P := Bundle.ContinuousLinearMap.vectorPrebundle (RingHom.id ℂ) (Fin n → ℂ)
        (TangentSpace 𝓘(ℂ, Fin n → ℂ) : Y → Type) ℂ (fun _ : Y => ℂ)
      have hxP : y ∈ (P.pretrivializationAt x).baseSet := ⟨hy, Set.mem_univ y⟩
      change HodgeAtoms.exteriorCotangentToAlternating p ((Z.localTrivAt x) ⟨y, w'⟩).2 = _
      rw [B.2.2.2.2.2.2.2.2.2.1 x y hxP w']
      change HodgeAtoms.exteriorCotangentToAlternating p
        (LinearMap.toContinuousLinearMap (exteriorPower.map p
          (P.coordChange (P.pretrivialization_mem_atlas y)
            (P.pretrivialization_mem_atlas x) y).toLinearMap) w') = _
      rw [LinearMap.coe_toContinuousLinearMap']
      exact HodgeAtoms.exteriorPairing_preferredCoordChange p (Fin n → ℂ) Y x y hy w'
    let s' : G.obj.obj (op U') := G.obj.map (homOfLE hU'U).op s
    let N : ↥U' → (Fin n → ℂ) [⋀^Fin p]→L[ℂ] ℂ := fun y =>
      (pairing (TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin n → ℂ)
        (⋀[ℂ]^p ((Fin n → ℂ) →L[ℂ] ℂ)) Z.Fiber s' y)).compContinuousLinearMap
        (mfderiv 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) c.symm (c y.val))
    have hreg : ContMDiff 𝓘(ℂ, Fin n → ℂ)
        𝓘(ℂ, (Fin n → ℂ) [⋀^Fin p]→L[ℂ] ℂ) ω N := by
      have hs' : ContMDiff 𝓘(ℂ, Fin n → ℂ)
          (𝓘(ℂ, Fin n → ℂ).prod 𝓘(ℂ, ⋀[ℂ]^p ((Fin n → ℂ) →L[ℂ] ℂ))) ω
          (fun y : ↥U' => Bundle.TotalSpace.mk' _ y.val
            (TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin n → ℂ)
              (⋀[ℂ]^p ((Fin n → ℂ) →L[ℂ] ℂ)) Z.Fiber s' y)) :=
        TauCeti.holomorphicSectionSheaf.contMDiff s'
      exact (HodgeAtoms.chartExteriorFormRegularity n p Y Z pairing hcoords c hc U' hU'c
        (fun y => TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin n → ℂ)
          (⋀[ℂ]^p ((Fin n → ℂ) →L[ℂ] ℂ)) Z.Fiber s' y)).mp hs'
    -- The chart domain in the model space and the inverse-chart map.
    let V : Opens (Fin n → ℂ) := ⟨{z | z ∈ c.target ∧ c.symm z ∈ U}, by
      have heq : {z : Fin n → ℂ | z ∈ c.target ∧ c.symm z ∈ U} =
          c '' (c.source ∩ (U : Set Y)) := by
        ext z
        constructor
        · rintro ⟨hz, hzi⟩
          exact ⟨c.symm z, ⟨c.mapsTo_symm hz, hzi⟩, c.right_inv hz⟩
        · rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩
          exact ⟨c.map_source hy1, by rw [c.left_inv hy1]; exact hy2⟩
      rw [heq]
      exact c.isOpen_image_of_subset_source (c.open_source.inter U.2) Set.inter_subset_left⟩
    let g : ↥V → ↥U := fun z => ⟨c.symm z.val, z.property.2⟩
    let g' : ↥V → ↥U' := fun z => ⟨c.symm z.val, ⟨z.property.2, c.mapsTo_symm z.property.1⟩⟩
    have hcsymm : ∀ z : ↥V, MDifferentiableAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ)
        (c.symm : (Fin n → ℂ) → Y) z.val :=
      fun z => (contMDiffAt_symm_of_mem_maximalAtlas hc z.property.1).mdifferentiableAt
        (by simp)
    have hvalV : ∀ z : ↥V, MDifferentiableAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ)
        (Subtype.val : ↥V → (Fin n → ℂ)) z :=
      fun z => (contMDiff_subtypeVal (I := 𝓘(ℂ, Fin n → ℂ)) (n := ω) z).mdifferentiableAt
        (by simp)
    have hvalU : ∀ z : ↥U, MDifferentiableAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ)
        (Subtype.val : ↥U → Y) z :=
      fun z => (contMDiff_subtypeVal (I := 𝓘(ℂ, Fin n → ℂ)) (n := ω) z).mdifferentiableAt
        (by simp)
    have hgdiff : MDifferentiable 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) g := by
      intro z
      rw [← TauCeti.Manifold.mdifferentiableAt_subtype_val_comp_iff]
      change MDifferentiableAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ)
        (fun z : ↥V => c.symm z.val) z
      exact ((contMDiffAt_symm_of_mem_maximalAtlas hc z.property.1).mdifferentiableAt
        (by simp)).comp z (hvalV z)
    have hg'diff : MDifferentiable 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) g' := by
      intro z
      rw [← TauCeti.Manifold.mdifferentiableAt_subtype_val_comp_iff]
      change MDifferentiableAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ)
        (fun z : ↥V => c.symm z.val) z
      exact ((contMDiffAt_symm_of_mem_maximalAtlas hc z.property.1).mdifferentiableAt
        (by simp)).comp z (hvalV z)
    have hgcont : ContMDiff 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) ∞ g := by
      have h := ((hgdiff.contMDiff (n := ω)).restrictScalars ℝ).of_le (m := ∞) (by simp)
      simpa only [modelWithCornersSelf_restrictScalars] using h
    have hgpseudo : TauCeti.IsPseudoholomorphic
        (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin n → ℂ) ↥V)
        (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin n → ℂ) ↥U) g :=
      TauCeti.isPseudoholomorphic_ofComplexManifold_iff.mpr hgdiff
    -- The differential of `g` is the differential of the inverse chart.
    have hgderiv : ∀ (y : ↥V) (v : Fin n → ℂ),
        mfderiv 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) g y v =
          mfderiv 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) (c.symm : (Fin n → ℂ) → Y) y.val v := by
      intro y v
      have h1 := mfderiv_comp y (g := (Subtype.val : ↥U → Y)) (f := g)
        (hvalU (g y)) (hgdiff y)
      have h2 := mfderiv_comp y (g := (c.symm : (Fin n → ℂ) → Y))
        (f := (Subtype.val : ↥V → (Fin n → ℂ))) (hcsymm y) (hvalV y)
      have hfun : (Subtype.val : ↥U → Y) ∘ g =
          (c.symm : (Fin n → ℂ) → Y) ∘ (Subtype.val : ↥V → (Fin n → ℂ)) := rfl
      rw [hfun] at h1
      have e1 : mfderiv 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ)
            ((c.symm : (Fin n → ℂ) → Y) ∘ (Subtype.val : ↥V → (Fin n → ℂ))) y v =
          mfderiv 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) g y v := by
        rw [h1]
        exact TauCeti.Manifold.mfderiv_subtype_val_apply (g y)
          (mfderiv 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) g y v)
      have e2 : mfderiv 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ)
            ((c.symm : (Fin n → ℂ) → Y) ∘ (Subtype.val : ↥V → (Fin n → ℂ))) y v =
          mfderiv 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) (c.symm : (Fin n → ℂ) → Y) y.val v := by
        rw [h2]
        exact congrArg (mfderiv 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ)
          (c.symm : (Fin n → ℂ) → Y) y.val)
          (TauCeti.Manifold.mfderiv_subtype_val_apply y v)
      exact e1.symm.trans e2
    have hgderivℝ : ∀ (y : ↥V) (v : Fin n → ℂ),
        mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) g y v =
          mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) (c.symm : (Fin n → ℂ) → Y) y.val v := by
      intro y v
      rw [MDifferentiableAt.mfderiv_modelWithCornersSelf_restrictScalars_apply
          (R := ℝ) (hf := hgdiff y) v,
        MDifferentiableAt.mfderiv_modelWithCornersSelf_restrictScalars_apply
          (R := ℝ) (hf := hcsymm y) v]
      exact hgderiv y v
    -- Coefficients of the pulled-back form are holomorphic.
    let βt := TauCeti.SmoothAlmostComplexStructure.mpullbackType hgcont hgpseudo p 0
      (eᵥ.hom.app (op U) s)
    have hcoeff : ∀ (y : ↥V) (v : Fin p → (Fin n → ℂ)),
        βt.val.val y v = N (g' y) v := by
      intro y v
      have step1 : βt.val.val y v =
          ((eᵥ.hom.app (op U) s).val).val (g y) (fun j => mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) g y (v j)) := by
        rw [show βt.val = TauCeti.SmoothForm.mpullback g hgcont
            ((eᵥ.hom.app (op U) s).val) from
          TauCeti.SmoothAlmostComplexStructure.coe_mpullbackType hgcont hgpseudo p 0 _]
        exact TauCeti.SmoothForm.mpullback_apply g hgcont ((eᵥ.hom.app (op U) s).val) y v
      have step2 : ((eᵥ.hom.app (op U) s).val).val (g y) (fun j => mfderiv 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ)
            (c.symm : (Fin n → ℂ) → Y) y.val (v j)) =
          pairing (TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin n → ℂ)
            (⋀[ℂ]^p ((Fin n → ℂ) →L[ℂ] ℂ)) Z.Fiber s' (g' y))
            (fun j => mfderiv 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ)
              (c.symm : (Fin n → ℂ) → Y) y.val (v j)) := by
        refine (hev U s (g y) _).trans ?_
        have h1 : HodgeAtoms.holomorphicFormValue n p Y U s (g y)
            (fun j => mfderiv 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ)
              (c.symm : (Fin n → ℂ) → Y) y.val (v j)) =
          pairing (TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin n → ℂ)
            (⋀[ℂ]^p ((Fin n → ℂ) →L[ℂ] ℂ)) Z.Fiber s (g y))
            (fun j => mfderiv 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ)
              (c.symm : (Fin n → ℂ) → Y) y.val (v j)) :=
        DFunLike.congr_fun (HodgeAtoms.holomorphicFormValue_apply n p Y U s (g y)) _
        have h2 : TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin n → ℂ)
            (⋀[ℂ]^p ((Fin n → ℂ) →L[ℂ] ℂ)) Z.Fiber s' (g' y) =
          TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin n → ℂ)
            (⋀[ℂ]^p ((Fin n → ℂ) →L[ℂ] ℂ)) Z.Fiber s (g y) :=
          TauCeti.holomorphicSectionSheaf.map_apply _ _ _
        exact h1.trans (congrArg (fun w => pairing w _) h2.symm)
      have step3 : N (g' y) v =
          pairing (TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin n → ℂ)
            (⋀[ℂ]^p ((Fin n → ℂ) →L[ℂ] ℂ)) Z.Fiber s' (g' y))
            (fun j => mfderiv 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ)
              (c.symm : (Fin n → ℂ) → Y) y.val (v j)) := by
        change (pairing (TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin n → ℂ)
            (⋀[ℂ]^p ((Fin n → ℂ) →L[ℂ] ℂ)) Z.Fiber s' (g' y))).compContinuousLinearMap
          (mfderiv 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) (c.symm : (Fin n → ℂ) → Y)
            (c (g' y).val)) v = _
        have hL : mfderiv 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) (c.symm : (Fin n → ℂ) → Y)
            (c (g' y).val) =
          mfderiv 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) (c.symm : (Fin n → ℂ) → Y) y.val := by
          show mfderiv 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) (c.symm : (Fin n → ℂ) → Y)
              (c (c.symm y.val)) = _
          rw [c.right_inv y.property.1]
        rw [hL]
        rfl
      calc βt.val.val y v =
            ((eᵥ.hom.app (op U) s).val).val (g y) (fun j => mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) g y (v j)) :=
          step1
        _ = ((eᵥ.hom.app (op U) s).val).val (g y) (fun j => mfderiv 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ)
              (c.symm : (Fin n → ℂ) → Y) y.val (v j)) := by
          congr 1
          funext j
          rw [hgderivℝ y (v j),
            MDifferentiableAt.mfderiv_modelWithCornersSelf_restrictScalars_apply
              (R := ℝ) (hf := hcsymm y) (v j)]
        _ = pairing (TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin n → ℂ)
              (⋀[ℂ]^p ((Fin n → ℂ) →L[ℂ] ℂ)) Z.Fiber s' (g' y))
              (fun j => mfderiv 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ)
                (c.symm : (Fin n → ℂ) → Y) y.val (v j)) := step2
        _ = N (g' y) v := step3.symm
    -- Flat vanishing of `∂̄` of the pullback.
    obtain ⟨Θ, hΘdiff, hΘ⟩ := βt.val.isSmoothForm.exists_contDiffOn_opens
    have hcoeffdiff : ∀ (z : ↥V) (v : Fin p → (Fin n → ℂ)),
        DifferentiableAt ℂ (fun y : Fin n → ℂ => Θ y v) z.val := by
      intro z v
      rw [← mdifferentiableAt_iff_differentiableAt,
        ← TauCeti.Manifold.mdifferentiableAt_comp_subtype_val_iff]
      have hN : MDifferentiableAt 𝓘(ℂ, Fin n → ℂ)
          𝓘(ℂ, (Fin n → ℂ) [⋀^Fin p]→L[ℂ] ℂ) (fun y : ↥V => N (g' y)) z :=
        (hreg.mdifferentiable (by simp) (g' z)).comp z (hg'diff z)
      have hev2 : MDifferentiableAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, ℂ)
          (fun y : ↥V => N (g' y) v) z :=
        ((ContinuousAlternatingMap.apply ℂ (Fin n → ℂ) ℂ v).mdifferentiableAt).comp z hN
      change MDifferentiableAt 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, ℂ) (fun y : ↥V => Θ y.val v) z
      refine hev2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
      show Θ y.val v = N (g' y) v
      rw [← hΘ y]
      exact hcoeff y v
    have hflat : (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin n → ℂ)
        ↥V).delBar βt.val = 0 := by
      apply Subtype.ext
      funext z
      rw [TauCeti.SmoothForm.delBar_eq_alternatizeUncurryFin_of_opens βt.val hΘ z]
      ext v
      have hΘdiffAt : DifferentiableAt ℝ Θ z.val :=
        (hΘdiff.differentiableOn (by simp)).differentiableAt (V.2.mem_nhds z.property)
      rw [TauCeti.alternatizeUncurryFin_complexAntilinearPartL_fderiv_apply hΘdiffAt v]
      apply Finset.sum_eq_zero
      intro i _
      rw [DifferentiableAt.conjWirtingerDeriv_eq_zero (hcoeffdiff z (i.removeNth v))]
      simp
    -- Lift the vanishing back to `x₀`.
    let z₀ : ↥V := ⟨c x₀.val, ⟨c.map_source hx₀c, by
      rw [c.left_inv hx₀c]; exact x₀.property⟩⟩
    have hgz₀ : g z₀ = x₀ := Subtype.ext (c.left_inv hx₀c)
    have hzero : TauCeti.SmoothForm.mpullback g hgcont
        ((TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin n → ℂ) ↥U).delBar
          ((eᵥ.hom.app (op U) s).val))
        = 0 := by
      rw [TauCeti.SmoothAlmostComplexStructure.mpullback_delBar _ hgcont hgpseudo,
        ← TauCeti.SmoothAlmostComplexStructure.coe_mpullbackType hgcont hgpseudo p 0
          (eᵥ.hom.app (op U) s)]
      exact hflat
    have hval : (TauCeti.SmoothForm.mpullback g hgcont
        ((TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin n → ℂ) ↥U).delBar
          ((eᵥ.hom.app (op U) s).val))).val z₀
        (fun i => mfderiv 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) c x₀.val (w i)) = 0 := by
      rw [hzero]
      rfl
    have hval := (TauCeti.SmoothForm.mpullback_apply g hgcont _ z₀
      (fun i => mfderiv 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) c x₀.val (w i))).symm.trans hval
    rw [hgz₀] at hval
    obtain ⟨hinv, -, -⟩ := HodgeAtoms.chartTransitionDifferentials (Fin n → ℂ) Y c hc U' hU'c
    have hdi : ∀ i, mfderiv 𝓘(ℝ, Fin n → ℂ) 𝓘(ℝ, Fin n → ℂ) g z₀
        (mfderiv 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) c x₀.val (w i)) = w i := by
      intro i
      refine (hgderivℝ z₀ _).trans ?_
      refine (MDifferentiableAt.mfderiv_modelWithCornersSelf_restrictScalars_apply
        (R := ℝ) (hf := hcsymm z₀) _).trans ?_
      have h := DFunLike.congr_fun
        (hinv ⟨x₀.val, ⟨x₀.property, hx₀c⟩⟩).1 (w i)
      show mfderiv 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) (c.symm : (Fin n → ℂ) → Y) (c x₀.val)
          (mfderiv 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) c x₀.val (w i)) = w i
      exact h
    convert hval using 1
    congr 1
    funext i
    exact (hdi i).symm
  -- Extensionality for smooth forms.
  apply Subtype.ext
  refine (TauCeti.SmoothAlmostComplexStructure.coe_delBarType
    (J := TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin n → ℂ) ↥U) p 0
    (eᵥ.hom.app (op U) s)).trans ?_
  show (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold (Fin n → ℂ) ↥U).delBar
    ((eᵥ.hom.app (op U) s).val) = 0
  apply Subtype.ext
  funext x₀
  ext w
  exact hpoint x₀ w

end
