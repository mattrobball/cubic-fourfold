module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.holomorphic_form_sheaf
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.functorial_line_bundle_analytification.invertible_pullback_holomorphic_line_bundle.holomorphic_section_sheaf
import HodgeAtoms.Nodes.«def».«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.holomorphic_exterior_bundle.concept_holomorphic_exterior_cotangent_bundle
public import HodgeAtoms.Nodes.«def».«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.holomorphic_exterior_bundle.concept_holomorphic_exterior_cotangent_bundle_public.normedAddCommGroup
public import Mathlib.Algebra.Category.Ring.Adjunctions
public import Mathlib.CategoryTheory.FintypeCat
public import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
import Mathlib.RingTheory.Flat.Basic
public import Mathlib.Topology.Sheaves.Abelian
import TauCeti.Topology.VectorBundle.Pullback

@[expose] public section

open scoped Manifold ContDiff HodgeAtoms.ExteriorPower
open CategoryTheory TopologicalSpace Opposite Bundle

namespace HodgeAtoms

/-- The chart differentials are inverse on the chart, and their representations in the
tangent bundle charts are holomorphic. -/
theorem chartTransitionDifferentials
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (Y : Type) [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ω Y]
    (c : OpenPartialHomeomorph Y E) (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℂ, E) ω Y)
    (V : Opens Y) (hV : (V : Set Y) ⊆ c.source) :
    let J : ModelWithCorners ℂ E E := 𝓘(ℂ, E)
    let e (x : Y) := trivializationAt E (TangentSpace J : Y → Type) x
    let dc (y : Y) : E →L[ℂ] E := mfderiv J J c y
    let di (y : Y) : E →L[ℂ] E := mfderiv J J c.symm (c y)
    (∀ y : V, (di y).comp (dc y) = ContinuousLinearMap.id ℂ E ∧
      (dc y).comp (di y) = ContinuousLinearMap.id ℂ E) ∧
    (∀ x : V, ContMDiffAt J 𝓘(ℂ, E →L[ℂ] E) ω
      (fun y : V => (dc y).comp ((e x).symmL ℂ y)) x) ∧
    (∀ x : V, ContMDiffAt J 𝓘(ℂ, E →L[ℂ] E) ω
      (fun y : V => ((e x).continuousLinearMapAt ℂ y).comp (di y)) x) := by
  let J : ModelWithCorners ℂ E E := 𝓘(ℂ, E)
  let e (x : Y) := trivializationAt E (TangentSpace J : Y → Type) x
  let S (x y : Y) : E →L[ℂ] E := (e x).symmL ℂ y
  let L (x y : Y) : E →L[ℂ] E := (e x).continuousLinearMapAt ℂ y
  let dc (y : Y) : E →L[ℂ] E := mfderiv J J c y
  let di (y : Y) : E →L[ℂ] E := mfderiv J J c.symm (c y)
  have hc₁ : c ∈ IsManifold.maximalAtlas J 1 Y :=
    IsManifold.maximalAtlas_subset_of_le (by simp : (1 : ℕ∞ω) ≤ ω) hc
  have hrange : Set.range (J : E → E) = Set.univ := by simp [J]
  have hinv (y : V) : (di y).comp (dc y) = ContinuousLinearMap.id ℂ E ∧
      (dc y).comp (di y) = ContinuousLinearMap.id ℂ E := by
    have h₁ := mfderivWithin_extend_symm_comp_mfderiv_extend' hc₁ (hV y.property)
    have h₂ := mfderiv_extend_comp_mfderivWithin_extend_symm' hc₁
      (y := y.val) (by rw [c.extend_source]; exact hV y.property)
    rw [hrange, mfderivWithin_univ] at h₁ h₂
    exact ⟨h₁, h₂⟩
  have hlocal (x : V) : ∀ᶠ y : V in nhds x, (y : Y) ∈ (chartAt E (x : Y)).source :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds
      ((chartAt E (x : Y)).open_source.mem_nhds (mem_chart_source E (x : Y)))
  have hmodel (f : E → E) (z : E) :
      (show E →L[ℂ] E from mfderiv J J f z) = fderiv ℂ f z :=
    mfderiv_eq_fderiv.trans (by ext v; rfl)
  have hd (x : V) : ContMDiffAt J 𝓘(ℂ, E →L[ℂ] E) ω
      (fun y : V => (dc y).comp (S x y)) x := by
    let a := chartAt E (x : Y)
    have ha := IsManifold.chart_mem_maximalAtlas (I := J) (n := ω) (x : Y)
    have hx : x.val ∈ a.source := mem_chart_source E x.val
    have h := (contMDiffAt_of_mem_maximalAtlas hc (hV x.property)).comp_of_eq
      (contMDiffAt_symm_of_mem_maximalAtlas ha (a.map_source hx)) (a.left_inv hx)
    have hdiff := h.contDiffAt.fderiv_right (m := ω) (by simp)
    have haV := (contMDiffAt_of_mem_maximalAtlas ha hx).comp x
      (contMDiff_subtype_val (I := J) (n := ω) x)
    apply (hdiff.contMDiffAt.comp x haV).congr_of_eventuallyEq
    filter_upwards [hlocal x] with y hy
    have hs : S x y = mfderiv J J a.symm (a y) := by
      have h' := TangentBundle.symmL_trivializationAt (I := J) hy
      rw [hrange, mfderivWithin_univ] at h'
      exact h'
    change (dc y).comp (S x y) = fderiv ℂ (c ∘ a.symm) (a y)
    have hchain := mfderiv_comp_of_eq (f := (a.symm : E → Y)) (g := (c : Y → E))
      ((contMDiffAt_of_mem_maximalAtlas hc (hV y.property)).mdifferentiableAt (by simp))
      ((contMDiffAt_symm_of_mem_maximalAtlas ha (a.map_source hy)).mdifferentiableAt (by simp))
      (a.left_inv hy)
    let da : E →L[ℂ] E := mfderiv J J a.symm (a y)
    have hchain' : (show E →L[ℂ] E from mfderiv J J (c ∘ a.symm) (a y)) =
        (dc (a.symm (a y))).comp da := hchain
    exact (congrArg (fun g : E →L[ℂ] E => (dc y).comp g) hs).trans
      ((congrArg (fun z : Y => (dc z).comp da) (a.left_inv hy).symm).trans
        (hchain'.symm.trans (hmodel (c ∘ a.symm) (a y))))
  have hi (x : V) : ContMDiffAt J 𝓘(ℂ, E →L[ℂ] E) ω
      (fun y : V => (L x y).comp (di y)) x := by
    let a := chartAt E (x : Y)
    have ha := IsManifold.chart_mem_maximalAtlas (I := J) (n := ω) (x : Y)
    have h := (contMDiffAt_of_mem_maximalAtlas ha (mem_chart_source E x.val)).comp_of_eq
      (contMDiffAt_symm_of_mem_maximalAtlas hc (c.map_source (hV x.property)))
      (c.left_inv (hV x.property))
    have hdiff := h.contDiffAt.fderiv_right (m := ω) (by simp)
    have hcV := (contMDiffAt_of_mem_maximalAtlas hc (hV x.property)).comp x
      (contMDiff_subtype_val (I := J) (n := ω) x)
    apply (hdiff.contMDiffAt.comp x hcV).congr_of_eventuallyEq
    filter_upwards [hlocal x] with y hy
    have hl : L x y = mfderiv J J a y :=
      TangentBundle.continuousLinearMapAt_trivializationAt (I := J) hy
    change (L x y).comp (di y) = fderiv ℂ (a ∘ c.symm) (c y)
    have hchain := mfderiv_comp_of_eq (f := (c.symm : E → Y)) (g := (a : Y → E))
      ((contMDiffAt_of_mem_maximalAtlas ha hy).mdifferentiableAt (by simp))
      ((contMDiffAt_symm_of_mem_maximalAtlas hc (c.map_source (hV y.property))).mdifferentiableAt
        (by simp))
      (c.left_inv (hV y.property))
    calc
      _ = (show E →L[ℂ] E from mfderiv J J a y).comp (di y) :=
        congrArg (fun g : E →L[ℂ] E => g.comp (di y)) hl
      _ = (show E →L[ℂ] E from mfderiv J J a (c.symm (c y))).comp (di y) :=
        congrArg (fun z : Y => (show E →L[ℂ] E from mfderiv J J a z).comp (di y))
          (c.left_inv (hV y.property)).symm
      _ = (show E →L[ℂ] E from mfderiv J J (a ∘ c.symm) (c y)) := hchain.symm
      _ = fderiv ℂ (a ∘ c.symm) (c y) := hmodel _ _
  exact ⟨hinv, hd, hi⟩

/-- In preferred cotangent charts the exterior pairing carries changes of coordinates
to precomposition by the inverse tangent fibre coordinate. -/
theorem exteriorPairing_preferredCoordChange
    (p : ℕ) (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (Y : Type) [TopologicalSpace Y] [ChartedSpace E Y] [IsManifold 𝓘(ℂ, E) ω Y]
    (x y : Y) (hy : y ∈ (chartAt E x).source) (w : ⋀[ℂ]^p (E →L[ℂ] ℂ)) :
    let J : ModelWithCorners ℂ E E := 𝓘(ℂ, E)
    let P := Bundle.ContinuousLinearMap.vectorPrebundle (RingHom.id ℂ) E
      (TangentSpace J : Y → Type) ℂ (fun _ : Y => ℂ)
    let e := trivializationAt E (TangentSpace J : Y → Type) x
    exteriorCotangentToAlternating p
      (exteriorPower.map p
        (P.coordChange (P.pretrivialization_mem_atlas y)
          (P.pretrivialization_mem_atlas x) y).toLinearMap w) =
      (exteriorCotangentToAlternating p w).compContinuousLinearMap (e.symmL ℂ y) := by
  intro J P e
  apply exteriorPairingTransitionPrecomposition p (e.symmL ℂ y) _ _
    (exteriorCotangentToAlternating p)
    (exteriorCotangentToAlternating_ιMulti_apply p)
  intro φ
  have hx' : y ∈ (P.pretrivializationAt x).baseSet := ⟨hy, Set.mem_univ y⟩
  have hg := LinearMap.congr_fun
    (cotangentCoordChangeFromPreferred (E := E) Y
      ⟨P.pretrivializationAt x, P.pretrivialization_mem_atlas x⟩ y hx') φ
  change P.coordChange (P.pretrivialization_mem_atlas y)
    (P.pretrivialization_mem_atlas x) y φ = ((P.pretrivializationAt x) ⟨y, φ⟩).2 at hg
  rw [hg]
  change (Pretrivialization.continuousLinearMap (RingHom.id ℂ) e
    (Bundle.Trivial.trivialization Y ℂ) ⟨y, φ⟩).2 = _
  rw [Pretrivialization.continuousLinearMap_apply]
  simp only [Bundle.Trivial.continuousLinearMapAt_trivialization]
  ext
  rfl

/-- A section is holomorphic exactly when its alternating form in chart coordinates is holomorphic. -/
theorem chartExteriorFormRegularity
    (n p : ℕ) (Y : Type) [TopologicalSpace Y]
    [ChartedSpace (Fin n → ℂ) Y] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω Y]
    {ι : Type} (Z : VectorBundleCore ℂ Y (⋀[ℂ]^p ((Fin n → ℂ) →L[ℂ] ℂ)) ι)
    (pairing : (⋀[ℂ]^p ((Fin n → ℂ) →L[ℂ] ℂ)) ≃L[ℂ] ((Fin n → ℂ) [⋀^Fin p]→L[ℂ] ℂ))
    (hcoords : ∀ (x y : Y) (_hy : y ∈ (chartAt (Fin n → ℂ) x).source)
      (w : ⋀[ℂ]^p ((Fin n → ℂ) →L[ℂ] ℂ)),
      pairing ((Z.localTrivAt x) ⟨y, w⟩).2 = (pairing w).compContinuousLinearMap
        ((trivializationAt (Fin n → ℂ) (TangentSpace 𝓘(ℂ, Fin n → ℂ) : Y → Type) x).symmL ℂ y))
    (c : OpenPartialHomeomorph Y (Fin n → ℂ))
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin n → ℂ) ω Y)
    (V : Opens Y) (hV : (V : Set Y) ⊆ c.source) :
    let E := Fin n → ℂ
    let J : ModelWithCorners ℂ E E := 𝓘(ℂ, E)
    let W := E [⋀^Fin p]→L[ℂ] ℂ
    let Wₑ := ⋀[ℂ]^p (E →L[ℂ] ℂ)
    ∀ s : V → Wₑ,
      ContMDiff J (J.prod 𝓘(ℂ, Wₑ)) ω
        (fun y : V => TotalSpace.mk' Wₑ (E := Z.Fiber) y.val (s y)) ↔
      ContMDiff J 𝓘(ℂ, W) ω (fun y : V => (pairing (s y)).compContinuousLinearMap
          (mfderiv J J c.symm (c y))) := by
  classical
  let E := Fin n → ℂ
  let J : ModelWithCorners ℂ E E := 𝓘(ℂ, E)
  let W := E [⋀^Fin p]→L[ℂ] ℂ
  let Wₑ := ⋀[ℂ]^p (E →L[ℂ] ℂ)
  let e (x : Y) := trivializationAt E (TangentSpace J : Y → Type) x
  let S (x y : Y) : E →L[ℂ] E := (e x).symmL ℂ y
  let L (x y : Y) : E →L[ℂ] E := (e x).continuousLinearMapAt ℂ y
  let dc (y : Y) : E →L[ℂ] E := mfderiv J J c y
  let di (y : Y) : E →L[ℂ] E := mfderiv J J c.symm (c y)
  have hlocal (x : V) : ∀ᶠ y : V in nhds x, (y : Y) ∈ (chartAt E (x : Y)).source :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds
      ((chartAt E (x : Y)).open_source.mem_nhds (mem_chart_source E (x : Y)))
  obtain ⟨hinv, hd, hi⟩ := chartTransitionDifferentials E Y c hc V hV
  -- In chart coordinates, holomorphic forms are holomorphic maps to the model fibre.
  have hregular (s : V → Wₑ) :
      ContMDiff J (J.prod 𝓘(ℂ, Wₑ)) ω
        (fun y : V => TotalSpace.mk' Wₑ (E := Z.Fiber) y.val (s y)) ↔
      ContMDiff J 𝓘(ℂ, W) ω (fun y : V => (pairing (s y)).compContinuousLinearMap (di y)) := by
    constructor
    · intro hs x
      have hs' := (contMDiffAt_totalSpace_iff.mp (hs x)).2
      apply ((hi x).compContinuousLinearMapCLM.clm_apply
        (pairing.toContinuousLinearMap.contMDiff.contMDiffAt.comp x hs')).congr_of_eventuallyEq
      filter_upwards [hlocal x] with y hy
      have h := hcoords x y hy (s y)
      change (pairing (s y)).compContinuousLinearMap (di y) =
        ContinuousAlternatingMap.compContinuousLinearMap
          (pairing (Z.localTrivAt x.val ⟨y.val, s y⟩).2)
          ((L x y).comp (di y))
      rw [h]
      ext v
      change pairing (s y) (fun j => di y (v j)) = pairing (s y) (fun j => S x y (L x y (di y (v j))))
      congr 1
      funext j
      exact ((e x).symmL_continuousLinearMapAt (R := ℂ) hy (di y (v j))).symm
    · intro hs x
      refine contMDiffAt_totalSpace_iff.mpr ⟨contMDiff_subtype_val (I := J) (n := ω) x, ?_⟩
      apply (pairing.symm.toContinuousLinearMap.contMDiff.contMDiffAt.comp x
        ((hd x).compContinuousLinearMapCLM.clm_apply (hs x))).congr_of_eventuallyEq
      filter_upwards [hlocal x] with y hy
      apply pairing.injective
      simp only [Function.comp_apply, ContinuousLinearEquiv.coe_coe, pairing.apply_symm_apply]
      change pairing (Z.localTrivAt x.val ⟨y.val, s y⟩).2 =
        ((pairing (s y)).compContinuousLinearMap (di y)).compContinuousLinearMap ((dc y).comp (S x y))
      rw [hcoords x y hy]
      ext v
      change pairing (s y) (fun j => S x y (v j)) = pairing (s y) (fun j => di y (dc y (S x y (v j))))
      congr 1
      funext j
      exact (congrArg (fun f : E →L[ℂ] E => f (S x y (v j))) (hinv y).1).symm
  exact hregular

/-- Construct the determinant frame from analytic coordinates for the holomorphic section
module of a bundle. The scalar ring `R` is the ring of holomorphic functions on `V`,
and `M` is the value over `V` of `HodgeAtoms.holomorphicSectionSheaf`, with its
pointwise module action. -/
theorem chartFrameFromCoordinates
    (n p : ℕ) (Y : Type) [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [ChartedSpace (Fin n → ℂ) Y] [IsManifold 𝓘(ℂ, Fin n → ℂ) ω Y]
    {ι : Type} (Z : VectorBundleCore ℂ Y (⋀[ℂ]^p ((Fin n → ℂ) →L[ℂ] ℂ)) ι)
    [Z.IsContMDiff 𝓘(ℂ, Fin n → ℂ) ω]
    (pairing : (⋀[ℂ]^p ((Fin n → ℂ) →L[ℂ] ℂ)) ≃L[ℂ] ((Fin n → ℂ) [⋀^Fin p]→L[ℂ] ℂ))
    (hvanish : n < p → ∀ w : ⋀[ℂ]^p ((Fin n → ℂ) →L[ℂ] ℂ), w = 0)
    (c : OpenPartialHomeomorph Y (Fin n → ℂ)) (V : Opens Y)
    (hinv : let E := Fin n → ℂ
      let J : ModelWithCorners ℂ E E := 𝓘(ℂ, E)
      ∀ y : V, (mfderiv J J c.symm (c y)).comp (mfderiv J J c y) = ContinuousLinearMap.id ℂ E ∧
        (mfderiv J J c y).comp (mfderiv J J c.symm (c y)) = ContinuousLinearMap.id ℂ E)
    (hregular : let E := Fin n → ℂ
      let J : ModelWithCorners ℂ E E := 𝓘(ℂ, E)
      let W := E [⋀^Fin p]→L[ℂ] ℂ
      let Wₑ := ⋀[ℂ]^p (E →L[ℂ] ℂ)
      ∀ s : V → Wₑ, ContMDiff J (J.prod 𝓘(ℂ, Wₑ)) ω
        (fun y : V => TotalSpace.mk' Wₑ (E := Z.Fiber) y.val (s y)) ↔
        ContMDiff J 𝓘(ℂ, W) ω (fun y : V => (pairing (s y)).compContinuousLinearMap
          (mfderiv J J c.symm (c y)))) :
    let R := ((sheafCompose (Opens.grothendieckTopology Y)
      (forget₂ CommRingCat RingCat)).obj (TauCeti.holomorphicStructureSheaf 𝓘(ℂ, Fin n → ℂ) Y)).obj.obj (op V)
    let M := (HodgeAtoms.holomorphicSectionSheaf n Y (⋀[ℂ]^p ((Fin n → ℂ) →L[ℂ] ℂ)) ι Z).val.obj (op V)
    ∃ B : Module.Basis (Set.powersetCard (Fin n) p) R M,
      (∀ (I : Set.powersetCard (Fin n) p) (y : V) (v : Fin p → (Fin n → ℂ)),
        (pairing
          (TauCeti.holomorphicSectionSheaf.toFun 𝓘(ℂ, Fin n → ℂ)
            (⋀[ℂ]^p ((Fin n → ℂ) →L[ℂ] ℂ)) Z.Fiber (B I) y)) v =
          Matrix.det (Matrix.of fun k l : Fin p =>
            (show Fin n → ℂ from
              mfderiv 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin n → ℂ) c y.val (v l))
              ((I : Finset (Fin n)).orderEmbOfFin (Set.powersetCard.card_eq I) k))) ∧
      (n < p → Subsingleton M) := by
  classical
  dsimp only
  let E := Fin n → ℂ
  let J : ModelWithCorners ℂ E E := 𝓘(ℂ, E)
  let W := E [⋀^Fin p]→L[ℂ] ℂ
  let Wₑ := ⋀[ℂ]^p (E →L[ℂ] ℂ)
  let : FiniteDimensional ℂ W := finiteDimensionalContinuousAlternatingMap ℂ E ℂ (Fin p)
  let R := ((sheafCompose (Opens.grothendieckTopology Y)
    (forget₂ CommRingCat RingCat)).obj (TauCeti.holomorphicStructureSheaf J Y)).obj.obj (op V)
  let M := (HodgeAtoms.holomorphicSectionSheaf n Y Wₑ ι Z).val.obj (op V)
  let A := Set.powersetCard (Fin n) p
  have hzero (hnp : n < p) : Subsingleton M := by
    constructor
    intro s t
    apply TauCeti.holomorphicSectionSheaf.ext
    intro y
    change TauCeti.holomorphicSectionSheaf.toFun J Wₑ Z.Fiber s y =
      TauCeti.holomorphicSectionSheaf.toFun J Wₑ Z.Fiber t y
    exact (hvanish hnp _).trans (hvanish hnp _).symm
  let b₀ := Pi.basisFun ℂ (Fin n)
  let b : Module.Basis A ℂ W := (b₀.exteriorPower p).dualBasis.map
    (exteriorPower.continuousAlternatingMapLinearEquiv ℂ E p ℂ).symm
  have hb (i : A) (v : Fin p → E) :
      b i v = Matrix.det (Matrix.of fun k l : Fin p =>
        v l ((i : Finset (Fin n)).orderEmbOfFin (Set.powersetCard.card_eq i) k)) := by
    rw [show b i = (exteriorPower.continuousAlternatingMapLinearEquiv ℂ E p ℂ).symm
      ((b₀.exteriorPower p).dualBasis i) from Module.Basis.map_apply _ _ _,
      exteriorPower.continuousAlternatingMapLinearEquiv_symm_apply,
      Module.Basis.dualBasis_apply, exteriorPower.basis_repr_apply,
      exteriorPower.ιMultiDual_apply_ιMulti, ← Matrix.det_transpose]
    congr 1
  let dc (y : Y) : E →L[ℂ] E := mfderiv J J c y
  let di (y : Y) : E →L[ℂ] E := mfderiv J J c.symm (c y)
  let coords := b.equivFun.toContinuousLinearEquiv
  let eval (f : R) (y : V) : ℂ := TauCeti.holomorphicStructureSheaf.toFun J Y (op V) f y
  let value (s : M) (y : V) : Wₑ := TauCeti.holomorphicSectionSheaf.toFun J Wₑ Z.Fiber s y
  let form (s : M) (y : V) : W := pairing (value s y)
  let normalize (s : M) (y : V) : W := (form s y).compContinuousLinearMap (di y)
  have hanalytic (s : M) : ContMDiff J 𝓘(ℂ, W) ω (normalize s) :=
    (hregular (value s)).mp (TauCeti.holomorphicSectionSheaf.contMDiff s)
  let encode (s : M) (i : A) : R := TauCeti.holomorphicStructureSheaf.ofContMDiff
    (fun y => coords (normalize s y) i)
    ((contMDiff_pi_module_iff.mp (coords.toContinuousLinearMap.contMDiff.comp (hanalytic s))) i)
  let assemble (f : A → R) (y : V) : W := coords.symm (fun i => eval (f i) y)
  have hassemble (f : A → R) : ContMDiff J 𝓘(ℂ, W) ω (assemble f) :=
    coords.symm.toContinuousLinearMap.contMDiff.comp
      (contMDiff_pi_module_iff.mpr fun i => TauCeti.holomorphicStructureSheaf.contMDiff (f i))
  have hnormalize (w : W) (y : V) :
      (w.compContinuousLinearMap (dc y)).compContinuousLinearMap (di y) = w := by
    ext v
    change w (fun j => dc y (di y (v j))) = w v
    congr 1
    funext j
    exact congrArg (fun f : E →L[ℂ] E => f (v j)) (hinv y).2
  have hdenormalize (w : W) (y : V) :
      (w.compContinuousLinearMap (di y)).compContinuousLinearMap (dc y) = w := by
    ext v
    change w (fun j => di y (dc y (v j))) = w v
    congr 1
    funext j
    exact congrArg (fun f : E →L[ℂ] E => f (v j)) (hinv y).1
  let decode (f : A → R) : M :=
    TauCeti.holomorphicSectionSheaf.ofContMDiff
      (fun y => pairing.symm ((assemble f y).compContinuousLinearMap (dc y)))
      ((hregular _).mpr (by
        change ContMDiff J 𝓘(ℂ, W) ω (fun y : V =>
          (pairing (pairing.symm ((assemble f y).compContinuousLinearMap (dc y)))).compContinuousLinearMap
            (di y))
        simpa only [ContinuousLinearEquiv.apply_symm_apply, hnormalize] using (hassemble f)))
  have hencode (s : M) (i : A) (y : V) :
      eval (encode s i) y = coords (normalize s y) i :=
    TauCeti.holomorphicStructureSheaf.ofContMDiff_apply _ _ _
  have hdecode (f : A → R) (y : V) :
      form (decode f) y = (assemble f y).compContinuousLinearMap (dc y) := by
    have h : value (decode f) y = pairing.symm ((assemble f y).compContinuousLinearMap (dc y)) :=
      TauCeti.holomorphicSectionSheaf.ofContMDiff_apply _ _ _
    exact (congrArg pairing h).trans (pairing.apply_symm_apply _)
  have hform_add (s t : M) (y : V) : form (s + t) y = form s y + form t y := by
    change pairing (value (s + t) y) = pairing (value s y) + pairing (value t y)
    rw [← map_add]
    exact congrArg pairing (TauCeti.holomorphicSectionSheaf.add_apply s t y)
  have hform_smul (f : R) (s : M) (y : V) : form (f • s) y = eval f y • form s y := by
    change pairing (value (f • s) y) = eval f y • pairing (value s y)
    rw [← map_smul]
    exact congrArg pairing (TauCeti.holomorphicSectionSheaf.ofContMDiff_apply _ _ _)
  have heval_add (f g : R) (y : V) : eval (f + g) y = eval f y + eval g y :=
    TauCeti.holomorphicStructureSheaf.add_apply f g y
  have heval_mul (f g : R) (y : V) : eval (f * g) y = eval f y * eval g y :=
    TauCeti.holomorphicStructureSheaf.mul_apply f g y
  let F : M ≃ₗ[R] (A → R) :=
    { toFun := encode
      invFun := decode
      left_inv := by
        intro s
        apply TauCeti.holomorphicSectionSheaf.ext
        intro y
        apply pairing.injective
        change form (decode (encode s)) y = form s y
        rw [hdecode]
        have h : assemble (encode s) y = normalize s y := by
          change coords.symm (fun i => eval (encode s i) y) = normalize s y
          simp only [hencode, coords.symm_apply_apply]
        rw [h]
        exact hdenormalize (form s y) y
      right_inv := by
        intro f
        funext i
        apply TauCeti.holomorphicStructureSheaf.ext
        intro y
        change eval (encode (decode f) i) y = eval (f i) y
        rw [hencode]
        change coords (ContinuousAlternatingMap.compContinuousLinearMap
          (form (decode f) y) (di y)) i = _
        rw [hdecode, hnormalize]
        exact congrFun (coords.apply_symm_apply _) i
      map_add' := by
        intro s t
        funext i
        apply TauCeti.holomorphicStructureSheaf.ext
        intro y
        change eval (encode (s + t) i) y = eval (encode s i + encode t i) y
        rw [heval_add, hencode, hencode, hencode]
        change coords (ContinuousAlternatingMap.compContinuousLinearMapCLM (di y)
          (form (s + t) y)) i = _
        rw [hform_add, map_add, map_add]
        rfl
      map_smul' := by
        intro f s
        funext i
        apply TauCeti.holomorphicStructureSheaf.ext
        intro y
        change eval (encode (f • s) i) y = eval (f * encode s i) y
        rw [heval_mul, hencode, hencode]
        change coords (ContinuousAlternatingMap.compContinuousLinearMapCLM (di y)
          (form (f • s) y)) i = _
        rw [hform_smul, map_smul, map_smul]
        rfl }
  refine ⟨Module.Basis.ofEquivFun F, ?_, hzero⟩
  intro i y v
  rw [show Module.Basis.ofEquivFun F i = F.symm (Pi.single i 1) from
    congrFun (Module.Basis.coe_ofEquivFun F) i]
  change form (decode (Pi.single i 1)) y v = _
  rw [hdecode]
  change assemble (Pi.single i 1) y (fun j => dc y (v j)) = _
  let single : A → R := Pi.single i 1
  have heval_one : eval (1 : R) y = 1 :=
    TauCeti.holomorphicStructureSheaf.one_apply (I := J) (X := Y) (U := op V) y
  have heval_zero : eval (0 : R) y = 0 :=
    TauCeti.holomorphicStructureSheaf.zero_apply (I := J) (X := Y) (U := op V) y
  have heval : (fun j => eval (single j) y) = Pi.single i (1 : ℂ) := by
    funext j
    by_cases h : j = i
    · subst j
      simpa only [single, Pi.single_eq_same] using heval_one
    · simpa only [single, Pi.single_eq_of_ne h] using heval_zero
  have hassemble_basis : assemble single y = b i := by
    change coords.symm (fun j => eval (single j) y) = b i
    rw [heval]
    change b.equivFun.symm (Pi.single i 1) = b i
    simpa only [Module.Basis.ofEquivFun_equivFun] using
      (congrFun (Module.Basis.coe_ofEquivFun b.equivFun) i).symm
  change assemble single y (fun j => dc y (v j)) = _
  rw [hassemble_basis]
  exact hb i _



end HodgeAtoms
