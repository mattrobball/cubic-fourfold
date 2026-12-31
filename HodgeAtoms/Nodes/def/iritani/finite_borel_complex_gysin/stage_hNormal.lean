module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.finite_borel_complex_gysin
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_inclusion
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.SmoothEmbedding
import HodgeAtoms.Nodes.«def».iritani.finite_borel_complex_gysin.stage_affine_section
import HodgeAtoms.Nodes.«def».iritani.finite_borel_complex_gysin.stage_incl_contMDiff
public import HodgeAtoms.Nodes.«def».iritani.finite_borel_complex_gysin.stage_hfImm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_inclusion.api
public import TauCeti.Geometry.Manifold.Immersion.NormalSpace.Basic

public section

open CategoryTheory Manifold Bundle
open scoped Manifold ContDiff Topology

namespace HodgeAtoms

set_option quotPrecheck false

local notation "affineSection" => fun (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y]
    [ContinuousSMul ℂˣ Y] (s : ℕ) (i : Fin (s + 1)) (p : (Fin s → ℂ) × Y) =>
  let v : Fin (s + 1) → ℂ := i.insertNth 1 p.1
  (TauCeti.BalancedProduct.mk ℂˣ (E := {v : Fin (s + 1) → ℂ // v ≠ 0})
    ⟨v, by
      change v ≠ 0
      intro h
      have hz := congrFun h i
      simp [v] at hz⟩ p.2 : borelApproximation Y s)

/-- Bijectivity of a quotient map `mapQ` in terms of kernel and cokernel conditions. -/
theorem bijective_mapQ_iff_stage {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] (A : V →L[ℂ] W) (p : Submodule ℂ V)
    (q : Submodule ℂ W) (h : p ≤ q.comap A.toLinearMap) :
    Function.Bijective (p.mapQ q A.toLinearMap h) ↔
      (∀ v : V, A v ∈ q → v ∈ p) ∧ (∀ w : W, ∃ v : V, A v - w ∈ q) := by
  have hmk : ∀ v : V, (p.mapQ q A.toLinearMap h) (Submodule.Quotient.mk v) =
      Submodule.Quotient.mk (A v) := by
    intro v
    have hh := LinearMap.congr_fun (Submodule.mapQ_mkQ (p := p) (q := q) (f := A.toLinearMap) (h := h)) v
    simpa [Submodule.mkQ_apply] using hh
  constructor
  · intro hb
    refine ⟨fun v hv => ?_, fun w => ?_⟩
    · have h0 : (p.mapQ q A.toLinearMap h) (Submodule.Quotient.mk v) = 0 := by
        rw [hmk, Submodule.Quotient.mk_eq_zero]
        exact hv
      have := hb.1 (a₁ := Submodule.Quotient.mk v) (a₂ := 0) (by rw [h0, map_zero])
      rwa [Submodule.Quotient.mk_eq_zero] at this
    · obtain ⟨c, hc⟩ := hb.2 (Submodule.Quotient.mk w)
      obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ c
      refine ⟨v, ?_⟩
      rw [hmk] at hc
      exact (Submodule.Quotient.eq q).mp hc
  · rintro ⟨hinj, hsurj⟩
    refine ⟨?_, ?_⟩
    · apply (injective_iff_map_eq_zero _).mpr
      intro t ht
      obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ t
      rw [hmk, Submodule.Quotient.mk_eq_zero] at ht
      rw [Submodule.Quotient.mk_eq_zero]
      exact hinj v ht
    · intro w
      obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ w
      obtain ⟨v, hv⟩ := hsurj w
      refine ⟨Submodule.Quotient.mk v, ?_⟩
      rw [hmk]
      exact (Submodule.Quotient.eq q).mpr hv


/-- Conjugating a commuting square of tangent maps by linear equivalences preserves
bijectivity of the induced quotient map, and produces the carried-range proof. -/
theorem bijective_mapQ_conj_stage {P₁ P₂ Q₁ Q₂ M₁ M₂ N₁ N₂ : Type*}
    [NormedAddCommGroup P₁] [NormedSpace ℂ P₁] [NormedAddCommGroup P₂] [NormedSpace ℂ P₂]
    [NormedAddCommGroup Q₁] [NormedSpace ℂ Q₁] [NormedAddCommGroup Q₂] [NormedSpace ℂ Q₂]
    [NormedAddCommGroup M₁] [NormedSpace ℂ M₁] [NormedAddCommGroup M₂] [NormedSpace ℂ M₂]
    [NormedAddCommGroup N₁] [NormedSpace ℂ N₁] [NormedAddCommGroup N₂] [NormedSpace ℂ N₂]
    (A : P₁ →L[ℂ] P₂) (B : P₂ →L[ℂ] Q₂) (C : Q₁ →L[ℂ] Q₂)
    (A' : M₁ →L[ℂ] M₂) (B' : M₂ →L[ℂ] N₂) (C' : N₁ →L[ℂ] N₂)
    (α : P₁ ≃L[ℂ] M₁) (β : P₂ ≃L[ℂ] M₂) (gE : Q₂ ≃L[ℂ] N₂) (dE : Q₁ ≃L[ℂ] N₁)
    (h1 : β.toContinuousLinearMap.comp A = A'.comp α.toContinuousLinearMap)
    (h2 : gE.toContinuousLinearMap.comp B = B'.comp β.toContinuousLinearMap)
    (h3 : gE.toContinuousLinearMap.comp C = C'.comp dE.toContinuousLinearMap)
    (h : LinearMap.range A.toLinearMap ≤
      (LinearMap.range C.toLinearMap).comap B.toLinearMap) :
    ∃ h' : LinearMap.range A'.toLinearMap ≤
        (LinearMap.range C'.toLinearMap).comap B'.toLinearMap,
      Function.Bijective ((LinearMap.range A'.toLinearMap).mapQ
        (LinearMap.range C'.toLinearMap) B'.toLinearMap h') ↔
      Function.Bijective ((LinearMap.range A.toLinearMap).mapQ
        (LinearMap.range C.toLinearMap) B.toLinearMap h) := by
  have h1' : ∀ v : P₁, β (A v) = A' (α v) := by
    intro v
    have hh := DFunLike.congr_fun h1 v
    simpa [ContinuousLinearMap.comp_apply] using hh
  have h2' : ∀ v : P₂, gE (B v) = B' (β v) := by
    intro v
    have hh := DFunLike.congr_fun h2 v
    simpa [ContinuousLinearMap.comp_apply] using hh
  have h3' : ∀ v : Q₁, gE (C v) = C' (dE v) := by
    intro v
    have hh := DFunLike.congr_fun h3 v
    simpa [ContinuousLinearMap.comp_apply] using hh
  have hrA : LinearMap.range A'.toLinearMap =
      (LinearMap.range A.toLinearMap).map β.toContinuousLinearMap.toLinearMap := by
    ext w
    constructor
    · rintro ⟨u, rfl⟩
      refine ⟨A (α.symm u), ⟨α.symm u, rfl⟩, ?_⟩
      show β (A (α.symm u)) = A' u
      rw [h1']
      simp
    · rintro ⟨p, ⟨v, rfl⟩, rfl⟩
      exact ⟨α v, (h1' v).symm⟩
  have hrC : LinearMap.range C'.toLinearMap =
      (LinearMap.range C.toLinearMap).map gE.toContinuousLinearMap.toLinearMap := by
    ext w
    constructor
    · rintro ⟨u, rfl⟩
      refine ⟨C (dE.symm u), ⟨dE.symm u, rfl⟩, ?_⟩
      show gE (C (dE.symm u)) = C' u
      rw [h3']
      simp
    · rintro ⟨p, ⟨v, rfl⟩, rfl⟩
      exact ⟨dE v, (h3' v).symm⟩
  have h' : LinearMap.range A'.toLinearMap ≤
      (LinearMap.range C'.toLinearMap).comap B'.toLinearMap := by
    intro m hm
    rw [hrA] at hm
    obtain ⟨p, ⟨v, rfl⟩, rfl⟩ := hm
    show B' (β (A v)) ∈ LinearMap.range C'.toLinearMap
    rw [← h2', hrC]
    exact ⟨B (A v), h ⟨v, rfl⟩, rfl⟩
  refine ⟨h', ?_⟩
  rw [bijective_mapQ_iff_stage, bijective_mapQ_iff_stage]
  constructor
  · rintro ⟨hinj', hsurj'⟩
    constructor
    · intro q hq
      have hmem := hinj' (β q) (by
        rw [← h2', hrC]
        exact ⟨B q, hq, rfl⟩)
      rw [hrA] at hmem
      obtain ⟨p, hp, hpp⟩ := hmem
      obtain ⟨v, hv⟩ := hp
      refine ⟨v, ?_⟩
      apply β.injective
      exact (congrArg (fun t => β t) hv).trans hpp
    · intro w
      obtain ⟨m, hm⟩ := hsurj' (gE w)
      refine ⟨β.symm m, ?_⟩
      have hm2 : gE (B (β.symm m)) - gE w ∈ LinearMap.range C'.toLinearMap := by
        rw [h2']
        simp only [ContinuousLinearEquiv.apply_symm_apply]
        exact hm
      rw [hrC] at hm2
      obtain ⟨c, hc, hcc⟩ := hm2
      obtain ⟨t, ht⟩ := hc
      refine ⟨t, ?_⟩
      apply gE.injective
      show gE (C t) = gE (B (β.symm m) - w)
      rw [map_sub]
      exact (congrArg (fun t => gE t) ht).trans hcc
  · rintro ⟨hinj, hsurj⟩
    constructor
    · intro m hm
      have hB : B (β.symm m) ∈ LinearMap.range C.toLinearMap := by
        have hm2 : gE (B (β.symm m)) ∈ LinearMap.range C'.toLinearMap := by
          rw [h2']
          simp only [ContinuousLinearEquiv.apply_symm_apply]
          exact hm
        rw [hrC] at hm2
        obtain ⟨c, hc, hcc⟩ := hm2
        have hbc : B (β.symm m) = c := gE.injective hcc.symm
        rw [hbc]
        exact hc
      have hmem := hinj (β.symm m) hB
      rw [hrA]
      exact ⟨β.symm m, hmem, by simp⟩
    · intro w'
      obtain ⟨w, rfl⟩ := gE.surjective w'
      obtain ⟨p₂, hp₂⟩ := hsurj w
      refine ⟨β p₂, ?_⟩
      rw [hrC]
      refine ⟨B p₂ - w, hp₂, ?_⟩
      show gE (B p₂ - w) = B' (β p₂) - gE w
      rw [← h2']
      simp [map_sub]


/-- The differential of a local diffeomorphism at a point is a continuous linear
equivalence onto the tangent space at the image point. -/
theorem exists_mfderiv_equiv_of_isLocalDiffeomorphAt
    {M N : Type} [TopologicalSpace M] [TopologicalSpace N]
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
    [NormedSpace ℂ F] {H K : Type} [TopologicalSpace H] [TopologicalSpace K]
    {I : ModelWithCorners ℂ E H} {J : ModelWithCorners ℂ F K}
    [ChartedSpace H M] [ChartedSpace K N] {f : M → N} {x : M}
    (hf : IsLocalDiffeomorphAt I J ω f x) :
    ∃ e : TangentSpace I x ≃L[ℂ] TangentSpace J (f x),
      e.toContinuousLinearMap = mfderiv I J f x := by
  have hn0 : (ω : ℕ∞ω) ≠ 0 := by simp
  exact ⟨hf.mfderivToContinuousLinearEquiv hn0,
    ContinuousLinearMap.ext fun v =>
      DFunLike.congr_fun (hf.mfderivToContinuousLinearEquiv_coe hn0) v⟩

/-- Finite model inclusions intertwine affine section trivializations through the
zero-padding map on the homogeneous coordinates. -/
theorem finiteModelInclusion_affineSection
    {G : Type} [TopologicalSpace G] [MulAction ℂˣ G] [ContinuousSMul ℂˣ G]
    {s t : ℕ} (hst : s ≤ t) (i : Fin (s + 1)) (w : Fin s → ℂ) (y : G) :
    finiteModelInclusion G s t hst (affineSection G s i (w, y)) =
      affineSection G t (Fin.castLE (Nat.add_le_add_right hst 1) i)
        (Function.ExtendByZero.continuousLinearMap ℂ ℂ (Fin.castLE hst) w, y) := by
  show finiteModelInclusion G s t hst (affineSection G s i (w, y)) =
    affineSection G t (Fin.castLE (Nat.add_le_add_right hst 1) i)
      (Function.ExtendByZero.continuousLinearMap ℂ ℂ (Fin.castLE hst) w, y)
  exact (finiteModelInclusion_mk G s t hst _ y).trans (by
    dsimp only
    congr 1
    exact Subtype.ext (extendByZero_insertNth_castLE hst w i))

/-- Conjugating differentials by a commuting square over product charts: if
`stage ∘ sy = sz ∘ g`, then the differential of `sz` composed with that of `g` equals
the differential of `stage` composed with that of `sy`. -/
theorem mfderiv_comp_conj_stage
    {Y Zf Sf Sg : Type}
    [TopologicalSpace Y] [TopologicalSpace Zf] [TopologicalSpace Sf] [TopologicalSpace Sg]
    {s t d e a b : ℕ}
    [ChartedSpace (Fin d → ℂ) Y] [ChartedSpace (Fin e → ℂ) Zf]
    [ChartedSpace (Fin a → ℂ) Sf] [ChartedSpace (Fin b → ℂ) Sg]
    {sy : (Fin s → ℂ) × Y → Sf} {sz : (Fin t → ℂ) × Zf → Sg}
    {stage : Sf → Sg} {g : (Fin s → ℂ) × Y → (Fin t → ℂ) × Zf}
    (hsy : ContMDiff (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d → ℂ)) 𝓘(ℂ, Fin a → ℂ) ω sy)
    (hsz : ContMDiff (𝓘(ℂ, Fin t → ℂ).prod 𝓘(ℂ, Fin e → ℂ)) 𝓘(ℂ, Fin b → ℂ) ω sz)
    (hstage : ContMDiff 𝓘(ℂ, Fin a → ℂ) 𝓘(ℂ, Fin b → ℂ) ω stage)
    (hg : ContMDiff (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d → ℂ))
      (𝓘(ℂ, Fin t → ℂ).prod 𝓘(ℂ, Fin e → ℂ)) ω g)
    (hfun : stage ∘ sy = sz ∘ g)
    (w : Fin s → ℂ) (y : Y) :
    (mfderiv (𝓘(ℂ, Fin t → ℂ).prod 𝓘(ℂ, Fin e → ℂ)) 𝓘(ℂ, Fin b → ℂ) sz (g (w, y))).comp
      (mfderiv (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d → ℂ))
        (𝓘(ℂ, Fin t → ℂ).prod 𝓘(ℂ, Fin e → ℂ)) g (w, y)) =
    (mfderiv 𝓘(ℂ, Fin a → ℂ) 𝓘(ℂ, Fin b → ℂ) stage (sy (w, y))).comp
      (mfderiv (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d → ℂ)) 𝓘(ℂ, Fin a → ℂ) sy (w, y)) := by
  have hn0 : (ω : ℕ∞ω) ≠ 0 := by simp
  have e1 := mfderiv_comp (w, y) (hstage.mdifferentiableAt hn0) (hsy.mdifferentiableAt hn0)
  have e2 := mfderiv_comp (w, y) (hsz.mdifferentiableAt hn0) (hg.mdifferentiableAt hn0)
  rw [hfun] at e1
  exact e2.symm.trans e1

/-- Differential of `id × f` in product charts is `id.prodMap (mfderiv f)`. -/
theorem mfderiv_prodMap_id_eq
    {F F' : Type} [TopologicalSpace F] [TopologicalSpace F']
    {d e s : ℕ} [ChartedSpace (Fin d → ℂ) F] [ChartedSpace (Fin e → ℂ) F']
    [IsManifold 𝓘(ℂ, Fin d → ℂ) ω F] [IsManifold 𝓘(ℂ, Fin e → ℂ) ω F']
    (f : C(F, F')) (hf : ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin e → ℂ) ω f)
    (w : Fin s → ℂ) (y : F) :
    mfderiv (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d → ℂ))
        (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin e → ℂ))
        (Prod.map (id : (Fin s → ℂ) → (Fin s → ℂ)) f) (w, y) =
      (ContinuousLinearMap.id ℂ (TangentSpace 𝓘(ℂ, Fin s → ℂ) w)).prodMap
        (mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin e → ℂ) f y) := by
  have hn0 : (ω : ℕ∞ω) ≠ 0 := by simp
  exact (mfderiv_prodMap mdifferentiableAt_id (hf.mdifferentiableAt hn0)).trans
    (congrArg (fun g : TangentSpace 𝓘(ℂ, Fin s → ℂ) w →L[ℂ] TangentSpace 𝓘(ℂ, Fin s → ℂ) w =>
      g.prodMap (mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin e → ℂ) f y)) mfderiv_id)

/-- Differential of `pad × id` in product charts is `pad.prodMap id`. -/
theorem mfderiv_prodMap_pad_id_eq
    {F' : Type} [TopologicalSpace F']
    {e s t : ℕ} [ChartedSpace (Fin e → ℂ) F'] [IsManifold 𝓘(ℂ, Fin e → ℂ) ω F']
    (pad : (Fin s → ℂ) →L[ℂ] (Fin t → ℂ))
    (hpad : ContMDiff 𝓘(ℂ, Fin s → ℂ) 𝓘(ℂ, Fin t → ℂ) ω pad)
    (w : Fin s → ℂ) (y' : F') :
    mfderiv (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin e → ℂ))
        (𝓘(ℂ, Fin t → ℂ).prod 𝓘(ℂ, Fin e → ℂ)) (Prod.map pad (id : F' → F')) (w, y') =
      pad.prodMap (ContinuousLinearMap.id ℂ (TangentSpace 𝓘(ℂ, Fin e → ℂ) y')) := by
  have hn0 : (ω : ℕ∞ω) ≠ 0 := by simp
  exact ((mfderiv_prodMap (hpad.mdifferentiableAt hn0) mdifferentiableAt_id).trans
    (congrArg (fun g : TangentSpace 𝓘(ℂ, Fin e → ℂ) y' →L[ℂ]
        TangentSpace 𝓘(ℂ, Fin e → ℂ) y' =>
      (mfderiv 𝓘(ℂ, Fin s → ℂ) 𝓘(ℂ, Fin t → ℂ) pad w).prodMap g) mfderiv_id)).trans
    (congrArg (fun l : (Fin s → ℂ) →L[ℂ] (Fin t → ℂ) =>
      l.prodMap (ContinuousLinearMap.id ℂ (TangentSpace 𝓘(ℂ, Fin e → ℂ) y')))
      (ContinuousLinearMap.mfderiv_eq pad))


/-- Carried range at product level for a zero-padding map on the first factor. -/
theorem range_prodMap_pad_le_comap
    {F F' : Type} [TopologicalSpace F] [TopologicalSpace F']
    {d e s t : ℕ} [ChartedSpace (Fin d → ℂ) F] [ChartedSpace (Fin e → ℂ) F']
    [IsManifold 𝓘(ℂ, Fin d → ℂ) ω F] [IsManifold 𝓘(ℂ, Fin e → ℂ) ω F']
    (f : C(F, F')) (hf : ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin e → ℂ) ω f)
    (w : Fin s → ℂ) (y : F) (pad : (Fin s → ℂ) →L[ℂ] (Fin t → ℂ))
    (hpad : ContMDiff 𝓘(ℂ, Fin s → ℂ) 𝓘(ℂ, Fin t → ℂ) ω pad) :
    LinearMap.range
        (mfderiv (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d → ℂ))
          (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin e → ℂ))
          (Prod.map (id : (Fin s → ℂ) → (Fin s → ℂ)) f) (w, y)).toLinearMap ≤
      (LinearMap.range
        (mfderiv (𝓘(ℂ, Fin t → ℂ).prod 𝓘(ℂ, Fin d → ℂ))
          (𝓘(ℂ, Fin t → ℂ).prod 𝓘(ℂ, Fin e → ℂ))
          (Prod.map (id : (Fin t → ℂ) → (Fin t → ℂ)) f) (pad w, y)).toLinearMap).comap
        (mfderiv (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin e → ℂ))
          (𝓘(ℂ, Fin t → ℂ).prod 𝓘(ℂ, Fin e → ℂ)) (Prod.map pad (id : F' → F')) (w, f y)).toLinearMap := by
  have eA := mfderiv_prodMap_id_eq f hf w y
  have eC := mfderiv_prodMap_id_eq f hf (pad w) y
  have eB := mfderiv_prodMap_pad_id_eq (e := e) pad hpad w (f y)
  rintro _ ⟨⟨v1, v2⟩, rfl⟩
  exact ⟨(pad v1, v2), (DFunLike.congr_fun eC (pad v1, v2)).trans
    ((congrArg (⇑(pad.prodMap (ContinuousLinearMap.id ℂ
        (TangentSpace 𝓘(ℂ, Fin e → ℂ) (f y)))))
      (DFunLike.congr_fun eA (v1, v2))).symm.trans
      (DFunLike.congr_fun eB (mfderiv (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d → ℂ))
        (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin e → ℂ))
        (Prod.map (id : (Fin s → ℂ) → (Fin s → ℂ)) f) (w, y) (v1, v2))).symm)⟩

/-- Kernel condition at product level for a zero-padding map on the first factor. -/
theorem prodMap_pad_mfderiv_kernel
    {F F' : Type} [TopologicalSpace F] [TopologicalSpace F']
    {d e s t : ℕ} [ChartedSpace (Fin d → ℂ) F] [ChartedSpace (Fin e → ℂ) F']
    [IsManifold 𝓘(ℂ, Fin d → ℂ) ω F] [IsManifold 𝓘(ℂ, Fin e → ℂ) ω F']
    (f : C(F, F')) (hf : ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin e → ℂ) ω f)
    (w : Fin s → ℂ) (y : F) (pad : (Fin s → ℂ) →L[ℂ] (Fin t → ℂ))
    (hpad : ContMDiff 𝓘(ℂ, Fin s → ℂ) 𝓘(ℂ, Fin t → ℂ) ω pad)
    (v : TangentSpace (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin e → ℂ)) (w, f y))
    (hv : (mfderiv (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin e → ℂ))
        (𝓘(ℂ, Fin t → ℂ).prod 𝓘(ℂ, Fin e → ℂ)) (Prod.map pad (id : F' → F')) (w, f y)) v ∈
      LinearMap.range (mfderiv (𝓘(ℂ, Fin t → ℂ).prod 𝓘(ℂ, Fin d → ℂ))
        (𝓘(ℂ, Fin t → ℂ).prod 𝓘(ℂ, Fin e → ℂ))
        (Prod.map (id : (Fin t → ℂ) → (Fin t → ℂ)) f) (pad w, y)).toLinearMap) :
    v ∈ LinearMap.range (mfderiv (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d → ℂ))
        (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin e → ℂ))
        (Prod.map (id : (Fin s → ℂ) → (Fin s → ℂ)) f) (w, y)).toLinearMap := by
  have eA := mfderiv_prodMap_id_eq f hf w y
  have eC := mfderiv_prodMap_id_eq f hf (pad w) y
  have eB := mfderiv_prodMap_pad_id_eq (e := e) pad hpad w (f y)
  obtain ⟨v1, v2⟩ := v
  obtain ⟨⟨u, t1⟩, ht⟩ := hv
  have ht2 : mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin e → ℂ) f y t1 = v2 := by
    have h1 := (DFunLike.congr_fun eC (u, t1)).symm.trans ht
    have h2 := h1.trans (DFunLike.congr_fun eB (v1, v2))
    exact (Prod.ext_iff.mp h2).2
  exact ⟨(v1, t1), (DFunLike.congr_fun eA (v1, t1)).trans (Prod.ext rfl ht2)⟩

/-- Surjectivity condition at product level for a zero-padding map on the first factor. -/
theorem prodMap_pad_mfderiv_surj
    {F F' : Type} [TopologicalSpace F] [TopologicalSpace F']
    {d e s t : ℕ} [ChartedSpace (Fin d → ℂ) F] [ChartedSpace (Fin e → ℂ) F']
    [IsManifold 𝓘(ℂ, Fin d → ℂ) ω F] [IsManifold 𝓘(ℂ, Fin e → ℂ) ω F']
    (f : C(F, F')) (hf : ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin e → ℂ) ω f)
    (w : Fin s → ℂ) (y : F) (pad : (Fin s → ℂ) →L[ℂ] (Fin t → ℂ))
    (hpad : ContMDiff 𝓘(ℂ, Fin s → ℂ) 𝓘(ℂ, Fin t → ℂ) ω pad)
    (w' : TangentSpace (𝓘(ℂ, Fin t → ℂ).prod 𝓘(ℂ, Fin e → ℂ)) (Prod.map pad (id : F' → F') (w, f y))) :
    ∃ v : TangentSpace (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin e → ℂ)) (w, f y),
      (mfderiv (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin e → ℂ))
        (𝓘(ℂ, Fin t → ℂ).prod 𝓘(ℂ, Fin e → ℂ)) (Prod.map pad (id : F' → F')) (w, f y)) v - w' ∈
      LinearMap.range (mfderiv (𝓘(ℂ, Fin t → ℂ).prod 𝓘(ℂ, Fin d → ℂ))
        (𝓘(ℂ, Fin t → ℂ).prod 𝓘(ℂ, Fin e → ℂ))
        (Prod.map (id : (Fin t → ℂ) → (Fin t → ℂ)) f) (pad w, y)).toLinearMap := by
  have eC := mfderiv_prodMap_id_eq f hf (pad w) y
  have eB := mfderiv_prodMap_pad_id_eq (e := e) pad hpad w (f y)
  obtain ⟨w1, w2⟩ := w'
  exact ⟨(0, w2), (-w1, 0), (DFunLike.congr_fun eC (-w1, 0)).trans
    ((Prod.ext (by show (-w1 : Fin t → ℂ) = pad 0 - w1; simp) ((map_zero (mfderiv 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin e → ℂ) f y)).trans (sub_self w2).symm)).trans
      (congrArg (· - (w1, w2)) (DFunLike.congr_fun eB (0, w2)).symm))⟩

/-- Bijectivity of the product-level quotient map for a zero-padding map on the
first factor. -/
theorem bijective_mapQ_prodMap_pad_mfderiv_bijective
    {F F' : Type} [TopologicalSpace F] [TopologicalSpace F']
    {d e s t : ℕ} [ChartedSpace (Fin d → ℂ) F] [ChartedSpace (Fin e → ℂ) F']
    [IsManifold 𝓘(ℂ, Fin d → ℂ) ω F] [IsManifold 𝓘(ℂ, Fin e → ℂ) ω F']
    (f : C(F, F')) (hf : ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin e → ℂ) ω f)
    (w : Fin s → ℂ) (y : F) (pad : (Fin s → ℂ) →L[ℂ] (Fin t → ℂ))
    (hpad : ContMDiff 𝓘(ℂ, Fin s → ℂ) 𝓘(ℂ, Fin t → ℂ) ω pad) :
    Function.Bijective ((LinearMap.range
        (mfderiv (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d → ℂ))
          (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin e → ℂ))
          (Prod.map (id : (Fin s → ℂ) → (Fin s → ℂ)) f) (w, y)).toLinearMap).mapQ
      (LinearMap.range
        (mfderiv (𝓘(ℂ, Fin t → ℂ).prod 𝓘(ℂ, Fin d → ℂ))
          (𝓘(ℂ, Fin t → ℂ).prod 𝓘(ℂ, Fin e → ℂ))
          (Prod.map (id : (Fin t → ℂ) → (Fin t → ℂ)) f) (pad w, y)).toLinearMap)
      (mfderiv (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin e → ℂ))
        (𝓘(ℂ, Fin t → ℂ).prod 𝓘(ℂ, Fin e → ℂ)) (Prod.map pad (id : F' → F')) (w, f y)).toLinearMap
      (range_prodMap_pad_le_comap f hf w y pad hpad)) := by
  have hmk : ∀ x : TangentSpace (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin e → ℂ)) (w, f y),
      ((LinearMap.range
          (mfderiv (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d → ℂ))
            (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin e → ℂ))
            (Prod.map (id : (Fin s → ℂ) → (Fin s → ℂ)) f) (w, y)).toLinearMap).mapQ
        (LinearMap.range
          (mfderiv (𝓘(ℂ, Fin t → ℂ).prod 𝓘(ℂ, Fin d → ℂ))
            (𝓘(ℂ, Fin t → ℂ).prod 𝓘(ℂ, Fin e → ℂ))
            (Prod.map (id : (Fin t → ℂ) → (Fin t → ℂ)) f) (pad w, y)).toLinearMap)
        (mfderiv (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin e → ℂ))
          (𝓘(ℂ, Fin t → ℂ).prod 𝓘(ℂ, Fin e → ℂ)) (Prod.map pad (id : F' → F')) (w, f y)).toLinearMap
        (range_prodMap_pad_le_comap f hf w y pad hpad)) (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk
        ((mfderiv (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin e → ℂ))
          (𝓘(ℂ, Fin t → ℂ).prod 𝓘(ℂ, Fin e → ℂ)) (Prod.map pad (id : F' → F')) (w, f y)) x) := by
    intro x
    simpa only [LinearMap.comp_apply, Submodule.mkQ_apply, ContinuousLinearMap.coe_coe] using DFunLike.congr_fun
      (Submodule.mapQ_mkQ (p := LinearMap.range
          (mfderiv (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d → ℂ))
            (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin e → ℂ))
            (Prod.map (id : (Fin s → ℂ) → (Fin s → ℂ)) f) (w, y)).toLinearMap)
        (q := LinearMap.range
          (mfderiv (𝓘(ℂ, Fin t → ℂ).prod 𝓘(ℂ, Fin d → ℂ))
            (𝓘(ℂ, Fin t → ℂ).prod 𝓘(ℂ, Fin e → ℂ))
            (Prod.map (id : (Fin t → ℂ) → (Fin t → ℂ)) f) (pad w, y)).toLinearMap)
        (f := (mfderiv (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin e → ℂ))
          (𝓘(ℂ, Fin t → ℂ).prod 𝓘(ℂ, Fin e → ℂ)) (Prod.map pad (id : F' → F')) (w, f y)).toLinearMap)
        (h := range_prodMap_pad_le_comap f hf w y pad hpad)) x
  constructor
  · intro a b hab
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    obtain ⟨v', rfl⟩ := Submodule.Quotient.mk_surjective _ b
    rw [hmk v, hmk v'] at hab
    have hsub : (mfderiv (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin e → ℂ))
        (𝓘(ℂ, Fin t → ℂ).prod 𝓘(ℂ, Fin e → ℂ)) (Prod.map pad (id : F' → F')) (w, f y)) (v - v') ∈
      LinearMap.range (mfderiv (𝓘(ℂ, Fin t → ℂ).prod 𝓘(ℂ, Fin d → ℂ))
        (𝓘(ℂ, Fin t → ℂ).prod 𝓘(ℂ, Fin e → ℂ))
        (Prod.map (id : (Fin t → ℂ) → (Fin t → ℂ)) f) (pad w, y)).toLinearMap := by
      rw [map_sub]
      exact (Submodule.Quotient.eq _).mp hab
    have hker := prodMap_pad_mfderiv_kernel f hf w y pad hpad (v - v') hsub
    exact (Submodule.Quotient.eq _).mpr hker
  · intro w'
    obtain ⟨ww, rfl⟩ := Submodule.Quotient.mk_surjective _ w'
    obtain ⟨v, hv⟩ := prodMap_pad_mfderiv_surj f hf w y pad hpad ww
    refine ⟨Submodule.Quotient.mk v, ?_⟩
    rw [hmk v]
    exact (Submodule.Quotient.eq _).mpr hv

/-- Assembly of the stage normal isomorphism from conjugation data, generic over the
stage maps: transporting the product-level quotient isomorphism along the
trivialization equivalences via `bijective_mapQ_conj_stage`. -/
theorem tangentRange_mapQ_bijective_stage_conj
    {Y Zf Sf Sg Tf Tg : Type} [TopologicalSpace Y] [TopologicalSpace Zf]
    [TopologicalSpace Sf] [TopologicalSpace Sg] [TopologicalSpace Tf] [TopologicalSpace Tg]
    {s t d₁ d₂ a₁ a₂ b₁ b₂ : ℕ}
    [ChartedSpace (Fin d₁ → ℂ) Y] [ChartedSpace (Fin d₂ → ℂ) Zf]
    [ChartedSpace (Fin a₁ → ℂ) Sf] [ChartedSpace (Fin a₂ → ℂ) Sg]
    [ChartedSpace (Fin b₁ → ℂ) Tf] [ChartedSpace (Fin b₂ → ℂ) Tg]
    {f : Y → Zf} {jStage : Sf → Sg} {specStage : Sg → Tg} {jhatStage : Tf → Tg}
    {bStage : Sf → Tf} {pad : (Fin s → ℂ) →L[ℂ] (Fin t → ℂ)}
    (p : Sf) (w : Fin s → ℂ) (y : Y)
    (αs : TangentSpace (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d₁ → ℂ)) (w, y) ≃L[ℂ]
      TangentSpace 𝓘(ℂ, Fin a₁ → ℂ) p)
    (βs : TangentSpace (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d₂ → ℂ)) (w, f y) ≃L[ℂ]
      TangentSpace 𝓘(ℂ, Fin a₂ → ℂ) (jStage p))
    (βt : TangentSpace (𝓘(ℂ, Fin t → ℂ).prod 𝓘(ℂ, Fin d₂ → ℂ)) (pad w, f y) ≃L[ℂ]
      TangentSpace 𝓘(ℂ, Fin b₂ → ℂ) (specStage (jStage p)))
    (αt : TangentSpace (𝓘(ℂ, Fin t → ℂ).prod 𝓘(ℂ, Fin d₁ → ℂ)) (pad w, y) ≃L[ℂ]
      TangentSpace 𝓘(ℂ, Fin b₁ → ℂ) (bStage p))
    (h1eq : βs.toContinuousLinearMap.comp
        (mfderiv (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d₁ → ℂ))
          (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d₂ → ℂ))
          (Prod.map (id : (Fin s → ℂ) → (Fin s → ℂ)) f) (w, y)) =
      (mfderiv 𝓘(ℂ, Fin a₁ → ℂ) 𝓘(ℂ, Fin a₂ → ℂ) jStage p).comp αs.toContinuousLinearMap)
    (h2eq : βt.toContinuousLinearMap.comp
        (mfderiv (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d₂ → ℂ))
          (𝓘(ℂ, Fin t → ℂ).prod 𝓘(ℂ, Fin d₂ → ℂ)) (Prod.map pad (id : Zf → Zf)) (w, f y)) =
      (mfderiv 𝓘(ℂ, Fin a₂ → ℂ) 𝓘(ℂ, Fin b₂ → ℂ) specStage (jStage p)).comp
        βs.toContinuousLinearMap)
    (h3eq : βt.toContinuousLinearMap.comp
        (mfderiv (𝓘(ℂ, Fin t → ℂ).prod 𝓘(ℂ, Fin d₁ → ℂ))
          (𝓘(ℂ, Fin t → ℂ).prod 𝓘(ℂ, Fin d₂ → ℂ))
          (Prod.map (id : (Fin t → ℂ) → (Fin t → ℂ)) f) (pad w, y)) =
      (mfderiv 𝓘(ℂ, Fin b₁ → ℂ) 𝓘(ℂ, Fin b₂ → ℂ) jhatStage (bStage p)).comp
        αt.toContinuousLinearMap)
    (hprodcarry : LinearMap.range
        (mfderiv (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d₁ → ℂ))
          (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d₂ → ℂ))
          (Prod.map (id : (Fin s → ℂ) → (Fin s → ℂ)) f) (w, y)).toLinearMap ≤
      (LinearMap.range
        (mfderiv (𝓘(ℂ, Fin t → ℂ).prod 𝓘(ℂ, Fin d₁ → ℂ))
          (𝓘(ℂ, Fin t → ℂ).prod 𝓘(ℂ, Fin d₂ → ℂ))
          (Prod.map (id : (Fin t → ℂ) → (Fin t → ℂ)) f) (pad w, y)).toLinearMap).comap
        (mfderiv (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d₂ → ℂ))
          (𝓘(ℂ, Fin t → ℂ).prod 𝓘(ℂ, Fin d₂ → ℂ)) (Prod.map pad (id : Zf → Zf)) (w, f y)).toLinearMap)
    (hprodbij : Function.Bijective ((LinearMap.range
        (mfderiv (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d₁ → ℂ))
          (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d₂ → ℂ))
          (Prod.map (id : (Fin s → ℂ) → (Fin s → ℂ)) f) (w, y)).toLinearMap).mapQ
      (LinearMap.range
        (mfderiv (𝓘(ℂ, Fin t → ℂ).prod 𝓘(ℂ, Fin d₁ → ℂ))
          (𝓘(ℂ, Fin t → ℂ).prod 𝓘(ℂ, Fin d₂ → ℂ))
          (Prod.map (id : (Fin t → ℂ) → (Fin t → ℂ)) f) (pad w, y)).toLinearMap)
      (mfderiv (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d₂ → ℂ))
        (𝓘(ℂ, Fin t → ℂ).prod 𝓘(ℂ, Fin d₂ → ℂ)) (Prod.map pad (id : Zf → Zf)) (w, f y)).toLinearMap
      hprodcarry)) :
    ∃ hcarry : LinearMap.range (mfderiv 𝓘(ℂ, Fin a₁ → ℂ) 𝓘(ℂ, Fin a₂ → ℂ)
        jStage p).toLinearMap ≤
      (LinearMap.range (mfderiv 𝓘(ℂ, Fin b₁ → ℂ) 𝓘(ℂ, Fin b₂ → ℂ)
        jhatStage (bStage p)).toLinearMap).comap
        (mfderiv 𝓘(ℂ, Fin a₂ → ℂ) 𝓘(ℂ, Fin b₂ → ℂ) specStage (jStage p)).toLinearMap,
    Function.Bijective ((LinearMap.range (mfderiv 𝓘(ℂ, Fin a₁ → ℂ) 𝓘(ℂ, Fin a₂ → ℂ)
        jStage p).toLinearMap).mapQ
      (LinearMap.range (mfderiv 𝓘(ℂ, Fin b₁ → ℂ) 𝓘(ℂ, Fin b₂ → ℂ)
        jhatStage (bStage p)).toLinearMap)
      (mfderiv 𝓘(ℂ, Fin a₂ → ℂ) 𝓘(ℂ, Fin b₂ → ℂ) specStage (jStage p)).toLinearMap
      hcarry) := by
  letI : ChartedSpace (ModelProd (Fin s → ℂ) (Fin d₁ → ℂ)) ((Fin s → ℂ) × Y) :=
    prodChartedSpace (Fin s → ℂ) (Fin s → ℂ) (Fin d₁ → ℂ) Y
  letI : ChartedSpace (ModelProd (Fin s → ℂ) (Fin d₂ → ℂ)) ((Fin s → ℂ) × Zf) :=
    prodChartedSpace (Fin s → ℂ) (Fin s → ℂ) (Fin d₂ → ℂ) Zf
  letI : ChartedSpace (ModelProd (Fin t → ℂ) (Fin d₁ → ℂ)) ((Fin t → ℂ) × Y) :=
    prodChartedSpace (Fin t → ℂ) (Fin t → ℂ) (Fin d₁ → ℂ) Y
  letI : ChartedSpace (ModelProd (Fin t → ℂ) (Fin d₂ → ℂ)) ((Fin t → ℂ) × Zf) :=
    prodChartedSpace (Fin t → ℂ) (Fin t → ℂ) (Fin d₂ → ℂ) Zf
  have hconj := @bijective_mapQ_conj_stage
    (TangentSpace (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d₁ → ℂ)) (w, y))
    (TangentSpace (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d₂ → ℂ)) (w, f y))
    (TangentSpace (𝓘(ℂ, Fin t → ℂ).prod 𝓘(ℂ, Fin d₁ → ℂ)) (pad w, y))
    (TangentSpace (𝓘(ℂ, Fin t → ℂ).prod 𝓘(ℂ, Fin d₂ → ℂ)) (pad w, f y))
    (TangentSpace 𝓘(ℂ, Fin a₁ → ℂ) p) (TangentSpace 𝓘(ℂ, Fin a₂ → ℂ) (jStage p))
    (TangentSpace 𝓘(ℂ, Fin b₁ → ℂ) (bStage p))
    (TangentSpace 𝓘(ℂ, Fin b₂ → ℂ) (specStage (jStage p)))
    (@Prod.normedAddCommGroup (Fin s → ℂ) (Fin d₁ → ℂ) _ _)
    (@Prod.normedSpace ℂ (Fin s → ℂ) (Fin d₁ → ℂ) _ _ _ _ _)
    (@Prod.normedAddCommGroup (Fin s → ℂ) (Fin d₂ → ℂ) _ _)
    (@Prod.normedSpace ℂ (Fin s → ℂ) (Fin d₂ → ℂ) _ _ _ _ _)
    (@Prod.normedAddCommGroup (Fin t → ℂ) (Fin d₁ → ℂ) _ _)
    (@Prod.normedSpace ℂ (Fin t → ℂ) (Fin d₁ → ℂ) _ _ _ _ _)
    (@Prod.normedAddCommGroup (Fin t → ℂ) (Fin d₂ → ℂ) _ _)
    (@Prod.normedSpace ℂ (Fin t → ℂ) (Fin d₂ → ℂ) _ _ _ _ _)
    (@Pi.normedAddCommGroup (Fin a₁) (fun _ => ℂ) _ _)
    (@Pi.normedSpace ℂ _ (Fin a₁) (fun _ => ℂ) _ _ _)
    (@Pi.normedAddCommGroup (Fin a₂) (fun _ => ℂ) _ _)
    (@Pi.normedSpace ℂ _ (Fin a₂) (fun _ => ℂ) _ _ _)
    (@Pi.normedAddCommGroup (Fin b₁) (fun _ => ℂ) _ _)
    (@Pi.normedSpace ℂ _ (Fin b₁) (fun _ => ℂ) _ _ _)
    (@Pi.normedAddCommGroup (Fin b₂) (fun _ => ℂ) _ _)
    (@Pi.normedSpace ℂ _ (Fin b₂) (fun _ => ℂ) _ _ _)
    (mfderiv (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d₁ → ℂ))
      (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d₂ → ℂ))
      (Prod.map (id : (Fin s → ℂ) → (Fin s → ℂ)) f) (w, y))
    (mfderiv (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d₂ → ℂ))
      (𝓘(ℂ, Fin t → ℂ).prod 𝓘(ℂ, Fin d₂ → ℂ)) (Prod.map pad (id : Zf → Zf)) (w, f y))
    (mfderiv (𝓘(ℂ, Fin t → ℂ).prod 𝓘(ℂ, Fin d₁ → ℂ))
      (𝓘(ℂ, Fin t → ℂ).prod 𝓘(ℂ, Fin d₂ → ℂ))
      (Prod.map (id : (Fin t → ℂ) → (Fin t → ℂ)) f) (pad w, y))
    (mfderiv 𝓘(ℂ, Fin a₁ → ℂ) 𝓘(ℂ, Fin a₂ → ℂ) jStage p)
    (mfderiv 𝓘(ℂ, Fin a₂ → ℂ) 𝓘(ℂ, Fin b₂ → ℂ) specStage (jStage p))
    (mfderiv 𝓘(ℂ, Fin b₁ → ℂ) 𝓘(ℂ, Fin b₂ → ℂ) jhatStage (bStage p))
    αs βs βt αt h1eq h2eq h3eq hprodcarry
  exact ⟨hconj.choose, hconj.choose_spec.mpr hprodbij⟩

/-- Normal-space isomorphism for stage maps of a smooth embedding across finite model
inclusions, in the original (uncast) chart dimensions: the tangent range at stage `s`
is carried into the tangent range at stage `t` by the inclusion differential, and the
induced map on normal quotients is bijective. -/
theorem borelApproximationMap_tangentRange_mapQ_bijective_stage
    {F F' : Type} [TopologicalSpace F] [MulAction ℂˣ F] [ContinuousSMul ℂˣ F]
    [TopologicalSpace F'] [MulAction ℂˣ F'] [ContinuousSMul ℂˣ F']
    {d e : ℕ} (hle : d ≤ e) [ChartedSpace (Fin d → ℂ) F] [ChartedSpace (Fin e → ℂ) F']
    [IsManifold 𝓘(ℂ, Fin d → ℂ) ω F] [IsManifold 𝓘(ℂ, Fin e → ℂ) ω F']
    (f : C(F, F')) (hf : ∀ (t : ℂˣ) (y : F), f (t • y) = t • f y)
    (hfemb : Manifold.IsSmoothEmbedding 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin e → ℂ) ω f)
    (hF : BorelStageComplexManifolds F d) (hF' : BorelStageComplexManifolds F' e)
    {s t : ℕ} (hst : s ≤ t) (p : borelApproximation F s) :
    letI := (hF s).choose_spec.choose_spec.choose
    letI := (hF t).choose_spec.choose_spec.choose
    letI := (hF' s).choose_spec.choose_spec.choose
    letI := (hF' t).choose_spec.choose_spec.choose
    letI := (hF s).choose_spec.choose_spec.choose_spec.1
    letI := (hF t).choose_spec.choose_spec.choose_spec.1
    letI := (hF' s).choose_spec.choose_spec.choose_spec.1
    letI := (hF' t).choose_spec.choose_spec.choose_spec.1
    ∃ hcarry : LinearMap.range (mfderiv 𝓘(ℂ, Fin (d + s) → ℂ) 𝓘(ℂ, Fin (e + s) → ℂ)
        (borelApproximationMap f hf s) p).toLinearMap ≤
      (LinearMap.range (mfderiv 𝓘(ℂ, Fin (d + t) → ℂ) 𝓘(ℂ, Fin (e + t) → ℂ)
        (borelApproximationMap f hf t) (finiteModelInclusion F s t hst p)).toLinearMap).comap
        (mfderiv 𝓘(ℂ, Fin (e + s) → ℂ) 𝓘(ℂ, Fin (e + t) → ℂ)
          (finiteModelInclusion F' s t hst) (borelApproximationMap f hf s p)).toLinearMap,
    Function.Bijective ((LinearMap.range (mfderiv 𝓘(ℂ, Fin (d + s) → ℂ)
        𝓘(ℂ, Fin (e + s) → ℂ) (borelApproximationMap f hf s) p).toLinearMap).mapQ
      (LinearMap.range (mfderiv 𝓘(ℂ, Fin (d + t) → ℂ) 𝓘(ℂ, Fin (e + t) → ℂ)
        (borelApproximationMap f hf t) (finiteModelInclusion F s t hst p)).toLinearMap)
      (mfderiv 𝓘(ℂ, Fin (e + s) → ℂ) 𝓘(ℂ, Fin (e + t) → ℂ)
        (finiteModelInclusion F' s t hst) (borelApproximationMap f hf s p)).toLinearMap
      hcarry) := by
  letI := (hF s).choose_spec.choose_spec.choose
  letI := (hF t).choose_spec.choose_spec.choose
  letI := (hF' s).choose_spec.choose_spec.choose
  letI := (hF' t).choose_spec.choose_spec.choose
  letI := (hF s).choose_spec.choose_spec.choose_spec.1
  letI := (hF t).choose_spec.choose_spec.choose_spec.1
  letI := (hF' s).choose_spec.choose_spec.choose_spec.1
  letI := (hF' t).choose_spec.choose_spec.choose_spec.1
  have hn0 : (ω : ℕ∞ω) ≠ 0 := by simp
  have htriv_s_F := (hF s).choose_spec.choose_spec.choose_spec.2
  have htriv_t_F := (hF t).choose_spec.choose_spec.choose_spec.2
  have htriv_s_F' := (hF' s).choose_spec.choose_spec.choose_spec.2
  have htriv_t_F' := (hF' t).choose_spec.choose_spec.choose_spec.2
  obtain ⟨i, pp, hp⟩ := exists_borelAffineSection_eq F s p
  obtain ⟨w, y⟩ := pp
  let sy_s : (Fin s → ℂ) × F → borelApproximation F s := affineSection F s i
  let sy_t : (Fin t → ℂ) × F → borelApproximation F t :=
    affineSection F t (Fin.castLE (Nat.add_le_add_right hst 1) i)
  let sy_s' : (Fin s → ℂ) × F' → borelApproximation F' s := affineSection F' s i
  let sy_t' : (Fin t → ℂ) × F' → borelApproximation F' t :=
    affineSection F' t (Fin.castLE (Nat.add_le_add_right hst 1) i)
  have hp' : sy_s (w, y) = p := hp
  let hpad : (Fin s → ℂ) →L[ℂ] (Fin t → ℂ) :=
    Function.ExtendByZero.continuousLinearMap ℂ ℂ (Fin.castLE hst)
  have hstage_s_fun : (borelApproximationMap f hf s) ∘ sy_s =
      sy_s' ∘ Prod.map (id : (Fin s → ℂ) → (Fin s → ℂ)) f := by
    funext ⟨w, y⟩
    show borelApproximationMap f hf s (affineSection F s i (w, y)) =
      affineSection F' s i (w, f y)
    dsimp only
    exact borelApproximationMap_mk f hf s _ y
  have hstage_t_fun : (borelApproximationMap f hf t) ∘ sy_t =
      sy_t' ∘ Prod.map (id : (Fin t → ℂ) → (Fin t → ℂ)) f := by
    funext ⟨w, y⟩
    show borelApproximationMap f hf t
        (affineSection F t (Fin.castLE (Nat.add_le_add_right hst 1) i) (w, y)) =
      affineSection F' t (Fin.castLE (Nat.add_le_add_right hst 1) i) (w, f y)
    dsimp only
    exact borelApproximationMap_mk f hf t _ y
  have hincl_F_fun : (finiteModelInclusion F s t hst) ∘ sy_s =
      sy_t ∘ Prod.map hpad (id : F → F) := by
    funext ⟨w, y⟩
    show finiteModelInclusion F s t hst (affineSection F s i (w, y)) =
      affineSection F t (Fin.castLE (Nat.add_le_add_right hst 1) i) (hpad w, y)
    exact finiteModelInclusion_affineSection hst i w y
  have hincl_F'_fun : (finiteModelInclusion F' s t hst) ∘ sy_s' =
      sy_t' ∘ Prod.map hpad (id : F' → F') := by
    funext ⟨w, y⟩
    show finiteModelInclusion F' s t hst (affineSection F' s i (w, y)) =
      affineSection F' t (Fin.castLE (Nat.add_le_add_right hst 1) i) (hpad w, y)
    exact finiteModelInclusion_affineSection hst i w y
  have hpt_s : (borelApproximationMap f hf s) p = sy_s' (w, f y) := by
    rw [← hp']
    exact congrFun hstage_s_fun (w, y)
  have hpt_incl : finiteModelInclusion F s t hst p = sy_t (hpad w, y) := by
    rw [← hp']
    exact congrFun hincl_F_fun (w, y)
  have hpt_t : (borelApproximationMap f hf t) (finiteModelInclusion F s t hst p) =
      sy_t' (hpad w, f y) := by
    rw [hpt_incl]
    exact congrFun hstage_t_fun (hpad w, y)
  have hpt_incl' : (finiteModelInclusion F' s t hst) (borelApproximationMap f hf s p) =
      sy_t' (hpad w, f y) := by
    rw [hpt_s]
    exact congrFun hincl_F'_fun (w, f y)
  have hcont_s : ContMDiff 𝓘(ℂ, Fin (d + s) → ℂ) 𝓘(ℂ, Fin (e + s) → ℂ) ω
      (borelApproximationMap f hf s) :=
    contMDiff_borelApproximationMap_stage_of_contMDiff f hf hfemb.contMDiff s
      htriv_s_F htriv_s_F'
  have hcont_t : ContMDiff 𝓘(ℂ, Fin (d + t) → ℂ) 𝓘(ℂ, Fin (e + t) → ℂ) ω
      (borelApproximationMap f hf t) :=
    contMDiff_borelApproximationMap_stage_of_contMDiff f hf hfemb.contMDiff t
      htriv_t_F htriv_t_F'
  have hincl_cont : ContMDiff 𝓘(ℂ, Fin (e + s) → ℂ) 𝓘(ℂ, Fin (e + t) → ℂ) ω
      (finiteModelInclusion F' s t hst) :=
    contMDiff_finiteModelInclusion_stage hF' hst
  have hsy_s_cont : ContMDiff (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d → ℂ))
      𝓘(ℂ, Fin (d + s) → ℂ) ω sy_s := (htriv_s_F i).contMDiff
  have hsy_t_cont : ContMDiff (𝓘(ℂ, Fin t → ℂ).prod 𝓘(ℂ, Fin d → ℂ))
      𝓘(ℂ, Fin (d + t) → ℂ) ω sy_t := (htriv_t_F _).contMDiff
  have hsy_s'_cont : ContMDiff (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin e → ℂ))
      𝓘(ℂ, Fin (e + s) → ℂ) ω sy_s' := (htriv_s_F' i).contMDiff
  have hsy_t'_cont : ContMDiff (𝓘(ℂ, Fin t → ℂ).prod 𝓘(ℂ, Fin e → ℂ))
      𝓘(ℂ, Fin (e + t) → ℂ) ω sy_t' := (htriv_t_F' _).contMDiff
  have hpad_cont : ContMDiff (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin e → ℂ))
      (𝓘(ℂ, Fin t → ℂ).prod 𝓘(ℂ, Fin e → ℂ)) ω (Prod.map hpad (id : F' → F')) :=
    ContMDiff.prodMap hpad.contMDiff contMDiff_id
  obtain ⟨αs, hαs⟩ : ∃ equiv : TangentSpace (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d → ℂ)) (w, y) ≃L[ℂ]
      TangentSpace 𝓘(ℂ, Fin (d + s) → ℂ) p,
      equiv.toContinuousLinearMap =
        mfderiv (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d → ℂ)) 𝓘(ℂ, Fin (d + s) → ℂ) sy_s (w, y) :=
    exists_mfderiv_equiv_of_isLocalDiffeomorphAt (htriv_s_F i (w, y))
  obtain ⟨βs, hβs⟩ : ∃ equiv : TangentSpace (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin e → ℂ)) (w, f y) ≃L[ℂ]
      TangentSpace 𝓘(ℂ, Fin (e + s) → ℂ) (borelApproximationMap f hf s p),
      equiv.toContinuousLinearMap =
        mfderiv (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin e → ℂ)) 𝓘(ℂ, Fin (e + s) → ℂ) sy_s' (w, f y) :=
    exists_mfderiv_equiv_of_isLocalDiffeomorphAt (htriv_s_F' i (w, f y))
  obtain ⟨αt, hαt⟩ : ∃ equiv : TangentSpace (𝓘(ℂ, Fin t → ℂ).prod 𝓘(ℂ, Fin d → ℂ)) (hpad w, y) ≃L[ℂ]
      TangentSpace 𝓘(ℂ, Fin (d + t) → ℂ) (finiteModelInclusion F s t hst p),
      equiv.toContinuousLinearMap =
        mfderiv (𝓘(ℂ, Fin t → ℂ).prod 𝓘(ℂ, Fin d → ℂ)) 𝓘(ℂ, Fin (d + t) → ℂ) sy_t (hpad w, y) :=
    exists_mfderiv_equiv_of_isLocalDiffeomorphAt (htriv_t_F _ (hpad w, y))
  obtain ⟨βt, hβt⟩ : ∃ equiv : TangentSpace (𝓘(ℂ, Fin t → ℂ).prod 𝓘(ℂ, Fin e → ℂ)) (hpad w, f y) ≃L[ℂ]
      TangentSpace 𝓘(ℂ, Fin (e + t) → ℂ)
        (finiteModelInclusion F' s t hst (borelApproximationMap f hf s p)),
      equiv.toContinuousLinearMap =
        mfderiv (𝓘(ℂ, Fin t → ℂ).prod 𝓘(ℂ, Fin e → ℂ)) 𝓘(ℂ, Fin (e + t) → ℂ) sy_t' (hpad w, f y) :=
    exists_mfderiv_equiv_of_isLocalDiffeomorphAt (htriv_t_F' _ (hpad w, f y))
  have h1eq : βs.toContinuousLinearMap.comp
        (mfderiv (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin d → ℂ))
          (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin e → ℂ))
          (Prod.map (id : (Fin s → ℂ) → (Fin s → ℂ)) f) (w, y)) =
      (mfderiv 𝓘(ℂ, Fin (d + s) → ℂ) 𝓘(ℂ, Fin (e + s) → ℂ)
        (borelApproximationMap f hf s) p).comp αs.toContinuousLinearMap := by
    rw [hβs, hαs]
    have hconj := mfderiv_comp_conj_stage hsy_s_cont hsy_s'_cont hcont_s
      (ContMDiff.prodMap contMDiff_id hfemb.contMDiff) hstage_s_fun w y
    rw [hp'] at hconj
    exact hconj
  have h2eq : βt.toContinuousLinearMap.comp
        (mfderiv (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin e → ℂ))
          (𝓘(ℂ, Fin t → ℂ).prod 𝓘(ℂ, Fin e → ℂ)) (Prod.map hpad (id : F' → F')) (w, f y)) =
      (mfderiv 𝓘(ℂ, Fin (e + s) → ℂ) 𝓘(ℂ, Fin (e + t) → ℂ)
        (finiteModelInclusion F' s t hst) (borelApproximationMap f hf s p)).comp
        βs.toContinuousLinearMap := by
    rw [hβt, hβs]
    have hconj := mfderiv_comp_conj_stage hsy_s'_cont hsy_t'_cont hincl_cont
      hpad_cont hincl_F'_fun w (f y)
    rw [← hpt_s] at hconj
    exact hconj
  have h3eq : βt.toContinuousLinearMap.comp
        (mfderiv (𝓘(ℂ, Fin t → ℂ).prod 𝓘(ℂ, Fin d → ℂ))
          (𝓘(ℂ, Fin t → ℂ).prod 𝓘(ℂ, Fin e → ℂ))
          (Prod.map (id : (Fin t → ℂ) → (Fin t → ℂ)) f) (hpad w, y)) =
      (mfderiv 𝓘(ℂ, Fin (d + t) → ℂ) 𝓘(ℂ, Fin (e + t) → ℂ)
        (borelApproximationMap f hf t) (finiteModelInclusion F s t hst p)).comp
        αt.toContinuousLinearMap := by
    rw [hβt, hαt]
    have hconj := mfderiv_comp_conj_stage hsy_t_cont hsy_t'_cont hcont_t
      (ContMDiff.prodMap contMDiff_id hfemb.contMDiff) hstage_t_fun (hpad w) y
    rw [← hpt_incl] at hconj
    exact hconj
  have hprodcarry := range_prodMap_pad_le_comap f hfemb.contMDiff w y hpad hpad.contMDiff
  have hprodbij := bijective_mapQ_prodMap_pad_mfderiv_bijective f hfemb.contMDiff w y hpad
    hpad.contMDiff
  exact tangentRange_mapQ_bijective_stage_conj p w y αs βs βt αt
    h1eq h2eq h3eq hprodcarry hprodbij


end HodgeAtoms
