module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».concept.smooth_tautological_line_bundle_cpn
public import Mathlib.Geometry.Manifold.VectorBundle.Pullback
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import TauCeti.Geometry.Manifold.Complex.Analytic
import TauCeti.Geometry.Manifold.VectorBundle.Section.FiniteSpan
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.hypersurface_gysin_class.zero_locus_class.exponential_sequence_c1_singular_comparison.smooth_exponential_boundary_is_euler_class.finite_projective_classifying_reduction.classifying_map
import HodgeAtoms.Nodes.«def».concept.smooth_tautological_line_bundle_cpn.api
import TauCeti.Geometry.Manifold.VectorBundle.Pullback
import TauCeti.Topology.VectorBundle.Trivialization
import TauCeti.Geometry.Manifold.VectorBundle.Trivialization
import SymplecticGeometry.Geometry.Manifold.Algebra.Structures
import SymplecticGeometry.Geometry.Manifold.Algebra.Inv
import SymplecticGeometry.Geometry.Manifold.ContMDiff.RestrictScalars
import TauCeti.Geometry.Manifold.ContMDiff.FiniteDimension
import SymplecticGeometry.LinearAlgebra.Projectivization.Basic
public section

namespace HodgeAtoms

open Bundle
open scoped Manifold ContDiff Topology
open HodgeAtoms.TautologicalLineBundleCPn
universe u
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {M : Type} [TopologicalSpace M] [ChartedSpace E M]
variable [IsManifold 𝓘(ℝ, E) ∞ M]
variable (L : M → Type) [∀ x, AddCommGroup (L x)] [∀ x, Module ℂ (L x)]
variable [∀ x, TopologicalSpace (L x)] [TopologicalSpace (TotalSpace ℂ L)]
variable [FiberBundle ℂ L] [VectorBundle ℂ ℂ L] [VectorBundle ℝ ℂ L]
variable [ContMDiffVectorBundle ∞ ℂ L 𝓘(ℝ, E)]

/-- A finite smooth spanning family gives a finite projective classifying map for a smooth complex
line bundle. -/
@[blueprint "finite_projective_classification_from_spanning_sections"]
theorem finiteProjectiveClassificationOfSpanningSections (m : ℕ)
    (s : Fin m → ContMDiffSection (𝓘(ℝ, E)) ℂ ∞ L)
    (hs : ∀ x, Submodule.span ℝ (Set.range fun i => s i x) = ⊤) :
    ∃ (n : ℕ) (hn : 1 ≤ n)
    (f : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, Fin n → ℂ), Projectivization ℂ (Fin (n+1) → ℂ)⟯),
    let W := (smoothTautologicalLineBundleCPn n hn).2
    letI := W.totalSpaceTopology
    letI := W.toFiberBundle
    let F := ℂ →L[ℂ] ℂ
    let D := fun p : Projectivization ℂ (Fin (n + 1) → ℂ) => ↥p.submodule →L[ℂ] ℂ
    let g : C(M, Projectivization ℂ (Fin (n+1) → ℂ)) := ⟨f, f.2.continuous⟩
    letI := FiberBundle.pullback (F := F) (E := D) g
    ∃ φ : ∀ x, L x ≃ₗ[ℂ] D (f x),
      ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) ∞
        (fun z : TotalSpace ℂ L => (⟨z.1, φ z.1 z.2⟩ : TotalSpace F (g *ᵖ D))) ∧
      ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (𝓘(ℝ, E).prod 𝓘(ℝ, ℂ)) ∞
        (fun z : TotalSpace F (g *ᵖ D) => (⟨z.1, (φ z.1).symm z.2⟩ : TotalSpace ℂ L)) := by
  obtain ⟨f0, hf0, hf0sm⟩ := spanningSectionsClassifyingMap L hs
  classical
  have hex : ∀ x : M, ∃ i : Fin (m + 2),
      spanningPaddedCoords L s (FiberBundle.trivializationAt ℂ L x) x i ≠ 0 := by
    intro x
    have hv := (spanningPaddedCoords_ne_zero L hs (FiberBundle.trivializationAt ℂ L x)
      (FiberBundle.mem_baseSet_trivializationAt ℂ L x)).1
    by_contra h
    push_neg at h
    exact hv (funext h)
  choose idx hidx using hex
  have hsub : ∀ (x : M) (e : Bundle.Trivialization ℂ (Bundle.TotalSpace.proj (F := ℂ) (E := L)))
      [e.IsLinear ℂ] (hx : x ∈ e.baseSet),
      (f0 x).submodule = ℂ ∙ spanningPaddedCoords L s e x := by
    intro x e _ hx
    rw [hf0 x e hx]
    exact Projectivization.submodule_mk _ _
  set φ : ∀ x, L x ≃ₗ[ℂ] (↥(f0 x).submodule →L[ℂ] ℂ) := fun x ↦
    let e := FiberBundle.trivializationAt ℂ L x
    let hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt ℂ L x
    let v := spanningPaddedCoords L s e x
    let i := idx x
    let memv : v ∈ (f0 x).submodule := by
      rw [hsub x e hx]
      exact Submodule.mem_span_singleton_self v
    { toFun := fun w ↦ (e.linearEquivAt ℂ x hx w / v i) •
        ((ContinuousLinearMap.proj i).comp (f0 x).submodule.subtypeL)
      map_add' := by
        intro a b
        ext u
        simp only [map_add, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
          smul_eq_mul, add_div, add_mul]
      map_smul' := by
        intro c a
        simp only [map_smul, smul_eq_mul, mul_div_assoc, smul_smul, RingHom.id_apply]
      invFun := fun ψ ↦ e.symm x (ψ ⟨v, memv⟩)
      left_inv := by
        intro w
        have h1 : (e.linearEquivAt ℂ x hx w / v i) * v i = e.linearEquivAt ℂ x hx w :=
          div_mul_cancel₀ _ (hidx x)
        show e.symm x (((e.linearEquivAt ℂ x hx w / v i) •
          ((ContinuousLinearMap.proj i).comp (f0 x).submodule.subtypeL)) ⟨v, memv⟩) = w
        simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
          Submodule.subtypeL_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, h1]
        rw [← Bundle.Trivialization.linearEquivAt_symm_apply (R := ℂ) e x hx
          (e.linearEquivAt ℂ x hx w)]
        exact LinearEquiv.symm_apply_apply _ _
      right_inv := by
        intro ψ
        ext u
        obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1
          (by rw [← hsub x e hx]; exact u.2)
        have hu : u = t • (⟨v, memv⟩ : ↥(f0 x).submodule) := by
          apply Subtype.ext
          show (u : Fin (m + 2) → ℂ) = t • v
          exact ht.symm
        have hui : (u : Fin (m + 2) → ℂ) i = t * v i := by
          have h := congrFun ht i
          simpa [Pi.smul_apply, smul_eq_mul] using h.symm
        show (((e.linearEquivAt ℂ x hx (e.symm x (ψ ⟨v, memv⟩))) / v i) •
          ((ContinuousLinearMap.proj i).comp (f0 x).submodule.subtypeL)) u = ψ u
        simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
          Submodule.subtypeL_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
        rw [← Bundle.Trivialization.linearEquivAt_symm_apply (R := ℂ) e x hx (ψ ⟨v, memv⟩),
          LinearEquiv.apply_symm_apply, hui, hu, map_smul, smul_eq_mul]
        have hvi : v i ≠ 0 := hidx x
        field_simp } with hφdef
  have hφapply : ∀ (x : M) (w : L x) (u : ↥(f0 x).submodule),
      φ x w u = (((FiberBundle.trivializationAt ℂ L x).linearEquivAt ℂ x
        (FiberBundle.mem_baseSet_trivializationAt ℂ L x) w) /
        spanningPaddedCoords L s (FiberBundle.trivializationAt ℂ L x) x (idx x)) *
        (u : Fin (m + 2) → ℂ) (idx x) := by
    intro x w u
    simp [hφdef]
  have hφeval : ∀ (x : M)
      (e₀ : Bundle.Trivialization ℂ (Bundle.TotalSpace.proj (F := ℂ) (E := L))) [e₀.IsLinear ℂ]
      (hx₀ : x ∈ e₀.baseSet) (w : L x)
      (hmem : spanningPaddedCoords L s e₀ x ∈ (f0 x).submodule),
      φ x w ⟨spanningPaddedCoords L s e₀ x, hmem⟩ =
        e₀.linearEquivAt ℂ x hx₀ w := by
    intro x e₀ _ hx₀ w hmem
    set e := FiberBundle.trivializationAt ℂ L x with he
    have hx : x ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt ℂ L x
    set v := spanningPaddedCoords L s e x with hv
    set v₀ := spanningPaddedCoords L s e₀ x with hv₀
    set φc := Bundle.Trivialization.coordChangeL ℂ e e₀ x with hφc
    have hψ : ∀ z : ℂ, φc z = (φc 1) * z := by
      intro z
      calc φc z = φc (z • 1) := by simp
        _ = z • φc 1 := by rw [map_smul]
        _ = (φc 1) * z := by rw [smul_eq_mul, mul_comm]
    have hpad : v₀ = (φc 1) • v := by
      funext j
      have hce₀ := (spanningPaddedCoords_ne_zero L hs e₀ hx₀).2 j
      have hce := (spanningPaddedCoords_ne_zero L hs e hx).2 j
      simp only [hv₀, hv, Pi.smul_apply, smul_eq_mul]
      rw [hce₀, hce]
      by_cases hj : j.val < m
      · have hcoord : (e₀ ⟨x, s ⟨j.val, hj⟩ x⟩).2 =
            φc ((e ⟨x, s ⟨j.val, hj⟩ x⟩).2) :=
          (Bundle.Trivialization.coordChangeL_apply_snd ℂ e e₀
            (p := ⟨x, s ⟨j.val, hj⟩ x⟩) hx hx₀).symm
        simp only [dite_eq_left hj]
        rw [hcoord, hψ]
      · simp only [dite_eq_right hj, mul_zero]
    have hmemv : v ∈ (f0 x).submodule := by
      rw [hsub x e hx]
      exact Submodule.mem_span_singleton_self v
    have hme : (⟨v₀, hmem⟩ : ↥(f0 x).submodule) = (φc 1) • (⟨v, hmemv⟩ : ↥(f0 x).submodule) := by
      apply Subtype.ext
      show v₀ = (φc 1) • v
      exact hpad
    calc φ x w ⟨v₀, hmem⟩ = (φc 1) * (φ x w ⟨v, hmemv⟩) := by
          rw [hme]
          show φ x w ((φc 1) • (⟨v, hmemv⟩ : ↥(f0 x).submodule)) =
            (φc 1) * (φ x w ⟨v, hmemv⟩)
          rw [map_smul, smul_eq_mul]
      _ = (φc 1) * (e.linearEquivAt ℂ x hx w) := by
          congr 1
          have hvx : ∀ u : ↥(f0 x).submodule, φ x w u =
              ((e.linearEquivAt ℂ x hx w) / v (idx x)) * (u : Fin (m + 2) → ℂ) (idx x) :=
            fun u ↦ hφapply x w u
          rw [hvx ⟨v, hmemv⟩]
          exact div_mul_cancel₀ _ (hidx x)
      _ = e₀.linearEquivAt ℂ x hx₀ w := by
          simp only [Bundle.Trivialization.linearEquivAt_apply]
          have hcoord : (e₀ ⟨x, w⟩).2 = φc ((e ⟨x, w⟩).2) :=
            (Bundle.Trivialization.coordChangeL_apply_snd ℂ e e₀ (p := ⟨x, w⟩) hx hx₀).symm
          rw [hcoord]
          exact (hψ _).symm
  have hφloc : ∀ (x : M)
      (e₀ : Bundle.Trivialization ℂ (Bundle.TotalSpace.proj (F := ℂ) (E := L))) [e₀.IsLinear ℂ]
      (hx₀ : x ∈ e₀.baseSet) (i₀ : Fin (m + 2))
      (hi₀ : spanningPaddedCoords L s e₀ x i₀ ≠ 0) (w : L x) (u : ↥(f0 x).submodule),
      φ x w u = ((e₀.linearEquivAt ℂ x hx₀ w) / spanningPaddedCoords L s e₀ x i₀) *
        (u : Fin (m + 2) → ℂ) i₀ := by
    intro x e₀ _ hx₀ i₀ hi₀ w u
    have hmem₀ : spanningPaddedCoords L s e₀ x ∈ (f0 x).submodule := by
      rw [hsub x e₀ hx₀]
      exact Submodule.mem_span_singleton_self _
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1
      (by rw [← hsub x e₀ hx₀]; exact u.2)
    have hu : u = t • (⟨spanningPaddedCoords L s e₀ x, hmem₀⟩ : ↥(f0 x).submodule) := by
      apply Subtype.ext
      show (u : Fin (m + 2) → ℂ) = t • spanningPaddedCoords L s e₀ x
      exact ht.symm
    have hui : (u : Fin (m + 2) → ℂ) i₀ = t * spanningPaddedCoords L s e₀ x i₀ := by
      have h := congrFun ht i₀
      simpa [Pi.smul_apply, smul_eq_mul] using h.symm
    rw [hui, hu, map_smul, smul_eq_mul, hφeval x e₀ hx₀ w hmem₀]
    field_simp
  have hn1 : 1 ≤ m + 1 := by omega
  letI : TopologicalSpace (TotalSpace ℂ
      (fun p : Projectivization ℂ (Fin (m + 2) → ℂ) ↦ ↥p.submodule)) :=
    ((smoothTautologicalLineBundleCPn (m + 1) hn1).1.1).totalSpaceTopology
  letI : FiberBundle ℂ (fun p : Projectivization ℂ (Fin (m + 2) → ℂ) ↦ ↥p.submodule) :=
    ((smoothTautologicalLineBundleCPn (m + 1) hn1).1.1).toFiberBundle
  letI : VectorBundle ℂ ℂ (fun p : Projectivization ℂ (Fin (m + 2) → ℂ) ↦ ↥p.submodule) :=
    ((smoothTautologicalLineBundleCPn (m + 1) hn1).1.1).toVectorBundle
  letI : ((smoothTautologicalLineBundleCPn (m + 1) hn1).1.1).IsContMDiff
      𝓘(ℂ, Fin (m + 1) → ℂ) ω :=
    ((smoothTautologicalLineBundleCPn (m + 1) hn1).1.2).1
  haveI : ContMDiffVectorBundle ω ℂ
      (fun p : Projectivization ℂ (Fin (m + 2) → ℂ) ↦ ↥p.submodule)
      𝓘(ℂ, Fin (m + 1) → ℂ) :=
    VectorPrebundle.contMDiffVectorBundle _ _
  have hincl : ContMDiff (𝓘(ℂ, Fin (m + 1) → ℂ).prod 𝓘(ℂ, ℂ))
      (𝓘(ℂ, Fin (m + 1) → ℂ).prod 𝓘(ℂ, Fin (m + 2) → ℂ)) ω
      (fun z : TotalSpace ℂ (fun p : Projectivization ℂ (Fin (m + 2) → ℂ) ↦ ↥p.submodule) ↦
        (⟨z.1, (z.2 : Fin (m + 2) → ℂ)⟩ :
          TotalSpace (Fin (m + 2) → ℂ)
            (Bundle.Trivial (Projectivization ℂ (Fin (m + 2) → ℂ)) (Fin (m + 2) → ℂ)))) :=
    ((smoothTautologicalLineBundleCPn (m + 1) hn1).1.2).2.2.1
  have hHomSmoothAt : ∀ z₀ : TotalSpace ℂ L, ContMDiffAt (𝓘(ℝ, E).prod 𝓘(ℝ, ℂ))
      (𝓘(ℝ, Fin (m + 1) → ℂ).prod 𝓘(ℝ, (ℂ →L[ℂ] ℂ))) ∞
      (fun z : TotalSpace ℂ L ↦ (⟨f0 z.1, φ z.1 z.2⟩ :
        TotalSpace (ℂ →L[ℂ] ℂ)
          (fun p : Projectivization ℂ (Fin (m + 2) → ℂ) ↦ ↥p.submodule →L[ℂ] ℂ))) z₀ := by
    intro z₀
    obtain ⟨x₀, w₀⟩ := z₀
    set e₀ := FiberBundle.trivializationAt ℂ L x₀ with he₀
    have hx₀ : x₀ ∈ e₀.baseSet := FiberBundle.mem_baseSet_trivializationAt ℂ L x₀
    obtain ⟨i₀, hi₀⟩ : ∃ i : Fin (m + 2), spanningPaddedCoords L s e₀ x₀ i ≠ 0 := by
      have hv := (spanningPaddedCoords_ne_zero L hs e₀ hx₀).1
      by_contra h
      push_neg at h
      exact hv (funext h)
    set p₀ := f0 x₀ with hp₀
    have hσ : ContMDiffAt 𝓘(ℂ, Fin (m + 1) → ℂ)
        (𝓘(ℂ, Fin (m + 1) → ℂ).prod 𝓘(ℂ, ℂ)) ω
        (fun p ↦ (⟨p, (FiberBundle.trivializationAt ℂ
          (fun q : Projectivization ℂ (Fin (m + 2) → ℂ) ↦ ↥q.submodule) p₀).symmL ℂ p 1⟩ :
          TotalSpace ℂ (fun q : Projectivization ℂ (Fin (m + 2) → ℂ) ↦ ↥q.submodule))) p₀ := by
      rw [Bundle.Trivialization.contMDiffAt_section_iff
        (FiberBundle.trivializationAt ℂ
          (fun q : Projectivization ℂ (Fin (m + 2) → ℂ) ↦ ↥q.submodule) p₀)
        (FiberBundle.mem_baseSet_trivializationAt ℂ _ p₀)]
      have hconst : ContMDiffAt 𝓘(ℂ, Fin (m + 1) → ℂ) 𝓘(ℂ, ℂ) ω
          (fun _ ↦ (1 : ℂ)) p₀ := contMDiffAt_const
      refine (Filter.EventuallyEq.contMDiffAt_iff ?_).mpr hconst
      filter_upwards [(FiberBundle.trivializationAt ℂ
        (fun q : Projectivization ℂ (Fin (m + 2) → ℂ) ↦ ↥q.submodule) p₀).open_baseSet.mem_nhds
        (FiberBundle.mem_baseSet_trivializationAt ℂ _ p₀)] with p hp
      simp [((FiberBundle.trivializationAt ℂ
        (fun q : Projectivization ℂ (Fin (m + 2) → ℂ) ↦ ↥q.submodule) p₀).symmL_apply hp),
        Bundle.Trivialization.apply_mk_symm _ hp]
    have hframeℂ : ContMDiffAt 𝓘(ℂ, Fin (m + 1) → ℂ) 𝓘(ℂ, ℂ) ω
        (fun p : Projectivization ℂ (Fin (m + 2) → ℂ) ↦ (((FiberBundle.trivializationAt ℂ
          (fun q : Projectivization ℂ (Fin (m + 2) → ℂ) ↦ ↥q.submodule) p₀).symmL ℂ p 1 :
          ↥p.submodule) : Fin (m + 2) → ℂ) i₀) p₀ := by
      have hcomp := ContMDiffAt.comp p₀ (hincl _) hσ
      have hsnd : ContMDiffAt 𝓘(ℂ, Fin (m + 1) → ℂ) 𝓘(ℂ, Fin (m + 2) → ℂ) ω
          (fun p : Projectivization ℂ (Fin (m + 2) → ℂ) ↦
            (((FiberBundle.trivializationAt ℂ
              (fun q : Projectivization ℂ (Fin (m + 2) → ℂ) ↦ ↥q.submodule) p₀).symmL ℂ p 1 :
              ↥p.submodule) : Fin (m + 2) → ℂ)) p₀ := by
        refine (Filter.EventuallyEq.contMDiffAt_iff ?_).mpr
          (Bundle.contMDiffAt_totalSpace_iff.1 hcomp).2
        filter_upwards with p
        simp [Bundle.Trivial.fiberBundle_trivializationAt']
      exact ((ContinuousLinearMap.proj i₀ : (Fin (m + 2) → ℂ) →L[ℂ] ℂ).contMDiffAt).comp
        p₀ hsnd
    have hproj : ContMDiffAt (𝓘(ℝ, E).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, E) ∞
        (fun z : TotalSpace ℂ L ↦ z.1) ⟨x₀, w₀⟩ :=
      (Bundle.contMDiffAt_totalSpace_iff.1 contMDiffAt_id).1
    have hframe : ContMDiffAt (𝓘(ℝ, E).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
        (fun z : TotalSpace ℂ L ↦ (((FiberBundle.trivializationAt ℂ
          (fun q : Projectivization ℂ (Fin (m + 2) → ℂ) ↦ ↥q.submodule) p₀).symmL ℂ (f0 z.1) 1 :
          ↥(f0 z.1).submodule) : Fin (m + 2) → ℂ) i₀) ⟨x₀, w₀⟩ := by
      have h1 : ContMDiffAt 𝓘(ℝ, Fin (m + 1) → ℂ) 𝓘(ℝ, ℂ) ω _ p₀ :=
        ContMDiffAt.restrictScalars' (𝕜 := ℝ) hframeℂ
      have h2 := h1.of_le (m := (∞ : WithTop ℕ∞)) le_top
      exact h2.comp (⟨x₀, w₀⟩ : TotalSpace ℂ L)
        ((hf0sm _).comp (⟨x₀, w₀⟩ : TotalSpace ℂ L) hproj)
    have hvsm : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, Fin (m + 2) → ℂ) ∞
        (fun y ↦ spanningPaddedCoords L s e₀ y) x₀ := by
      rw [contMDiffAt_pi_module_iff]
      intro j
      by_cases hj : j.val < m
      · have hsec : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞
            (fun y ↦ (e₀ ⟨y, s ⟨j.val, hj⟩ y⟩).2) x₀ :=
          (Bundle.Trivialization.contMDiffAt_section_iff e₀ hx₀).mp
            ((s ⟨j.val, hj⟩).contMDiff x₀)
        refine (Filter.EventuallyEq.contMDiffAt_iff ?_).mpr hsec
        filter_upwards [e₀.open_baseSet.mem_nhds hx₀] with y hy
        rw [(spanningPaddedCoords_ne_zero L hs e₀ hy).2 j]
        simp only [dite_eq_left hj]
      · have hsec : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (fun _ ↦ (0 : ℂ)) x₀ :=
          contMDiffAt_const
        refine (Filter.EventuallyEq.contMDiffAt_iff ?_).mpr hsec
        filter_upwards [e₀.open_baseSet.mem_nhds hx₀] with y hy
        rw [(spanningPaddedCoords_ne_zero L hs e₀ hy).2 j]
        simp only [dite_eq_right hj]
    have hasm : ContMDiffAt (𝓘(ℝ, E).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
        (fun z : TotalSpace ℂ L ↦ (e₀ z).2) ⟨x₀, w₀⟩ :=
      Bundle.TotalSpace.contMDiffAt_trivializationAt_snd (⟨x₀, w₀⟩ : TotalSpace ℂ L)
    have hb : ContMDiffAt (𝓘(ℝ, E).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
        (fun z : TotalSpace ℂ L ↦ (spanningPaddedCoords L s e₀ z.1 i₀)⁻¹) ⟨x₀, w₀⟩ := by
      have h1 : ContMDiffAt (𝓘(ℝ, E).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
          (fun z : TotalSpace ℂ L ↦ spanningPaddedCoords L s e₀ z.1 i₀) ⟨x₀, w₀⟩ :=
        (contMDiffAt_pi_module_iff.1 (hvsm.comp (⟨x₀, w₀⟩ : TotalSpace ℂ L) hproj)) i₀
      exact h1.inv₀ hi₀
    have hc : ContMDiffAt (𝓘(ℝ, E).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, (ℂ →L[ℂ] ℂ)) ∞
        (fun z : TotalSpace ℂ L ↦ (((e₀ z).2 *
          ((spanningPaddedCoords L s e₀ z.1 i₀)⁻¹ *
            (((FiberBundle.trivializationAt ℂ
              (fun q : Projectivization ℂ (Fin (m + 2) → ℂ) ↦ ↥q.submodule) p₀).symmL ℂ
              (f0 z.1) 1 : ↥(f0 z.1).submodule) : Fin (m + 2) → ℂ) i₀)) •
          ContinuousLinearMap.id ℂ ℂ)) ⟨x₀, w₀⟩ :=
      ((ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℂ ℂ)
        (ContinuousLinearMap.id ℂ ℂ)).restrictScalars ℝ).contMDiffAt.comp
        (⟨x₀, w₀⟩ : TotalSpace ℂ L) (hasm.mul (hb.mul hframe))
    refine (Bundle.contMDiffAt_totalSpace_iff).mpr
      ⟨(hf0sm _).comp (⟨x₀, w₀⟩ : TotalSpace ℂ L) hproj, ?_⟩
    refine (Filter.EventuallyEq.contMDiffAt_iff ?_).mpr hc
    have hcont : ContinuousAt (fun y ↦ spanningPaddedCoords L s e₀ y i₀) x₀ :=
      ((contMDiffAt_pi_module_iff.1 hvsm) i₀).continuousAt
    have hev1 : ∀ᶠ z in 𝓝 (⟨x₀, w₀⟩ : TotalSpace ℂ L), z.1 ∈ e₀.baseSet :=
      Filter.Tendsto.eventually hproj.continuousAt (e₀.open_baseSet.mem_nhds hx₀)
    have hev2 : ∀ᶠ z in 𝓝 (⟨x₀, w₀⟩ : TotalSpace ℂ L),
        spanningPaddedCoords L s e₀ z.1 i₀ ≠ 0 :=
      Filter.Tendsto.eventually (f := fun z : TotalSpace ℂ L ↦ z.1) hproj.continuousAt
        (ContinuousAt.eventually_ne hcont hi₀)
    filter_upwards [hev1, hev2] with z hz1 hz2
    show (FiberBundle.trivializationAt (ℂ →L[ℂ] ℂ)
        (fun p : Projectivization ℂ (Fin (m + 2) → ℂ) ↦ ↥p.submodule →L[ℂ] ℂ) p₀
        ⟨f0 z.1, φ z.1 z.2⟩).2 =
      (((e₀ z).2 * ((spanningPaddedCoords L s e₀ z.1 i₀)⁻¹ *
        (((FiberBundle.trivializationAt ℂ
          (fun q : Projectivization ℂ (Fin (m + 2) → ℂ) ↦ ↥q.submodule) p₀).symmL ℂ
          (f0 z.1) 1 : ↥(f0 z.1).submodule) : Fin (m + 2) → ℂ) i₀)) •
        ContinuousLinearMap.id ℂ ℂ)
    apply ContinuousLinearMap.ext
    intro t
    have hframe_eq : (φ z.1 z.2) ((FiberBundle.trivializationAt ℂ
        (fun q : Projectivization ℂ (Fin (m + 2) → ℂ) ↦ ↥q.submodule) p₀).symmL ℂ
        (f0 z.1) 1) =
        (e₀ z).2 * ((spanningPaddedCoords L s e₀ z.1 i₀)⁻¹ *
          (((FiberBundle.trivializationAt ℂ
            (fun q : Projectivization ℂ (Fin (m + 2) → ℂ) ↦ ↥q.submodule) p₀).symmL ℂ
            (f0 z.1) 1 : ↥(f0 z.1).submodule) : Fin (m + 2) → ℂ) i₀) := by
      rw [hφloc z.1 e₀ hz1 i₀ hz2 z.2 ((FiberBundle.trivializationAt ℂ
        (fun q : Projectivization ℂ (Fin (m + 2) → ℂ) ↦ ↥q.submodule) p₀).symmL ℂ
        (f0 z.1) 1), Bundle.Trivialization.linearEquivAt_apply, div_eq_mul_inv, mul_assoc]
    have hsm : (FiberBundle.trivializationAt ℂ
        (fun q : Projectivization ℂ (Fin (m + 2) → ℂ) ↦ ↥q.submodule) p₀).symmL ℂ
        (f0 z.1) t =
        t • (FiberBundle.trivializationAt ℂ
          (fun q : Projectivization ℂ (Fin (m + 2) → ℂ) ↦ ↥q.submodule) p₀).symmL ℂ
          (f0 z.1) 1 := by
      rw [← map_smul]
      simp
    simp only [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
      ContinuousLinearMap.comp_apply,
      Bundle.Trivial.fiberBundle_trivializationAt',
      Bundle.Trivial.continuousLinearMapAt_trivialization, ContinuousLinearMap.id_apply, hsm,
      map_smul, smul_eq_mul, hframe_eq, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.id_apply, mul_comm]
  have hInvSmoothAt : ∀ z₀ : TotalSpace (ℂ →L[ℂ] ℂ)
      ((⟨f0, hf0sm.continuous⟩ : C(M, Projectivization ℂ (Fin (m + 2) → ℂ))) *ᵖ
        (fun p : Projectivization ℂ (Fin (m + 2) → ℂ) ↦ ↥p.submodule →L[ℂ] ℂ)),
      ContMDiffAt (𝓘(ℝ, E).prod 𝓘(ℝ, (ℂ →L[ℂ] ℂ))) (𝓘(ℝ, E).prod 𝓘(ℝ, ℂ)) ∞
      (fun z ↦ (⟨z.1, (φ z.1).symm z.2⟩ : TotalSpace ℂ L)) z₀ := by
    intro z₀
    obtain ⟨x₀, ψ₀⟩ := z₀
    set e₀ := FiberBundle.trivializationAt ℂ L x₀ with he₀
    have hx₀ : x₀ ∈ e₀.baseSet := FiberBundle.mem_baseSet_trivializationAt ℂ L x₀
    obtain ⟨i₀, hi₀⟩ : ∃ i : Fin (m + 2), spanningPaddedCoords L s e₀ x₀ i ≠ 0 := by
      have hv := (spanningPaddedCoords_ne_zero L hs e₀ hx₀).1
      by_contra h
      push_neg at h
      exact hv (funext h)
    set p₀ := f0 x₀ with hp₀
    have hσ : ContMDiffAt 𝓘(ℂ, Fin (m + 1) → ℂ)
        (𝓘(ℂ, Fin (m + 1) → ℂ).prod 𝓘(ℂ, ℂ)) ω
        (fun p ↦ (⟨p, (FiberBundle.trivializationAt ℂ
          (fun q : Projectivization ℂ (Fin (m + 2) → ℂ) ↦ ↥q.submodule) p₀).symmL ℂ p 1⟩ :
          TotalSpace ℂ (fun q : Projectivization ℂ (Fin (m + 2) → ℂ) ↦ ↥q.submodule))) p₀ := by
      rw [Bundle.Trivialization.contMDiffAt_section_iff
        (FiberBundle.trivializationAt ℂ
          (fun q : Projectivization ℂ (Fin (m + 2) → ℂ) ↦ ↥q.submodule) p₀)
        (FiberBundle.mem_baseSet_trivializationAt ℂ _ p₀)]
      have hconst : ContMDiffAt 𝓘(ℂ, Fin (m + 1) → ℂ) 𝓘(ℂ, ℂ) ω
          (fun _ ↦ (1 : ℂ)) p₀ := contMDiffAt_const
      refine (Filter.EventuallyEq.contMDiffAt_iff ?_).mpr hconst
      filter_upwards [(FiberBundle.trivializationAt ℂ
        (fun q : Projectivization ℂ (Fin (m + 2) → ℂ) ↦ ↥q.submodule) p₀).open_baseSet.mem_nhds
        (FiberBundle.mem_baseSet_trivializationAt ℂ _ p₀)] with p hp
      simp [((FiberBundle.trivializationAt ℂ
        (fun q : Projectivization ℂ (Fin (m + 2) → ℂ) ↦ ↥q.submodule) p₀).symmL_apply hp),
        Bundle.Trivialization.apply_mk_symm _ hp]
    have hframeℂ : ContMDiffAt 𝓘(ℂ, Fin (m + 1) → ℂ) 𝓘(ℂ, ℂ) ω
        (fun p : Projectivization ℂ (Fin (m + 2) → ℂ) ↦ (((FiberBundle.trivializationAt ℂ
          (fun q : Projectivization ℂ (Fin (m + 2) → ℂ) ↦ ↥q.submodule) p₀).symmL ℂ p 1 :
          ↥p.submodule) : Fin (m + 2) → ℂ) i₀) p₀ := by
      have hcomp := ContMDiffAt.comp p₀ (hincl _) hσ
      have hsnd : ContMDiffAt 𝓘(ℂ, Fin (m + 1) → ℂ) 𝓘(ℂ, Fin (m + 2) → ℂ) ω
          (fun p : Projectivization ℂ (Fin (m + 2) → ℂ) ↦
            (((FiberBundle.trivializationAt ℂ
              (fun q : Projectivization ℂ (Fin (m + 2) → ℂ) ↦ ↥q.submodule) p₀).symmL ℂ p 1 :
              ↥p.submodule) : Fin (m + 2) → ℂ)) p₀ := by
        refine (Filter.EventuallyEq.contMDiffAt_iff ?_).mpr
          (Bundle.contMDiffAt_totalSpace_iff.1 hcomp).2
        filter_upwards with p
        simp [Bundle.Trivial.fiberBundle_trivializationAt']
      exact ((ContinuousLinearMap.proj i₀ : (Fin (m + 2) → ℂ) →L[ℂ] ℂ).contMDiffAt).comp
        p₀ hsnd
    have hframeM : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞
        (fun x ↦ (((FiberBundle.trivializationAt ℂ
          (fun q : Projectivization ℂ (Fin (m + 2) → ℂ) ↦ ↥q.submodule) p₀).symmL ℂ
          (f0 x) 1 : ↥(f0 x).submodule) : Fin (m + 2) → ℂ) i₀) x₀ := by
      have h1 : ContMDiffAt 𝓘(ℝ, Fin (m + 1) → ℂ) 𝓘(ℝ, ℂ) ω _ p₀ :=
        ContMDiffAt.restrictScalars' (𝕜 := ℝ) hframeℂ
      have h2 := h1.of_le (m := (∞ : WithTop ℕ∞)) le_top
      exact h2.comp x₀ (hf0sm x₀)
    have hprojP : ContMDiffAt (𝓘(ℝ, E).prod 𝓘(ℝ, (ℂ →L[ℂ] ℂ))) 𝓘(ℝ, E) ∞
        (fun z : TotalSpace (ℂ →L[ℂ] ℂ)
          ((⟨f0, hf0sm.continuous⟩ : C(M, Projectivization ℂ (Fin (m + 2) → ℂ))) *ᵖ
            (fun p : Projectivization ℂ (Fin (m + 2) → ℂ) ↦ ↥p.submodule →L[ℂ] ℂ)) ↦
          z.1) ⟨x₀, ψ₀⟩ :=
      (Bundle.contMDiffAt_totalSpace_iff.1 contMDiffAt_id).1
    have hframe : ContMDiffAt (𝓘(ℝ, E).prod 𝓘(ℝ, (ℂ →L[ℂ] ℂ))) 𝓘(ℝ, ℂ) ∞
        (fun z : TotalSpace (ℂ →L[ℂ] ℂ)
          ((⟨f0, hf0sm.continuous⟩ : C(M, Projectivization ℂ (Fin (m + 2) → ℂ))) *ᵖ
            (fun p : Projectivization ℂ (Fin (m + 2) → ℂ) ↦ ↥p.submodule →L[ℂ] ℂ)) ↦
          (((FiberBundle.trivializationAt ℂ
            (fun q : Projectivization ℂ (Fin (m + 2) → ℂ) ↦ ↥q.submodule) p₀).symmL ℂ
            (f0 z.1) 1 : ↥(f0 z.1).submodule) : Fin (m + 2) → ℂ) i₀) ⟨x₀, ψ₀⟩ :=
      hframeM.comp (⟨x₀, ψ₀⟩ : TotalSpace (ℂ →L[ℂ] ℂ)
        ((⟨f0, hf0sm.continuous⟩ : C(M, Projectivization ℂ (Fin (m + 2) → ℂ))) *ᵖ
          (fun p : Projectivization ℂ (Fin (m + 2) → ℂ) ↦ ↥p.submodule →L[ℂ] ℂ))) hprojP
    have hvsm : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, Fin (m + 2) → ℂ) ∞
        (fun y ↦ spanningPaddedCoords L s e₀ y) x₀ := by
      rw [contMDiffAt_pi_module_iff]
      intro j
      by_cases hj : j.val < m
      · have hsec : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞
            (fun y ↦ (e₀ ⟨y, s ⟨j.val, hj⟩ y⟩).2) x₀ :=
          (Bundle.Trivialization.contMDiffAt_section_iff e₀ hx₀).mp
            ((s ⟨j.val, hj⟩).contMDiff x₀)
        refine (Filter.EventuallyEq.contMDiffAt_iff ?_).mpr hsec
        filter_upwards [e₀.open_baseSet.mem_nhds hx₀] with y hy
        rw [(spanningPaddedCoords_ne_zero L hs e₀ hy).2 j]
        simp only [dite_eq_left hj]
      · have hsec : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (fun _ ↦ (0 : ℂ)) x₀ :=
          contMDiffAt_const
        refine (Filter.EventuallyEq.contMDiffAt_iff ?_).mpr hsec
        filter_upwards [e₀.open_baseSet.mem_nhds hx₀] with y hy
        rw [(spanningPaddedCoords_ne_zero L hs e₀ hy).2 j]
        simp only [dite_eq_right hj]
    have hvi : ContMDiffAt (𝓘(ℝ, E).prod 𝓘(ℝ, (ℂ →L[ℂ] ℂ))) 𝓘(ℝ, ℂ) ∞
        (fun z : TotalSpace (ℂ →L[ℂ] ℂ)
          ((⟨f0, hf0sm.continuous⟩ : C(M, Projectivization ℂ (Fin (m + 2) → ℂ))) *ᵖ
            (fun p : Projectivization ℂ (Fin (m + 2) → ℂ) ↦ ↥p.submodule →L[ℂ] ℂ)) ↦
          spanningPaddedCoords L s e₀ z.1 i₀) ⟨x₀, ψ₀⟩ :=
      (contMDiffAt_pi_module_iff.1 (hvsm.comp (⟨x₀, ψ₀⟩ : TotalSpace (ℂ →L[ℂ] ℂ)
        ((⟨f0, hf0sm.continuous⟩ : C(M, Projectivization ℂ (Fin (m + 2) → ℂ))) *ᵖ
          (fun p : Projectivization ℂ (Fin (m + 2) → ℂ) ↦ ↥p.submodule →L[ℂ] ℂ))) hprojP)) i₀
    have hτsnd : ContMDiffAt (𝓘(ℝ, E).prod 𝓘(ℝ, (ℂ →L[ℂ] ℂ))) 𝓘(ℝ, (ℂ →L[ℂ] ℂ)) ∞
        (fun z : TotalSpace (ℂ →L[ℂ] ℂ)
          ((⟨f0, hf0sm.continuous⟩ : C(M, Projectivization ℂ (Fin (m + 2) → ℂ))) *ᵖ
            (fun p : Projectivization ℂ (Fin (m + 2) → ℂ) ↦ ↥p.submodule →L[ℂ] ℂ)) ↦
          ((FiberBundle.trivializationAt (ℂ →L[ℂ] ℂ)
            ((⟨f0, hf0sm.continuous⟩ : C(M, Projectivization ℂ (Fin (m + 2) → ℂ))) *ᵖ
              (fun p : Projectivization ℂ (Fin (m + 2) → ℂ) ↦ ↥p.submodule →L[ℂ] ℂ)) x₀) z).2)
        ⟨x₀, ψ₀⟩ :=
      Bundle.TotalSpace.contMDiffAt_trivializationAt_snd (⟨x₀, ψ₀⟩ : TotalSpace (ℂ →L[ℂ] ℂ)
        ((⟨f0, hf0sm.continuous⟩ : C(M, Projectivization ℂ (Fin (m + 2) → ℂ))) *ᵖ
          (fun p : Projectivization ℂ (Fin (m + 2) → ℂ) ↦ ↥p.submodule →L[ℂ] ℂ)))
    have hτ1 : ContMDiffAt (𝓘(ℝ, E).prod 𝓘(ℝ, (ℂ →L[ℂ] ℂ))) 𝓘(ℝ, ℂ) ∞
        (fun z : TotalSpace (ℂ →L[ℂ] ℂ)
          ((⟨f0, hf0sm.continuous⟩ : C(M, Projectivization ℂ (Fin (m + 2) → ℂ))) *ᵖ
            (fun p : Projectivization ℂ (Fin (m + 2) → ℂ) ↦ ↥p.submodule →L[ℂ] ℂ)) ↦
          ((FiberBundle.trivializationAt (ℂ →L[ℂ] ℂ)
            ((⟨f0, hf0sm.continuous⟩ : C(M, Projectivization ℂ (Fin (m + 2) → ℂ))) *ᵖ
              (fun p : Projectivization ℂ (Fin (m + 2) → ℂ) ↦ ↥p.submodule →L[ℂ] ℂ)) x₀) z).2 1)
        ⟨x₀, ψ₀⟩ :=
      TauCeti.contMDiffAt_clm_apply_of_isScalarTower.1 hτsnd 1
    have hframe_ne0 : (FiberBundle.trivializationAt ℂ
        (fun q : Projectivization ℂ (Fin (m + 2) → ℂ) ↦ ↥q.submodule) p₀).symmL ℂ p₀ 1 ≠ 0 := by
      intro h0
      have h1 : ((FiberBundle.trivializationAt ℂ
          (fun q : Projectivization ℂ (Fin (m + 2) → ℂ) ↦ ↥q.submodule) p₀)
          ⟨p₀, (FiberBundle.trivializationAt ℂ
            (fun q : Projectivization ℂ (Fin (m + 2) → ℂ) ↦ ↥q.submodule) p₀).symmL ℂ
            p₀ 1⟩).2 = 1 := by
        rw [(FiberBundle.trivializationAt ℂ
          (fun q : Projectivization ℂ (Fin (m + 2) → ℂ) ↦ ↥q.submodule) p₀).symmL_apply
          (FiberBundle.mem_baseSet_trivializationAt ℂ _ p₀)]
        simp [Bundle.Trivialization.apply_mk_symm _
          (FiberBundle.mem_baseSet_trivializationAt ℂ _ p₀)]
      rw [h0] at h1
      have h2 : ((FiberBundle.trivializationAt ℂ
          (fun q : Projectivization ℂ (Fin (m + 2) → ℂ) ↦ ↥q.submodule) p₀)
          ⟨p₀, (0 : ↥p₀.submodule)⟩).2 = 0 := by
        have h := Bundle.Trivialization.linearEquivAt_apply (R := ℂ)
          (FiberBundle.trivializationAt ℂ
            (fun q : Projectivization ℂ (Fin (m + 2) → ℂ) ↦ ↥q.submodule) p₀) p₀
          (FiberBundle.mem_baseSet_trivializationAt ℂ _ p₀) (0 : ↥p₀.submodule)
        rw [← h]
        exact map_zero _
      rw [h2] at h1
      exact zero_ne_one h1
    have hfr0 : (((FiberBundle.trivializationAt ℂ
        (fun q : Projectivization ℂ (Fin (m + 2) → ℂ) ↦ ↥q.submodule) p₀).symmL ℂ p₀ 1 :
        ↥p₀.submodule) : Fin (m + 2) → ℂ) i₀ ≠ 0 := by
      obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1
        (by rw [← hsub x₀ e₀ hx₀]; exact ((FiberBundle.trivializationAt ℂ
            (fun q : Projectivization ℂ (Fin (m + 2) → ℂ) ↦ ↥q.submodule) p₀).symmL ℂ
            p₀ 1).2)
      have ht0 : t ≠ 0 := by
        intro ht0
        apply hframe_ne0
        apply Subtype.ext
        show (((FiberBundle.trivializationAt ℂ
            (fun q : Projectivization ℂ (Fin (m + 2) → ℂ) ↦ ↥q.submodule) p₀).symmL ℂ
            p₀ 1 : ↥p₀.submodule) : Fin (m + 2) → ℂ) = 0
        rw [← ht, ht0]
        exact zero_smul ℂ _
      have hfi : (((FiberBundle.trivializationAt ℂ
          (fun q : Projectivization ℂ (Fin (m + 2) → ℂ) ↦ ↥q.submodule) p₀).symmL ℂ p₀ 1 :
          ↥p₀.submodule) : Fin (m + 2) → ℂ) i₀ =
          t * spanningPaddedCoords L s e₀ x₀ i₀ := by
        have h := congrFun ht i₀
        simpa [Pi.smul_apply, smul_eq_mul] using h.symm
      rw [hfi]
      exact mul_ne_zero ht0 hi₀
    have hcont : ContinuousAt (fun y ↦ spanningPaddedCoords L s e₀ y i₀) x₀ :=
      ((contMDiffAt_pi_module_iff.1 hvsm) i₀).continuousAt
    have hev1 : ∀ᶠ z in 𝓝 (⟨x₀, ψ₀⟩ : TotalSpace (ℂ →L[ℂ] ℂ)
        ((⟨f0, hf0sm.continuous⟩ : C(M, Projectivization ℂ (Fin (m + 2) → ℂ))) *ᵖ
          (fun p : Projectivization ℂ (Fin (m + 2) → ℂ) ↦ ↥p.submodule →L[ℂ] ℂ))),
        z.1 ∈ e₀.baseSet :=
      Filter.Tendsto.eventually hprojP.continuousAt (e₀.open_baseSet.mem_nhds hx₀)
    have hev2 : ∀ᶠ z in 𝓝 (⟨x₀, ψ₀⟩ : TotalSpace (ℂ →L[ℂ] ℂ)
        ((⟨f0, hf0sm.continuous⟩ : C(M, Projectivization ℂ (Fin (m + 2) → ℂ))) *ᵖ
          (fun p : Projectivization ℂ (Fin (m + 2) → ℂ) ↦ ↥p.submodule →L[ℂ] ℂ))),
        spanningPaddedCoords L s e₀ z.1 i₀ ≠ 0 :=
      Filter.Tendsto.eventually (f := fun z : TotalSpace (ℂ →L[ℂ] ℂ)
        ((⟨f0, hf0sm.continuous⟩ : C(M, Projectivization ℂ (Fin (m + 2) → ℂ))) *ᵖ
          (fun p : Projectivization ℂ (Fin (m + 2) → ℂ) ↦ ↥p.submodule →L[ℂ] ℂ)) ↦ z.1)
        hprojP.continuousAt (ContinuousAt.eventually_ne hcont hi₀)
    have hev3 : ∀ᶠ z in 𝓝 (⟨x₀, ψ₀⟩ : TotalSpace (ℂ →L[ℂ] ℂ)
        ((⟨f0, hf0sm.continuous⟩ : C(M, Projectivization ℂ (Fin (m + 2) → ℂ))) *ᵖ
          (fun p : Projectivization ℂ (Fin (m + 2) → ℂ) ↦ ↥p.submodule →L[ℂ] ℂ))),
        (((FiberBundle.trivializationAt ℂ
          (fun q : Projectivization ℂ (Fin (m + 2) → ℂ) ↦ ↥q.submodule) p₀).symmL ℂ
          (f0 z.1) 1 : ↥(f0 z.1).submodule) : Fin (m + 2) → ℂ) i₀ ≠ 0 :=
      Filter.Tendsto.eventually (f := fun z : TotalSpace (ℂ →L[ℂ] ℂ)
        ((⟨f0, hf0sm.continuous⟩ : C(M, Projectivization ℂ (Fin (m + 2) → ℂ))) *ᵖ
          (fun p : Projectivization ℂ (Fin (m + 2) → ℂ) ↦ ↥p.submodule →L[ℂ] ℂ)) ↦ z.1)
        hprojP.continuousAt (hframeM.continuousAt.eventually_ne hfr0)
    refine (Bundle.contMDiffAt_totalSpace_iff).mpr ⟨hprojP, ?_⟩
    refine (Filter.EventuallyEq.contMDiffAt_iff ?_).mpr
      (hvi.mul ((hframe.inv₀ hfr0).mul hτ1))
    filter_upwards [hev1, hev2, hev3] with z hz1 hz2 hz3
    show (e₀ ⟨z.1, (φ z.1).symm z.2⟩).2 =
      spanningPaddedCoords L s e₀ z.1 i₀ *
        (((((FiberBundle.trivializationAt ℂ
          (fun q : Projectivization ℂ (Fin (m + 2) → ℂ) ↦ ↥q.submodule) p₀).symmL ℂ
          (f0 z.1) 1 : ↥(f0 z.1).submodule) : Fin (m + 2) → ℂ) i₀)⁻¹ *
        (((FiberBundle.trivializationAt (ℂ →L[ℂ] ℂ)
          ((⟨f0, hf0sm.continuous⟩ : C(M, Projectivization ℂ (Fin (m + 2) → ℂ))) *ᵖ
            (fun p : Projectivization ℂ (Fin (m + 2) → ℂ) ↦ ↥p.submodule →L[ℂ] ℂ)) x₀) z).2 1))
    set ψ : ↥(f0 z.1).submodule →L[ℂ] ℂ := z.2 with hψdef
    have hmem : spanningPaddedCoords L s e₀ z.1 ∈ (f0 z.1).submodule := by
      rw [hsub z.1 e₀ hz1]
      exact Submodule.mem_span_singleton_self _
    have hτz : ((FiberBundle.trivializationAt (ℂ →L[ℂ] ℂ)
        ((⟨f0, hf0sm.continuous⟩ : C(M, Projectivization ℂ (Fin (m + 2) → ℂ))) *ᵖ
          (fun p : Projectivization ℂ (Fin (m + 2) → ℂ) ↦ ↥p.submodule →L[ℂ] ℂ)) x₀) z).2 1 =
        ψ ((FiberBundle.trivializationAt ℂ
          (fun q : Projectivization ℂ (Fin (m + 2) → ℂ) ↦ ↥q.submodule) p₀).symmL ℂ
          (f0 z.1) 1) := by
      have h1 : ((FiberBundle.trivializationAt (ℂ →L[ℂ] ℂ)
            ((⟨f0, hf0sm.continuous⟩ : C(M, Projectivization ℂ (Fin (m + 2) → ℂ))) *ᵖ
              (fun p : Projectivization ℂ (Fin (m + 2) → ℂ) ↦ ↥p.submodule →L[ℂ] ℂ)) x₀) z).2 =
          ((FiberBundle.trivializationAt (ℂ →L[ℂ] ℂ)
            (fun p : Projectivization ℂ (Fin (m + 2) → ℂ) ↦ ↥p.submodule →L[ℂ] ℂ)
            (f0 x₀)) ⟨f0 z.1, z.2⟩).2 := by
        simp only [FiberBundle.trivializationAt]
        conv_lhs => rw [FiberBundle.pullback_trivializationAt']
        rw [Bundle.Trivialization.pullback_apply]
        simp only [Bundle.Pullback.lift, ContinuousMap.coe_mk]
      rw [h1]
      simp only [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
        Bundle.Trivial.fiberBundle_trivializationAt',
        Bundle.Trivial.continuousLinearMapAt_trivialization, ContinuousLinearMap.id_apply, hp₀,
        hψdef]
      rfl
    have hff : ((FiberBundle.trivializationAt ℂ
        (fun q : Projectivization ℂ (Fin (m + 2) → ℂ) ↦ ↥q.submodule) p₀).symmL ℂ
        (f0 z.1) 1) =
        ((((FiberBundle.trivializationAt ℂ
          (fun q : Projectivization ℂ (Fin (m + 2) → ℂ) ↦ ↥q.submodule) p₀).symmL ℂ
          (f0 z.1) 1 : ↥(f0 z.1).submodule) : Fin (m + 2) → ℂ) i₀) •
        (⟨Projectivization.normalizedRep (LinearMap.proj i₀) (f0 z.1),
          Projectivization.normalizedRep_mem_submodule _ _⟩ : ↥(f0 z.1).submodule) := by
      apply Subtype.ext
      show (((FiberBundle.trivializationAt ℂ
          (fun q : Projectivization ℂ (Fin (m + 2) → ℂ) ↦ ↥q.submodule) p₀).symmL ℂ
          (f0 z.1) 1 : ↥(f0 z.1).submodule) : Fin (m + 2) → ℂ) =
        ((((FiberBundle.trivializationAt ℂ
          (fun q : Projectivization ℂ (Fin (m + 2) → ℂ) ↦ ↥q.submodule) p₀).symmL ℂ
          (f0 z.1) 1 : ↥(f0 z.1).submodule) : Fin (m + 2) → ℂ) i₀) •
          Projectivization.normalizedRep (LinearMap.proj i₀) (f0 z.1)
      obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1
        (by rw [← hsub z.1 e₀ hz1]; exact ((FiberBundle.trivializationAt ℂ
            (fun q : Projectivization ℂ (Fin (m + 2) → ℂ) ↦ ↥q.submodule) p₀).symmL ℂ
            (f0 z.1) 1).2)
      rw [← ht, hf0 z.1 e₀ hz1, Projectivization.normalizedRep_mk]
      simp only [LinearMap.proj_apply, smul_smul, Pi.smul_apply, smul_eq_mul]
      congr 1
      exact (mul_inv_cancel_right₀ hz2 t).symm
    calc (e₀ ⟨z.1, (φ z.1).symm z.2⟩).2
        = ψ ⟨spanningPaddedCoords L s e₀ z.1, hmem⟩ := by
          rw [← Bundle.Trivialization.linearEquivAt_apply (R := ℂ) e₀ z.1 hz1
              ((φ z.1).symm ψ),
            ← hφeval z.1 e₀ hz1 _ hmem, LinearEquiv.apply_symm_apply]
      _ = spanningPaddedCoords L s e₀ z.1 i₀ *
            (ψ
              ⟨Projectivization.normalizedRep (LinearMap.proj i₀) (f0 z.1),
                Projectivization.normalizedRep_mem_submodule _ _⟩) := by
          have hvv : (⟨spanningPaddedCoords L s e₀ z.1, hmem⟩ : ↥(f0 z.1).submodule) =
              spanningPaddedCoords L s e₀ z.1 i₀ •
              (⟨Projectivization.normalizedRep (LinearMap.proj i₀) (f0 z.1),
                Projectivization.normalizedRep_mem_submodule _ _⟩ : ↥(f0 z.1).submodule) := by
            apply Subtype.ext
            show spanningPaddedCoords L s e₀ z.1 =
              spanningPaddedCoords L s e₀ z.1 i₀ •
                Projectivization.normalizedRep (LinearMap.proj i₀) (f0 z.1)
            rw [hf0 z.1 e₀ hz1, Projectivization.normalizedRep_mk]
            simp [smul_smul, mul_inv_cancel₀ hz2]
          rw [hvv, map_smul, smul_eq_mul]
      _ = spanningPaddedCoords L s e₀ z.1 i₀ *
            (((((FiberBundle.trivializationAt ℂ
              (fun q : Projectivization ℂ (Fin (m + 2) → ℂ) ↦ ↥q.submodule) p₀).symmL ℂ
              (f0 z.1) 1 : ↥(f0 z.1).submodule) : Fin (m + 2) → ℂ) i₀)⁻¹ *
            (((FiberBundle.trivializationAt (ℂ →L[ℂ] ℂ)
              ((⟨f0, hf0sm.continuous⟩ : C(M, Projectivization ℂ (Fin (m + 2) → ℂ))) *ᵖ
                (fun p : Projectivization ℂ (Fin (m + 2) → ℂ) ↦ ↥p.submodule →L[ℂ] ℂ)) x₀) z).2 1)) := by
          rw [hτz]
          have hψfr : ψ ((FiberBundle.trivializationAt ℂ
              (fun q : Projectivization ℂ (Fin (m + 2) → ℂ) ↦ ↥q.submodule) p₀).symmL ℂ
              (f0 z.1) 1) =
              ((((FiberBundle.trivializationAt ℂ
                (fun q : Projectivization ℂ (Fin (m + 2) → ℂ) ↦ ↥q.submodule) p₀).symmL ℂ
                (f0 z.1) 1 : ↥(f0 z.1).submodule) : Fin (m + 2) → ℂ) i₀) *
              ψ ⟨Projectivization.normalizedRep (LinearMap.proj i₀) (f0 z.1),
                Projectivization.normalizedRep_mem_submodule _ _⟩ := by
            have h := congrArg (fun u ↦ ψ u) hff
            rwa [map_smul, smul_eq_mul] at h
          rw [hψfr]
          congr 1
          rw [← mul_assoc, inv_mul_cancel₀ hz3, one_mul]
  refine ⟨m + 1, by omega, ⟨f0, hf0sm⟩, φ, ?_, ?_⟩
  · have hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, Fin (m + 1) → ℂ) ∞
        (⟨f0, hf0sm.continuous⟩ : C(M, Projectivization ℂ (Fin (m + 2) → ℂ))) := hf0sm
    have hFwdSynth : ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, E).prod 𝓘(ℝ, (ℂ →L[ℂ] ℂ))) ∞
        (fun z : TotalSpace ℂ L ↦ (⟨z.1, φ z.1 z.2⟩ :
          TotalSpace (ℂ →L[ℂ] ℂ)
            ((⟨f0, hf0sm.continuous⟩ : C(M, Projectivization ℂ (Fin (m + 2) → ℂ))) *ᵖ
              (fun p : Projectivization ℂ (Fin (m + 2) → ℂ) ↦ ↥p.submodule →L[ℂ] ℂ)))) := by
      refine (Bundle.Pullback.contMDiff_iff _ hg).mpr ⟨?_, ?_⟩
      · intro y
        have hproj : ContMDiffAt (𝓘(ℝ, E).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, E) ∞
            (fun z : TotalSpace ℂ L ↦ z.1) y :=
          (Bundle.contMDiffAt_totalSpace_iff.1 contMDiffAt_id).1
        exact hproj
      · intro y
        exact hHomSmoothAt y
    exact fun z ↦ (smoothTautologicalLineBundleCPn_snd_contMDiffAt_pullback_codomain_iff
      (m + 1) hn1
      (⟨f0, hf0sm.continuous⟩ : C(M, Projectivization ℂ (Fin (m + 2) → ℂ))) _ z).2
        (hFwdSynth z)
  · exact fun z ↦ (smoothTautologicalLineBundleCPn_snd_contMDiffAt_pullback_iff (m + 1) hn1
      (⟨f0, hf0sm.continuous⟩ : C(M, Projectivization ℂ (Fin (m + 2) → ℂ))) _ z).2
        (hInvSmoothAt z)

end HodgeAtoms
