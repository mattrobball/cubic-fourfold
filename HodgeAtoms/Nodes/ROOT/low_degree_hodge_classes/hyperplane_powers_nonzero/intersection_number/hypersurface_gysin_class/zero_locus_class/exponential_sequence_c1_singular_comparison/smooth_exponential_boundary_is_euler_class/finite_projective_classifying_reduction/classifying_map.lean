module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import TauCeti.Geometry.Manifold.Instances.Projectivization
import SymplecticGeometry.Geometry.Manifold.Projectivization.Action
import TauCeti.Topology.VectorBundle.Trivialization
public section

namespace HodgeAtoms

open Bundle
open scoped Manifold ContDiff Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {M : Type} [TopologicalSpace M] [ChartedSpace E M]
variable [IsManifold 𝓘(ℝ, E) ∞ M]
variable (L : M → Type) [∀ x, AddCommGroup (L x)] [∀ x, Module ℂ (L x)]
variable [∀ x, TopologicalSpace (L x)] [TopologicalSpace (TotalSpace ℂ L)]
variable [FiberBundle ℂ L] [VectorBundle ℂ ℂ L] [VectorBundle ℝ ℂ L]
variable [ContMDiffVectorBundle ∞ ℂ L 𝓘(ℝ, E)]

/-- The homogeneous coordinates of a family of sections in a trivialization, padded by two
zero coordinates. -/
@[blueprint "spanning_padded_coords"]
noncomputable def spanningPaddedCoords {m : ℕ} (s : Fin m → ContMDiffSection (𝓘(ℝ, E)) ℂ ∞ L)
    (e : Bundle.Trivialization ℂ (Bundle.TotalSpace.proj (F := ℂ) (E := L))) (x : M) :
    Fin (m + 2) → ℂ :=
  fun j ↦ if h : j.val < m then (e ⟨x, s ⟨j.val, h⟩ x⟩).2 else 0

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [VectorBundle ℂ ℂ L]
  [VectorBundle ℝ ℂ L] [ContMDiffVectorBundle ∞ ℂ L 𝓘(ℝ, E)] in
/-- The padded homogeneous coordinates of a real-spanning family are nonzero at every point of
the base set of a complex-linear trivialization. -/
@[blueprint "spanning_padded_coords_ne_zero"]
theorem spanningPaddedCoords_ne_zero {m : ℕ}
    {s : Fin m → ContMDiffSection (𝓘(ℝ, E)) ℂ ∞ L}
    (hs : ∀ x, Submodule.span ℝ (Set.range fun i ↦ s i x) = ⊤)
    (e : Bundle.Trivialization ℂ (Bundle.TotalSpace.proj (F := ℂ) (E := L))) [e.IsLinear ℂ]
    {x : M} (hx : x ∈ e.baseSet) :
    spanningPaddedCoords L s e x ≠ 0 ∧
    ∀ j : Fin (m + 2), spanningPaddedCoords L s e x j =
      if h : j.val < m then (e ⟨x, s ⟨j.val, h⟩ x⟩).2 else 0 := by
  refine ⟨?_, fun j ↦ rfl⟩
  intro hzero
  have hcoord : ∀ i : Fin m, (e ⟨x, s i x⟩).2 = 0 := by
    intro i
    have h := congrFun hzero (Fin.castAdd 2 i)
    simpa [spanningPaddedCoords] using h
  have hsi : ∀ i, s i x = 0 := by
    intro i
    have h1 : e.linearEquivAt ℂ x hx (s i x) = e.linearEquivAt ℂ x hx 0 := by
      rw [map_zero, Bundle.Trivialization.linearEquivAt_apply]
      exact hcoord i
    exact (e.linearEquivAt ℂ x hx).injective h1
  set w := (e.linearEquivAt ℂ x hx).symm 1 with hw_def
  have hw : w ≠ 0 := by
    intro hw0
    have h4 : e.linearEquivAt ℂ x hx w = 1 := by
      rw [hw_def]
      exact LinearEquiv.apply_symm_apply _ _
    rw [hw0, map_zero] at h4
    exact zero_ne_one h4
  have hmem : w ∈ Submodule.span ℝ (Set.range fun i ↦ s i x) := by
    rw [hs x]
    exact Submodule.mem_top
  have hle : Submodule.span ℝ (Set.range fun i ↦ s i x) ≤ ⊥ := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    dsimp only
    rw [hsi i]
    exact Submodule.zero_mem _
  exact hw (by simpa using hle hmem)

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- The projective classifying map of a finite real-spanning family of smooth sections of a
smooth complex line bundle: intrinsically given in every trivialization by the padded
homogeneous coordinates, and smooth. -/
@[blueprint "spanning_sections_classifying_map"]
theorem spanningSectionsClassifyingMap {m : ℕ}
    {s : Fin m → ContMDiffSection (𝓘(ℝ, E)) ℂ ∞ L}
    (hs : ∀ x, Submodule.span ℝ (Set.range fun i ↦ s i x) = ⊤) :
    ∃ f : M → Projectivization ℂ (Fin (m + 2) → ℂ),
      (∀ (x : M) (e : Bundle.Trivialization ℂ (Bundle.TotalSpace.proj (F := ℂ) (E := L)))
        [e.IsLinear ℂ]
        (hx : x ∈ e.baseSet),
        f x = Projectivization.mk ℂ _ ((spanningPaddedCoords_ne_zero L hs e hx).1)) ∧
      ContMDiff (𝓘(ℝ, E)) (𝓘(ℝ, Fin (m + 1) → ℂ)) ∞ f := by
  classical
  set f : M → Projectivization ℂ (Fin (m + 2) → ℂ) := fun x ↦
    Projectivization.mk ℂ _
      ((spanningPaddedCoords_ne_zero L hs (FiberBundle.trivializationAt ℂ L x)
        (FiberBundle.mem_baseSet_trivializationAt ℂ L x)).1) with hf_def
  have hchar : ∀ (x : M)
      (e : Bundle.Trivialization ℂ (Bundle.TotalSpace.proj (F := ℂ) (E := L))) [e.IsLinear ℂ]
      (hx : x ∈ e.baseSet),
      f x = Projectivization.mk ℂ _ ((spanningPaddedCoords_ne_zero L hs e hx).1) := by
    intro x e _ hx
    set e₀ := FiberBundle.trivializationAt ℂ L x with he₀_def
    have hx₀ : x ∈ e₀.baseSet := FiberBundle.mem_baseSet_trivializationAt ℂ L x
    let φ := Bundle.Trivialization.coordChangeL ℂ e₀ e x
    have hcoord : ∀ i : Fin m, (e ⟨x, s i x⟩).2 = φ ((e₀ ⟨x, s i x⟩).2) := by
      intro i
      exact (Bundle.Trivialization.coordChangeL_apply_snd ℂ e₀ e
        (p := ⟨x, s i x⟩) hx₀ hx).symm
    have hφ : ∀ z : ℂ, φ z = φ 1 * z := by
      intro z
      calc φ z = φ (z • 1) := by simp
        _ = z • φ 1 := by rw [map_smul]
        _ = φ 1 * z := by rw [smul_eq_mul, mul_comm]
    have hpad : spanningPaddedCoords L s e x
        = (φ 1) • spanningPaddedCoords L s e₀ x := by
      funext j
      by_cases hj : j.val < m
      · simp only [spanningPaddedCoords, dite_eq_left hj, Pi.smul_apply, smul_eq_mul]
        rw [hcoord ⟨j.val, hj⟩, hφ]
      · simp [spanningPaddedCoords, dite_eq_right hj]
    rw [hf_def]
    show Projectivization.mk ℂ _ _ = Projectivization.mk ℂ _ _
    rw [Projectivization.mk_eq_mk_iff']
    refine ⟨(φ 1)⁻¹, ?_⟩
    rw [hpad]
    exact inv_smul_smul₀ (by
      intro h0
      have h10 : (1 : ℂ) = 0 := by
        apply EquivLike.injective φ
        rw [h0, map_zero]
      exact one_ne_zero h10) _
  refine ⟨f, hchar, ?_⟩
  intro x₀
  set e₀ := FiberBundle.trivializationAt ℂ L x₀ with he₀_def
  have hx₀ : x₀ ∈ e₀.baseSet := FiberBundle.mem_baseSet_trivializationAt ℂ L x₀
  have hF : ContMDiffAt (𝓘(ℝ, E)) (𝓘(ℝ, Fin (m + 2) → ℂ)) ∞
      (fun y ↦ spanningPaddedCoords L s e₀ y) x₀ := by
    rw [contMDiffAt_pi_module_iff]
    intro j
    by_cases hj : j.val < m
    · have heq : (fun y ↦ spanningPaddedCoords L s e₀ y j)
          = fun y ↦ (e₀ ⟨y, s ⟨j.val, hj⟩ y⟩).2 := by
        funext y
        simp [spanningPaddedCoords, dite_eq_left hj]
      rw [heq]
      exact (Bundle.Trivialization.contMDiffAt_section_iff e₀ hx₀).mp
        ((s ⟨j.val, hj⟩).contMDiff x₀)
    · have heq : (fun y ↦ spanningPaddedCoords L s e₀ y j) = fun _ ↦ 0 := by
        funext y
        simp [spanningPaddedCoords, dite_eq_right hj]
      rw [heq]
      exact contMDiffAt_const
  have hev : ∀ᶠ y in 𝓝 x₀, ∃ hy : spanningPaddedCoords L s e₀ y ≠ 0,
      f y = Projectivization.mk ℂ _ hy := by
    filter_upwards [e₀.open_baseSet.mem_nhds hx₀] with y hy
    exact ⟨(spanningPaddedCoords_ne_zero L hs e₀ hy).1, hchar y e₀ hy⟩
  exact Projectivization.contMDiffAt_of_eventually_eq_mk_restrictScalars hF hev

end HodgeAtoms
