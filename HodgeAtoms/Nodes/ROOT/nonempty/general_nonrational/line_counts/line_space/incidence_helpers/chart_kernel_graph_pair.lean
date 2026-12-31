module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.RingTheory.Grassmannian.Chart.Basic
public import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Abel

public section

open scoped TensorProduct

namespace HodgeAtoms

/-- Step 1 of `line_space_joining_map_chartwise_standard_smooth`: for a chart point over a
complex algebra `A`, projection to the two ordered pivot coordinates identifies the chart
kernel with `A ^ 2`, with inverse given by the two graph vectors; normalized pairs in the
kernel span it exactly when the displayed determinant is a unit. -/
@[blueprint "chart_kernel_graph_pair"]
theorem chart_kernel_graph_pair
    {V : Type} [AddCommGroup V] [Module ℂ V] {k : ℕ}
    (b' : Module.Basis (Fin 2 ⊕ Fin k) ℂ V)
    {A : Type} [CommRing A] [Algebra ℂ A]
    (α : Module.Grassmannian.ChartAlgebra ℂ (fun j => b' (Sum.inr j)) →ₐ[ℂ] A) :
    let Φ := Module.Grassmannian.chartBasisEquiv b' A
      (Module.Grassmannian.chartHomEquiv ℂ (fun j => b' (Sum.inr j)) A α)
    let g := Module.Grassmannian.chartGraphVector b' Φ
    let K := ((Module.Grassmannian.chartHomEquiv ℂ (fun j => b' (Sum.inr j)) A α).val.toSubmodule)
    (∀ l j, Φ l j =
      α (Module.Grassmannian.ChartAlgebra.universalLinearMap ℂ
        (fun j => b' (Sum.inr j)) (b' (Sum.inl l)) j)) ∧
    (∀ w : A ⊗[ℂ] V, w ∈ K ↔ ∃ a b : A, a • g 0 + b • g 1 = w) ∧
    (∀ w : A ⊗[ℂ] V, w ∈ K →
      w = ((b'.baseChange A).repr w (Sum.inl 0)) • g 0 +
        ((b'.baseChange A).repr w (Sum.inl 1)) • g 1) ∧
    (∀ l l', (b'.baseChange A).repr (g l) (Sum.inl l') = if l' = l then 1 else 0) ∧
    (∀ l j, (b'.baseChange A).repr (g l) (Sum.inr j) = -Φ l j) ∧
    (∀ X Y : A ⊗[ℂ] V, ∀ u v : A, X ∈ K → Y ∈ K →
      (b'.baseChange A).repr X (Sum.inl 0) = 1 →
      (b'.baseChange A).repr X (Sum.inl 1) = u →
      (b'.baseChange A).repr Y (Sum.inl 0) = 1 →
      (b'.baseChange A).repr Y (Sum.inl 1) = v →
      (Submodule.span A {X, Y} = K ↔ IsUnit (v - u))) ∧
    (∀ X Y : A ⊗[ℂ] V, ∀ u v : A, X ∈ K → Y ∈ K →
      (b'.baseChange A).repr X (Sum.inl 0) = 1 →
      (b'.baseChange A).repr X (Sum.inl 1) = u →
      (b'.baseChange A).repr Y (Sum.inl 0) = v →
      (b'.baseChange A).repr Y (Sum.inl 1) = 1 →
      (Submodule.span A {X, Y} = K ↔ IsUnit (1 - u * v))) := by
  intro Φ g K
  have hΦdef : Φ = Module.Grassmannian.chartBasisEquiv b' A
      (Module.Grassmannian.chartHomEquiv ℂ (fun j => b' (Sum.inr j)) A α) := rfl
  have hgdef : g = Module.Grassmannian.chartGraphVector b' Φ := rfl
  have hKdef : K = ((Module.Grassmannian.chartHomEquiv ℂ
      (fun j => b' (Sum.inr j)) A α).val.toSubmodule) := rfl
  have hentry : ∀ l j, Φ l j =
      α (Module.Grassmannian.ChartAlgebra.universalLinearMap ℂ
        (fun j => b' (Sum.inr j)) (b' (Sum.inl l)) j) := by
    intro l j
    rw [hΦdef]
    have h1 := congrFun (Module.Grassmannian.chartBasisEquiv_apply b'
      (Module.Grassmannian.chartHomEquiv ℂ (fun j => b' (Sum.inr j)) A α) l) j
    have h2 := Module.Grassmannian.chartHomEquiv_symm_apply_universalLinearMap
      (fun j => b' (Sum.inr j))
      (Module.Grassmannian.chartHomEquiv ℂ (fun j => b' (Sum.inr j)) A α) (b' (Sum.inl l)) j
    rw [Equiv.symm_apply_apply] at h2
    rw [h1, ← h2]
  have hsymm : (Module.Grassmannian.chartBasisEquiv b' A).symm Φ =
      Module.Grassmannian.chartHomEquiv ℂ (fun j => b' (Sum.inr j)) A α := by
    rw [hΦdef]
    exact Equiv.symm_apply_apply _ _
  have hKspan : K = Submodule.span A (Set.range g) := by
    rw [hKdef, ← hsymm, hgdef]
    exact Module.Grassmannian.toSubmodule_chartBasisEquiv_symm b' Φ
  have hrange : Set.range g = {g 0, g 1} := by
    ext w
    constructor
    · rintro ⟨l, rfl⟩
      fin_cases l
      · simp
      · simp
    · intro hw
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      rcases hw with rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  have hgK : ∀ l, g l ∈ K := by
    intro l
    rw [hKspan]
    exact Submodule.subset_span ⟨l, rfl⟩
  have hmem : ∀ w : A ⊗[ℂ] V, w ∈ K ↔ ∃ a b : A, a • g 0 + b • g 1 = w := by
    intro w
    rw [hKspan, hrange]
    exact Submodule.mem_span_pair
  have hginl : ∀ l l', (b'.baseChange A).repr (g l) (Sum.inl l') =
      if l' = l then 1 else 0 := by
    intro l l'
    rw [hgdef, Module.Grassmannian.chartGraphVector_def]
    simp [Module.Basis.baseChange_repr_tmul, Finsupp.single_apply, TensorProduct.smul_tmul']
    split_ifs with h h' <;> simp_all
  have hginr : ∀ l j, (b'.baseChange A).repr (g l) (Sum.inr j) = -Φ l j := by
    intro l j
    rw [hgdef, Module.Grassmannian.chartGraphVector_def]
    simp [Module.Basis.baseChange_repr_tmul, Finsupp.single_apply, TensorProduct.smul_tmul']
  have hinv : ∀ w : A ⊗[ℂ] V, w ∈ K →
      w = ((b'.baseChange A).repr w (Sum.inl 0)) • g 0 +
        ((b'.baseChange A).repr w (Sum.inl 1)) • g 1 := by
    intro w hw
    obtain ⟨a, b, hab⟩ := (hmem w).mp hw
    have ha : (b'.baseChange A).repr w (Sum.inl 0) = a := by
      rw [← hab]
      simp [hginl]
    have hb : (b'.baseChange A).repr w (Sum.inl 1) = b := by
      rw [← hab]
      simp [hginl]
    rw [ha, hb]
    exact hab.symm
  have expand1 : ∀ (a b u v : A),
      a • (g 0 + u • g 1) + b • (g 0 + v • g 1) =
        (a + b) • g 0 + (a * u + b * v) • g 1 := by
    intro a b u v
    simp only [smul_add, smul_smul, add_smul]
    abel
  have expand2 : ∀ (a b u v : A),
      a • (g 0 + u • g 1) + b • (v • g 0 + g 1) =
        (a + b * v) • g 0 + (a * u + b) • g 1 := by
    intro a b u v
    simp only [smul_add, smul_smul, add_smul]
    abel
  have hpair1 : ∀ u v : A,
      (Submodule.span A {g 0 + u • g 1, g 0 + v • g 1} = K ↔ IsUnit (v - u)) := by
    intro u v
    rw [hKspan, hrange]
    constructor
    · intro h
      have hmem1 : g 1 ∈ Submodule.span A {g 0 + u • g 1, g 0 + v • g 1} := by
        have hg1 : g 1 ∈ Submodule.span A {g 0, g 1} := by
          refine Submodule.mem_span_pair.mpr ⟨0, 1, ?_⟩
          simp
        rwa [← h] at hg1
      obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hmem1
      rw [expand1 a b u v] at hab
      have h0 : a + b = 0 := by
        have hh := congrArg (fun w => (b'.baseChange A).repr w (Sum.inl 0)) hab
        simpa [hginl] using hh
      have h1 : a * u + b * v = 1 := by
        have hh := congrArg (fun w => (b'.baseChange A).repr w (Sum.inl 1)) hab
        simpa [hginl] using hh
      have key : b * (v - u) = 1 := by linear_combination h1 - u * h0
      exact IsUnit.of_mul_eq_one_right b key
    · intro hd
      obtain ⟨w, hw⟩ := hd
      set t : A := ↑(w⁻¹) with htdef
      have ht : t * (v - u) = 1 := by
        have hh : t * (v - u) = ↑(w⁻¹) * ↑w := by rw [hw]
        rw [hh]
        simp
      refine le_antisymm ?_ ?_
      · rw [Submodule.span_le]
        intro z hz
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with rfl | rfl
        · exact Submodule.mem_span_pair.mpr ⟨1, u, by simp⟩
        · exact Submodule.mem_span_pair.mpr ⟨1, v, by simp⟩
      · rw [Submodule.span_le]
        intro z hz
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with rfl | rfl
        · refine Submodule.mem_span_pair.mpr ⟨v * t, -(u * t), ?_⟩
          rw [expand1]
          have c0 : v * t + -(u * t) = 1 := by linear_combination ht
          have c1 : v * t * u + -(u * t) * v = 0 := by ring
          rw [c0, c1]
          simp
        · refine Submodule.mem_span_pair.mpr ⟨-t, t, ?_⟩
          rw [expand1]
          have c0 : -t + t = 0 := by ring
          have c1 : -t * u + t * v = 1 := by linear_combination ht
          rw [c0, c1]
          simp
  have hpair2 : ∀ u v : A,
      (Submodule.span A {g 0 + u • g 1, v • g 0 + g 1} = K ↔ IsUnit (1 - u * v)) := by
    intro u v
    rw [hKspan, hrange]
    constructor
    · intro h
      have hmem1 : g 1 ∈ Submodule.span A {g 0 + u • g 1, v • g 0 + g 1} := by
        have hg1 : g 1 ∈ Submodule.span A {g 0, g 1} := by
          refine Submodule.mem_span_pair.mpr ⟨0, 1, ?_⟩
          simp
        rwa [← h] at hg1
      obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp hmem1
      rw [expand2 a b u v] at hab
      have h0 : a + b * v = 0 := by
        have hh := congrArg (fun w => (b'.baseChange A).repr w (Sum.inl 0)) hab
        simpa [hginl] using hh
      have h1 : a * u + b = 1 := by
        have hh := congrArg (fun w => (b'.baseChange A).repr w (Sum.inl 1)) hab
        simpa [hginl] using hh
      have key : b * (1 - u * v) = 1 := by linear_combination h1 - u * h0
      exact IsUnit.of_mul_eq_one_right b key
    · intro hd
      obtain ⟨w, hw⟩ := hd
      set t : A := ↑(w⁻¹) with htdef
      have ht : t * (1 - u * v) = 1 := by
        have hh : t * (1 - u * v) = ↑(w⁻¹) * ↑w := by rw [hw]
        rw [hh]
        simp
      refine le_antisymm ?_ ?_
      · rw [Submodule.span_le]
        intro z hz
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with rfl | rfl
        · exact Submodule.mem_span_pair.mpr ⟨1, u, by simp⟩
        · exact Submodule.mem_span_pair.mpr ⟨v, 1, by simp⟩
      · rw [Submodule.span_le]
        intro z hz
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with rfl | rfl
        · refine Submodule.mem_span_pair.mpr ⟨t, -(u * t), ?_⟩
          rw [expand2]
          have c0 : t + -(u * t) * v = 1 := by linear_combination ht
          have c1 : t * u + -(u * t) = 0 := by ring
          rw [c0, c1]
          simp
        · refine Submodule.mem_span_pair.mpr ⟨-(v * t), t, ?_⟩
          rw [expand2]
          have c0 : -(v * t) + t * v = 0 := by ring
          have c1 : -(v * t) * u + t = 1 := by linear_combination ht
          rw [c0, c1]
          simp
  have hcrit1 : ∀ X Y : A ⊗[ℂ] V, ∀ u v : A, X ∈ K → Y ∈ K →
      (b'.baseChange A).repr X (Sum.inl 0) = 1 →
      (b'.baseChange A).repr X (Sum.inl 1) = u →
      (b'.baseChange A).repr Y (Sum.inl 0) = 1 →
      (b'.baseChange A).repr Y (Sum.inl 1) = v →
      (Submodule.span A {X, Y} = K ↔ IsUnit (v - u)) := by
    intro X Y u v hX hY hX0 hX1 hY0 hY1
    have hXeq : X = g 0 + u • g 1 := by
      have h := hinv X hX
      rw [hX0, hX1] at h
      simpa using h
    have hYeq : Y = g 0 + v • g 1 := by
      have h := hinv Y hY
      rw [hY0, hY1] at h
      simpa using h
    rw [hXeq, hYeq]
    exact hpair1 u v
  have hcrit2 : ∀ X Y : A ⊗[ℂ] V, ∀ u v : A, X ∈ K → Y ∈ K →
      (b'.baseChange A).repr X (Sum.inl 0) = 1 →
      (b'.baseChange A).repr X (Sum.inl 1) = u →
      (b'.baseChange A).repr Y (Sum.inl 0) = v →
      (b'.baseChange A).repr Y (Sum.inl 1) = 1 →
      (Submodule.span A {X, Y} = K ↔ IsUnit (1 - u * v)) := by
    intro X Y u v hX hY hX0 hX1 hY0 hY1
    have hXeq : X = g 0 + u • g 1 := by
      have h := hinv X hX
      rw [hX0, hX1] at h
      simpa using h
    have hYeq : Y = v • g 0 + g 1 := by
      have h := hinv Y hY
      rw [hY0, hY1] at h
      simpa using h
    rw [hXeq, hYeq]
    exact hpair2 u v
  exact ⟨hentry, hmem, hinv, hginl, hginr, hcrit1, hcrit2⟩

end HodgeAtoms
