module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.RingTheory.Grassmannian.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.RingTheory.FittingIdeal.Matrix
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.incidence_identification_joining_map.span_of_unit_minor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.incidence_identification_joining_map.coordinate_minors_ideal_eq
import TauCeti.RingTheory.Grassmannian.Localization
import Mathlib.LinearAlgebra.TensorProduct.Basis

public section

open TensorProduct

namespace HodgeAtoms

/-- If the `2×2` minors of two coordinate families generate the unit ideal, the two vectors they
determine span the submodule of a Grassmannian point of rank `finrank V - 2`. -/
@[blueprint "joining_span_of_spanning_minors"]
theorem joining_span_of_spanning_minors
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (hV : Module.finrank ℂ V = 6)
    (b : Module.Basis (Fin 6) ℂ V)
    {A : Type} [CommRing A] [Algebra ℂ A]
    (x y : Fin 6 → A)
    (hmin : (LinearMap.range (Matrix.of fun (i : Fin 6) (j : Fin 2) =>
        if j = 0 then x i else y i).mulVecLin).minorsIdeal 2 = ⊤) :
    ∃ N : Module.Grassmannian A (A ⊗[ℂ] V) (Module.finrank ℂ V - 2),
      N.toSubmodule =
        Submodule.span A
          ({∑ k, x k ⊗ₜ[ℂ] b k, ∑ k, y k ⊗ₜ[ℂ] b k} : Set (A ⊗[ℂ] V)) := by
  classical
  let s : Set A := Set.range fun p : {p : Fin 6 × Fin 6 // p.1 ≠ p.2} =>
    x p.val.1 * y p.val.2 - x p.val.2 * y p.val.1
  have hminSpan : Ideal.span s = ⊤ := by
    show Ideal.span (Set.range fun p : {p : Fin 6 × Fin 6 // p.1 ≠ p.2} =>
      x p.val.1 * y p.val.2 - x p.val.2 * y p.val.1) = ⊤
    rw [← coordinate_minors_ideal_eq x y]
    exact hmin
  let B : s → Type := fun r => Localization.Away r.val
  let v : A ⊗[ℂ] V := ∑ k, x k ⊗ₜ[ℂ] b k
  let w : A ⊗[ℂ] V := ∑ k, y k ⊗ₜ[ℂ] b k
  let fR : ∀ r : s, A →ₐ[ℂ] B r := fun r => IsScalarTower.toAlgHom ℂ A (B r)
  have hloc (r : s) : ∃ N : Module.Grassmannian (B r) (B r ⊗[ℂ] V) (Module.finrank ℂ V - 2),
      N.toSubmodule = Submodule.span (B r)
        ({∑ k, (algebraMap A (B r) (x k)) ⊗ₜ[ℂ] b k,
          ∑ k, (algebraMap A (B r) (y k)) ⊗ₜ[ℂ] b k} : Set (B r ⊗[ℂ] V)) := by
    obtain ⟨⟨⟨i, j⟩, hij⟩, hr⟩ := r.property
    dsimp only at hr
    have hunit : IsUnit (algebraMap A (B r) (x i) * algebraMap A (B r) (y j) -
        algebraMap A (B r) (x j) * algebraMap A (B r) (y i)) := by
      rw [← map_mul, ← map_mul, ← map_sub, hr]
      exact IsLocalization.Away.algebraMap_isUnit r.val
    exact joining_span_of_unit_minor hV b (fun k => algebraMap A (B r) (x k))
      (fun k => algebraMap A (B r) (y k)) i j hij hunit
  choose N hN using hloc
  have hcompat : ∀ r r' : s,
      Module.Grassmannian.map (Algebra.TensorProduct.includeLeft : B r →ₐ[ℂ] B r ⊗[A] B r') (N r) =
      Module.Grassmannian.map
        ((Algebra.TensorProduct.includeRight : B r' →ₐ[A] B r ⊗[A] B r').restrictScalars ℂ)
        (N r') := by
    intro r r'
    apply Module.Grassmannian.ext
    rw [Module.Grassmannian.map_toSubmodule_eq_span, Module.Grassmannian.map_toSubmodule_eq_span,
      hN r, hN r']
    have hspan_map : ∀ {C D : Type} [CommRing C] [Algebra ℂ C] [CommRing D] [Algebra ℂ D]
        (φ : C →ₐ[ℂ] D) (u₁ u₂ : C ⊗[ℂ] V),
        Submodule.span D (φ.toLinearMap.rTensor V '' (Submodule.span C {u₁, u₂} : Set (C ⊗[ℂ] V))) =
          Submodule.span D {φ.toLinearMap.rTensor V u₁, φ.toLinearMap.rTensor V u₂} := by
      intro C D _ _ _ _ φ u₁ u₂
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro _ ⟨z, hz, rfl⟩
        induction hz using Submodule.span_induction with
        | mem u hu =>
          rcases hu with rfl | rfl <;> exact Submodule.subset_span (by simp)
        | zero => simp
        | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
        | smul c a _ ha =>
          rw [AlgHom.rTensor_toLinearMap_apply_smul]
          exact Submodule.smul_mem _ _ ha
      · refine Submodule.span_mono ?_
        rintro _ (rfl | rfl) <;> exact ⟨_, Submodule.subset_span (by simp), rfl⟩
    rw [hspan_map, hspan_map]
    have hsum : ∀ (u : Fin 6 → A),
        (Algebra.TensorProduct.includeLeft : B r →ₐ[ℂ] B r ⊗[A] B r').toLinearMap.rTensor V
          (∑ k, algebraMap A (B r) (u k) ⊗ₜ[ℂ] b k) =
        ((Algebra.TensorProduct.includeRight : B r' →ₐ[A] B r ⊗[A] B r').restrictScalars
            ℂ).toLinearMap.rTensor V
          (∑ k, algebraMap A (B r') (u k) ⊗ₜ[ℂ] b k) := by
      intro u
      simp only [map_sum, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      congr 1
      change Algebra.TensorProduct.includeLeft (algebraMap A (B r) (u k)) =
        Algebra.TensorProduct.includeRight (algebraMap A (B r') (u k))
      simp [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
    rw [hsum x, hsum y]
  obtain ⟨N₀, hN₀⟩ := Module.Grassmannian.exists_map_eq_of_isLocalized_span s N hminSpan hcompat
  refine ⟨N₀, le_antisymm ?_ ?_⟩
  · intro z hz
    refine Submodule.mem_of_span_eq_top_of_smul_pow_mem (Submodule.span A {v, w}) s hminSpan z fun r => ?_
    have hzr : (fR r).toLinearMap.rTensor V z ∈ (N r).toSubmodule := by
      rw [← hN₀ r]
      exact Module.Grassmannian.rTensor_mem_map (fR r) hz
    rw [hN r, Submodule.mem_span_pair] at hzr
    obtain ⟨a, c, hac⟩ := hzr
    obtain ⟨⟨a_num, ⟨_, ⟨na, rfl⟩⟩⟩, ha⟩ := IsLocalization.surj (.powers r.val) a
    obtain ⟨⟨c_num, ⟨_, ⟨nc, rfl⟩⟩⟩, hc⟩ := IsLocalization.surj (.powers r.val) c
    let m := na + nc
    let a' : A := r.val ^ nc * a_num
    let c' : A := r.val ^ na * c_num
    have ha' : algebraMap A (B r) (r.val ^ m) * a = algebraMap A (B r) a' := by
      simp only [m, a', pow_add, map_mul]
      calc
        algebraMap A (B r) (r.val ^ na) * algebraMap A (B r) (r.val ^ nc) * a
          = algebraMap A (B r) (r.val ^ nc) * (a * algebraMap A (B r) (r.val ^ na)) := by ring
        _ = algebraMap A (B r) (r.val ^ nc) * algebraMap A (B r) a_num := by rw [ha]
    have hc' : algebraMap A (B r) (r.val ^ m) * c = algebraMap A (B r) c' := by
      simp only [m, c', pow_add, map_mul]
      calc
        algebraMap A (B r) (r.val ^ na) * algebraMap A (B r) (r.val ^ nc) * c
          = algebraMap A (B r) (r.val ^ na) * (c * algebraMap A (B r) (r.val ^ nc)) := by ring
        _ = algebraMap A (B r) (r.val ^ na) * algebraMap A (B r) c_num := by rw [hc]
    let d : A ⊗[ℂ] V := r.val ^ m • z - a' • v - c' • w
    have hd : (fR r).toLinearMap.rTensor V d = 0 := by
      have hv_map : (fR r).toLinearMap.rTensor V v = ∑ k, algebraMap A (B r) (x k) ⊗ₜ[ℂ] b k := by
        simp [v, fR, map_sum]
      have hw_map : (fR r).toLinearMap.rTensor V w = ∑ k, algebraMap A (B r) (y k) ⊗ₜ[ℂ] b k := by
        simp [w, fR, map_sum]
      simp only [d, map_sub, AlgHom.rTensor_toLinearMap_apply_smul, IsScalarTower.toAlgHom_apply,
        fR]
      rw [← hac, hv_map, hw_map, smul_add, smul_smul, smul_smul, ha', hc']
      abel
    let bA : Module.Basis (Fin 6) A (A ⊗[ℂ] V) := b.baseChange A
    let bB : Module.Basis (Fin 6) (B r) (B r ⊗[ℂ] V) := b.baseChange (B r)
    have hcoord0 (k : Fin 6) : algebraMap A (B r) (bA.coord k d) = 0 := by
      have hcomm : bB.coord k ((fR r).toLinearMap.rTensor V d) =
          algebraMap A (B r) (bA.coord k d) := by
        induction d using TensorProduct.inductionOn with
        | tmul s' u =>
          simp only [bA, bB, fR, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply,
            IsScalarTower.toAlgHom_apply, Module.Basis.coord_apply, Module.Basis.baseChange_repr_tmul,
            Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply ℂ A (B r)]
        | add u₁ u₂ h₁ h₂ => simp [map_add, h₁, h₂]
      rw [← hcomm, hd, map_zero]
    have hkill (k : Fin 6) : ∃ t : ℕ, r.val ^ t * bA.coord k d = 0 := by
      obtain ⟨⟨_, ⟨t, rfl⟩⟩, ht⟩ :=
        (IsLocalization.map_eq_zero_iff (.powers r.val) (B r) _).mp (hcoord0 k)
      exact ⟨t, ht⟩
    choose t ht using hkill
    let t₀ : ℕ := Finset.univ.sup t
    have hd0 : r.val ^ t₀ • d = 0 := by
      refine (bA.forall_coord_eq_zero_iff).1 fun k => ?_
      rw [map_smul, smul_eq_mul]
      have hle : t k ≤ t₀ := Finset.le_sup (Finset.mem_univ k)
      rw [← Nat.sub_add_cancel hle, pow_add, mul_assoc, ht k, mul_zero]
    refine ⟨t₀ + m, ?_⟩
    have hEq : r.val ^ (t₀ + m) • z = (r.val ^ t₀ * a') • v + (r.val ^ t₀ * c') • w := by
      have : r.val ^ t₀ • (r.val ^ m • z - a' • v - c' • w) = 0 := hd0
      rw [smul_sub, smul_sub, smul_smul, smul_smul, smul_smul, ← pow_add, sub_sub,
        sub_eq_zero] at this
      exact this
    rw [hEq]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  · rw [Submodule.span_le]
    rintro u (rfl | rfl)
    · refine Submodule.mem_of_span_eq_top_of_smul_pow_mem N₀.toSubmodule s hminSpan v fun r => ?_
      have hv_mem : (fR r).toLinearMap.rTensor V v ∈ (Module.Grassmannian.map (fR r) N₀).toSubmodule := by
        rw [hN₀ r, hN r]
        have hv_map : (fR r).toLinearMap.rTensor V v = ∑ k, algebraMap A (B r) (x k) ⊗ₜ[ℂ] b k := by
          simp [v, fR, map_sum]
        rw [hv_map]
        exact Submodule.subset_span (by simp)
      obtain ⟨_, ⟨n, rfl⟩, hn⟩ :=
        (Module.Grassmannian.rTensor_mem_map_iff (.powers r.val) N₀ v).mp hv_mem
      exact ⟨n, hn⟩
    · refine Submodule.mem_of_span_eq_top_of_smul_pow_mem N₀.toSubmodule s hminSpan w fun r => ?_
      have hw_mem : (fR r).toLinearMap.rTensor V w ∈ (Module.Grassmannian.map (fR r) N₀).toSubmodule := by
        rw [hN₀ r, hN r]
        have hw_map : (fR r).toLinearMap.rTensor V w = ∑ k, algebraMap A (B r) (y k) ⊗ₜ[ℂ] b k := by
          simp [w, fR, map_sum]
        rw [hw_map]
        exact Submodule.subset_span (by simp)
      obtain ⟨_, ⟨n, rfl⟩, hn⟩ :=
        (Module.Grassmannian.rTensor_mem_map_iff (.powers r.val) N₀ w).mp hw_mem
      exact ⟨n, hn⟩

end HodgeAtoms
