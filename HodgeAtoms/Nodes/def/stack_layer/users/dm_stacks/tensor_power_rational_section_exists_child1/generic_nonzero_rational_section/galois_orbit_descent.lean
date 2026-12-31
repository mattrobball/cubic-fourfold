module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Basic

public section

namespace HodgeAtoms

/-- Finite Galois orbit descent calculation: the orbit sum `b i a = ∑ j, c j i * e j a`
is carried by the assumed permutations, descends to a nonzero element of `F`, and gives
the required compatibility. Ω is kept distinct from K. -/
@[blueprint "def.stack_layer.users.dm_stacks.tensor_power_rational_section_exists_child1.generic_nonzero_rational_section.galois_orbit_descent"]
theorem exists_nonzero_of_galois_orbit_descent
    {F K Ω : Type*} [Field F] [Field K] [Field Ω]
    [Algebra F K] [FiniteDimensional F K] [IsGalois F K]
    (τ : K →+* Ω)
    {I : Type*} [Finite I] (i0 : I)
    (e : I → (F →+* K)) (heinj : Function.Injective e)
    (he0 : e i0 = algebraMap F K)
    (c : I → I → Kˣ) (hc : ∀ i j k : I, c i j * c j k = c i k)
    (hexists : ∀ i : I, ∃ σ : K →+* Ω, ∀ a : F, σ (e i0 a) = τ (e i a))
    (hperm : ∀ (i : I) (σ : K →+* Ω), (∀ a : F, σ (e i0 a) = τ (e i a)) →
      ∃ p : Equiv.Perm I, p i0 = i ∧
        (∀ j a, σ (e j a) = τ (e (p j) a)) ∧
        (∀ j, σ ((c j i0 : Kˣ) : K) = τ ((c (p j) i : Kˣ) : K))) :
    ∃ h : F, h ≠ 0 ∧ ∀ i : I, e i h = ((c i0 i : Kˣ) : K) * (e i0 h) := by
  classical
  letI : Fintype I := Fintype.ofFinite I
  set b : I → F → K := fun i a => ∑ j, ((c j i : Kˣ) : K) * e j a with hb_def
  have hb_apply : ∀ i a, b i a = ∑ j, ((c j i : Kˣ) : K) * e j a := fun _ _ => rfl
  -- Nonvanishing: the orbit sum at i0 is not identically zero.
  have hφinj : Function.Injective (fun j : I => (e j).toMonoidHom) := by
    intro i j hij
    apply heinj
    ext a
    have h := congrArg (fun f : F →* K => f a) hij
    simpa using h
  have hLI : LinearIndependent K (fun j : I => ((e j).toMonoidHom : F → K)) :=
    (linearIndependent_monoidHom F K).comp (fun j : I => (e j).toMonoidHom) hφinj
  obtain ⟨a0, ha0⟩ : ∃ a : F, b i0 a ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have hsum : (∑ j, ((c j i0 : Kˣ) : K) • ((e j).toMonoidHom : F → K)) = 0 := by
      funext a
      simpa [hb_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hcon a
    have hcoeff := (Fintype.linearIndependent_iff.mp hLI)
      (fun j => ((c j i0 : Kˣ) : K)) hsum i0
    exact (Units.ne_zero (c i0 i0)) hcoeff
  -- Transport of the orbit sums along an assumed σ and its permutation.
  have htransport : ∀ (i : I) (σ : K →+* Ω), (∀ a : F, σ (e i0 a) = τ (e i a)) →
      ∀ a : F, σ (b i0 a) = τ (b i a) := by
    intro i σ hσ a
    obtain ⟨p, _hp0, hpe, hpc⟩ := hperm i σ hσ
    calc σ (b i0 a)
        = ∑ j, σ (((c j i0 : Kˣ) : K) * e j a) := by rw [hb_apply, map_sum]
      _ = ∑ j, τ (((c (p j) i : Kˣ) : K) * e (p j) a) := by
          apply Finset.sum_congr rfl
          intro j _
          rw [map_mul, map_mul, hpc j, hpe j a]
      _ = τ (∑ j, ((c (p j) i : Kˣ) : K) * e (p j) a) := by rw [map_sum]
      _ = τ (∑ j, ((c j i : Kˣ) : K) * e j a) := by
          congr 1
          exact Equiv.sum_comp p (fun j => ((c j i : Kˣ) : K) * e j a)
      _ = τ (b i a) := by rw [hb_apply]
  -- The orbit sum at i0 is fixed by Gal(K/F).
  have hfixed : ∀ g : K ≃ₐ[F] K, g (b i0 a0) = b i0 a0 := by
    intro g
    have hg : ∀ a : F, g (e i0 a) = e i0 a := by
      intro a
      rw [he0]
      exact AlgEquiv.commutes g a
    have hσ : ∀ a : F, (τ.comp g.toRingHom) (e i0 a) = τ (e i0 a) := by
      intro a
      simp [RingHom.comp_apply, hg a]
    have h := htransport i0 (τ.comp g.toRingHom) hσ a0
    apply RingHom.injective τ
    simpa using h
  obtain ⟨h, hh⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (b i0 a0)).2 hfixed
  have hh' : e i0 h = b i0 a0 := by rw [he0]; exact hh
  have hhne : h ≠ 0 := by
    intro hh0
    apply ha0
    rw [← hh, hh0]
    simp
  -- The orbit sums differ by the transition unit at i0.
  have hratio : ∀ i : I, b i a0 = ((c i0 i : Kˣ) : K) * b i0 a0 := by
    intro i
    rw [hb_apply i a0, hb_apply i0 a0, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    have hunit : ((c i0 i : Kˣ) : K) * ((c j i0 : Kˣ) : K) = ((c j i : Kˣ) : K) := by
      have hcc := congrArg Units.val (hc j i0 i)
      simp only [Units.val_mul] at hcc
      rw [mul_comm]
      exact hcc
    calc ((c j i : Kˣ) : K) * e j a0
        = (((c i0 i : Kˣ) : K) * ((c j i0 : Kˣ) : K)) * e j a0 := by rw [hunit]
      _ = ((c i0 i : Kˣ) : K) * (((c j i0 : Kˣ) : K) * e j a0) := by ring
  -- Transport along σ_i identifies e i h with b i a0.
  refine ⟨h, hhne, fun i => ?_⟩
  obtain ⟨σ, hσ⟩ := hexists i
  have htr := htransport i σ hσ a0
  rw [← hh'] at htr
  rw [hσ h] at htr
  have hei : e i h = b i a0 := RingHom.injective τ htr
  rw [hei, hratio i, ← hh']

end HodgeAtoms
