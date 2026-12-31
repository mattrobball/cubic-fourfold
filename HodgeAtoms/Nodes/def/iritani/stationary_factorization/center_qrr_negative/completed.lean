module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_admissible_completion.coefficient_ring_public.poly_algebraMap_mem
import HodgeAtoms.Nodes.«def».qrr_admissible_completion.coefficient_ring_public.poly_algebraMap_mem.api
import HodgeAtoms.Nodes.«def».qrr_normalized_twist.j_function.transition.api
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.center_qrr_stage_coordinate
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic

public section
namespace HodgeAtoms.QRR

/-- A finite alphabet gives a unique linear coordinate on the completed
coefficient ring, computed by any sufficiently high polynomial representative.
The cutoff depends only on the coordinate. -/
theorem existsUnique_coefficientRing_coordinate {Γ J : Type} [AddCommMonoid Γ]
    [LinearOrder J] [Fintype J] (degΓ : Γ →+ ℤ) (ω : Γ → ℝ) (w : J → ℤ) (pos : J → ℕ)
    (hω : ∀ d e, ω (d + e) = ω d + ω e) (hω0 : ∀ d, 0 ≤ ω d)
    (i : PolyIndex Γ w) :
    ∃! A : coefficientRing degΓ ω w pos →ₗ[ℂ] ℂ,
      ∃ N : ℕ, ∀ n ≥ N, ∀ x f,
        Ideal.Quotient.mk (filtration ω w pos n) f = stageProjection degΓ ω w pos n x →
        A x = (polyBasis Γ w).repr f i := by
  classical
  obtain ⟨N,hN⟩ := polyBasis_repr_eq_of_eventually_mk_eq ω w pos hω hω0 i
  let π := stageProjection degΓ ω w pos
  let q := Ideal.Quotient.mkₐ ℂ (filtration ω w pos N)
  have surj (x : coefficientRing degΓ ω w pos) : ∃ f, q f = π N x :=
    Ideal.Quotient.mkₐ_surjective _ _ _
  choose rep hr using surj
  have hc (x : coefficientRing degΓ ω w pos) (f : Poly Γ w) (hf : q f = π N x) :
      (polyBasis Γ w).repr (rep x) i = (polyBasis Γ w).repr f i :=
    hN N le_rfl _ _ ((hr x).trans hf.symm)
  let A : coefficientRing degΓ ω w pos →ₗ[ℂ] ℂ :=
    { toFun := fun x => (polyBasis Γ w).repr (rep x) i
      map_add' := by
        intro x y
        rw [hc (x+y) (rep x + rep y) (by rw [map_add, hr, hr, map_add]), map_add,
          Finsupp.add_apply]
      map_smul' := by
        intro c x
        rw [hc (c • x) (c • rep x) (by rw [map_smul, hr, map_smul]), map_smul,
          Finsupp.smul_apply] <;> rfl }
  have down (n : ℕ) (hn : N ≤ n) (x : coefficientRing degΓ ω w pos) (f : Poly Γ w)
      (hf : Ideal.Quotient.mk (filtration ω w pos n) f = π n x) : q f = π N x := by
    induction n, hn using Nat.le_induction with
    | base => exact hf
    | succ n _ ih =>
      apply ih
      exact (stageTransition_mk ω w pos n f).symm.trans
        ((congrArg (stageTransition ω w pos n) hf).trans
          (stageTransition_projection degΓ ω w pos n x))
  refine ⟨A, ⟨N,fun n hn x f hf => hc x f (down n hn x f hf)⟩, ?_⟩
  rintro B ⟨M,hM⟩
  apply LinearMap.ext
  intro x
  obtain ⟨f,hf⟩ := Ideal.Quotient.mk_surjective (π (max N M) x)
  exact (hM _ (le_max_right N M) x f hf).trans
    (hc x f (down _ (le_max_left N M) x f hf)).symm

/-- The coordinates of the completion inherit every finite convolution
formula for the polynomial basis, including its signs. -/
theorem coefficientRing_coordinate_mul {Γ J : Type} [AddCommMonoid Γ]
    [LinearOrder J] [Fintype J] (degΓ : Γ →+ ℤ) (ω : Γ → ℝ) (w : J → ℤ) (pos : J → ℕ)
    (hω : ∀ d e, ω (d + e) = ω d + ω e) (hω0 : ∀ d, 0 ≤ ω d) :
    ∃ A : PolyIndex Γ w → coefficientRing degΓ ω w pos →ₗ[ℂ] ℂ,
      (∀ i, ∃ N : ℕ, ∀ n ≥ N, ∀ x f,
        Ideal.Quotient.mk (filtration ω w pos n) f = stageProjection degΓ ω w pos n x →
        A i x = (polyBasis Γ w).repr f i) ∧
      ∀ (i : PolyIndex Γ w) (s : Finset (PolyIndex Γ w × PolyIndex Γ w))
        (c : PolyIndex Γ w × PolyIndex Γ w → ℂ),
        (∀ f g, (polyBasis Γ w).repr (f * g) i = ∑ p ∈ s,
          c p * (polyBasis Γ w).repr f p.1 * (polyBasis Γ w).repr g p.2) →
        ∀ x y, A i (x * y) = ∑ p ∈ s, c p * A p.1 x * A p.2 y := by
  classical
  choose A hA using fun i => (existsUnique_coefficientRing_coordinate degΓ ω w pos hω hω0 i).exists
  refine ⟨A,hA,?_⟩
  choose N hN using hA
  intro i s c h x y
  let K (p : PolyIndex Γ w × PolyIndex Γ w) := max (N p.1) (N p.2)
  let n := max (N i) (s.sup K)
  let π := stageProjection degΓ ω w pos n
  obtain ⟨f,hf⟩ := Ideal.Quotient.mk_surjective (π x)
  obtain ⟨g,hg⟩ := Ideal.Quotient.mk_surjective (π y)
  have hfg : Ideal.Quotient.mk (filtration ω w pos n) (f * g) = π (x * y) := by
    rw [map_mul, hf, hg, map_mul]
  rw [hN i n (le_max_left ..) _ _ hfg, h]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hk : K p ≤ n := (Finset.le_sup (f := K) hp).trans (le_max_right ..)
  rw [hN p.1 n (max_le_iff.mp hk).1 x f hf, hN p.2 n (max_le_iff.mp hk).2 y g hg]

end HodgeAtoms.QRR
