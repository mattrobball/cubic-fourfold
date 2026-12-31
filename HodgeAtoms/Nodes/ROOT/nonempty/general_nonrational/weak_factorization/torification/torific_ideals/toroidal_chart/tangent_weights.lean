module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Ideal.Cotangent
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.torific_ideals.toroidal_chart.tangent_derivations

/-!
# Eigenvectors of the tangent space in weighted étale coordinates

Formally étale coordinates, shifted by constants, span the cotangent space at a point with residue
field the ground field. An eigenvalue on the tangent space of an automorphism that scales the
coordinates is therefore one of the scaling factors.
-/

public section

namespace HodgeAtoms

open IsLocalRing MvPolynomial

variable {K O : Type*} [Field K] [CommRing O] [IsLocalRing O] [Algebra K O]

/-- A functional on the cotangent space at a point with residue field the ground field is the
restriction of a derivation. -/
theorem exists_derivation_of_cotangent_functional
    (hres : ∀ x : O, ∃ c : K, x - algebraMap K O c ∈ maximalIdeal O)
    (v : Module.Dual (ResidueField O) (CotangentSpace O)) :
    ∃ D : Derivation K O (ResidueField O), ∀ (x : O) (c : K)
      (h : x - algebraMap K O c ∈ maximalIdeal O),
        D x = v ((maximalIdeal O).toCotangent ⟨_, h⟩) := by
  choose σ hσ using hres
  have hconst : ∀ c : K, algebraMap K O c ∈ maximalIdeal O → c = 0 := fun c hc => by
    by_contra h
    exact hc ((isUnit_iff_ne_zero.mpr h).map (algebraMap K O))
  have huniq : ∀ (x : O) (c : K), x - algebraMap K O c ∈ maximalIdeal O → σ x = c := fun x c h => by
    refine sub_eq_zero.mp (hconst _ ?_)
    have h1 := sub_mem h (hσ x)
    rwa [sub_sub_sub_cancel_left, ← map_sub] at h1
  let g : maximalIdeal O →ₗ[O] ResidueField O := v.restrictScalars O ∘ₗ (maximalIdeal O).toCotangent
  have hsmul : ∀ a ∈ maximalIdeal O, ∀ m : ResidueField O, a • m = 0 := fun a ha m => by
    rw [Algebra.smul_def, ResidueField.algebraMap_eq, (residue_eq_zero_iff _).mpr ha, zero_mul]
  have hval : ∀ (x : O) (c : K) (h : x - algebraMap K O c ∈ maximalIdeal O),
      g ⟨x - algebraMap K O (σ x), hσ x⟩ = g ⟨_, h⟩ := fun x c h =>
    congrArg g (Subtype.ext (congrArg (fun a => x - algebraMap K O a) (huniq x c h)))
  let f : O →ₗ[K] ResidueField O :=
    { toFun := fun x => g ⟨x - algebraMap K O (σ x), hσ x⟩
      map_add' := fun x y => by
        have h1 : x + y - algebraMap K O (σ x + σ y) =
            (x - algebraMap K O (σ x)) + (y - algebraMap K O (σ y)) := by
          rw [map_add]; ring
        rw [hval (x + y) (σ x + σ y) (h1 ▸ add_mem (hσ x) (hσ y)), ← map_add]
        exact congrArg g (Subtype.ext h1)
      map_smul' := fun c x => by
        have h1 : c • x - algebraMap K O (c * σ x) =
            algebraMap K O c * (x - algebraMap K O (σ x)) := by
          rw [Algebra.smul_def, map_mul]; ring
        rw [hval (c • x) (c * σ x) (h1 ▸ Ideal.mul_mem_left _ _ (hσ x)), RingHom.id_apply,
          ← algebraMap_smul O c (g _), ← map_smul]
        exact congrArg g (Subtype.ext h1) }
  refine ⟨Derivation.mk' f fun x y => ?_, fun x c h => hval x c h⟩
  have h1 : x * y - algebraMap K O (σ x * σ y) = x * (y - algebraMap K O (σ y)) +
      algebraMap K O (σ y) * (x - algebraMap K O (σ x)) := by
    rw [map_mul]; ring
  have h2 : f (x * y) = x • f y + algebraMap K O (σ y) • f x := by
    change g _ = x • g _ + algebraMap K O (σ y) • g _
    rw [hval (x * y) (σ x * σ y) (h1 ▸ add_mem (Ideal.mul_mem_left _ _ (hσ y))
      (Ideal.mul_mem_left _ _ (hσ x))), ← map_smul, ← map_smul, ← map_add]
    exact congrArg g (Subtype.ext h1)
  have h3 : y • f x = algebraMap K O (σ y) • f x := by
    rw [← sub_eq_zero, ← sub_smul]
    exact hsmul _ (hσ y) _
  rw [h2, h3]

/-- Let `O` be a local algebra over a field `K`, formally étale over a polynomial algebra, whose
residue field is `K`. A nonzero functional on the cotangent space does not vanish on some coordinate
shifted by a constant. -/
theorem exists_coordinate_ne_zero {n : ℕ}
    [Algebra (MvPolynomial (Fin n) K) O] [IsScalarTower K (MvPolynomial (Fin n) K) O]
    [Algebra.FormallyEtale (MvPolynomial (Fin n) K) O]
    (hres : ∀ x : O, ∃ c : K, x - algebraMap K O c ∈ maximalIdeal O)
    {v : Module.Dual (ResidueField O) (CotangentSpace O)} (hv : v ≠ 0) :
    ∃ (l : Fin n) (a : K) (h : algebraMap (MvPolynomial (Fin n) K) O (X l) - algebraMap K O a ∈
      maximalIdeal O), v ((maximalIdeal O).toCotangent ⟨_, h⟩) ≠ 0 := by
  by_contra! H
  obtain ⟨D, hD⟩ := exists_derivation_of_cotangent_functional hres v
  have h0 : D = 0 := by
    refine derivation_ext_of_coordinates (n := n) _ _ fun l => ?_
    obtain ⟨a, h⟩ := hres (algebraMap (MvPolynomial (Fin n) K) O (X l))
    rw [hD _ a h, H l a h, zero_apply]
  refine hv (LinearMap.ext fun ω => ?_)
  obtain ⟨y, rfl⟩ := Ideal.toCotangent_surjective _ ω
  have h1 : (y : O) - algebraMap K O 0 ∈ maximalIdeal O := by
    rw [map_zero, sub_zero]
    exact y.2
  have h2 := hD y 0 h1
  rw [h0, zero_apply] at h2
  have h3 : (y : O) = y - algebraMap K O 0 := by rw [map_zero, sub_zero]
  exact (congrArg (fun z => v ((maximalIdeal O).toCotangent z)) (Subtype.ext h3)).trans h2.symm

/-- Let an automorphism of a local algebra over `K` scale an element `x` by `s`. If a functional on
the cotangent space is an eigenvector for the eigenvalue `c`, and does not vanish on `x` shifted by
a constant, then `c = s`. -/
theorem eigenvalue_eq_of_scaled (φ : O →ₐ[K] O)
    (hφ : ∀ x ∈ maximalIdeal O, φ x ∈ maximalIdeal O) {x : O} {s c a : K}
    (hs : φ x = algebraMap K O s * x) (h : x - algebraMap K O a ∈ maximalIdeal O)
    (v : Module.Dual (ResidueField O) (CotangentSpace O))
    (hv : v ((maximalIdeal O).toCotangent ⟨_, h⟩) ≠ 0)
    (hc : v ((maximalIdeal O).toCotangent ⟨φ (x - algebraMap K O a), hφ _ h⟩) =
      residue O (algebraMap K O c) * v ((maximalIdeal O).toCotangent ⟨_, h⟩)) : c = s := by
  have h1 : φ (x - algebraMap K O a) = algebraMap K O s * (x - algebraMap K O a) := by
    have h2 : φ (x - algebraMap K O a) - algebraMap K O s * (x - algebraMap K O a) =
        algebraMap K O (s * a - a) := by
      rw [map_sub, hs, AlgHom.commutes, map_sub, map_mul]; ring
    have h3 : algebraMap K O (s * a - a) ∈ maximalIdeal O :=
      h2 ▸ sub_mem (hφ _ h) (Ideal.mul_mem_left _ _ h)
    have h4 : s * a - a = 0 := by
      by_contra h5
      exact h3 ((isUnit_iff_ne_zero.mpr h5).map (algebraMap K O))
    rw [h4, map_zero] at h2
    exact sub_eq_zero.mp h2
  have h2 : v ((maximalIdeal O).toCotangent ⟨φ (x - algebraMap K O a), hφ _ h⟩) =
      residue O (algebraMap K O s) * v ((maximalIdeal O).toCotangent ⟨_, h⟩) := by
    have h3 : (⟨φ (x - algebraMap K O a), hφ _ h⟩ : maximalIdeal O) =
        algebraMap K O s • ⟨_, h⟩ := Subtype.ext h1
    rw [h3, map_smul]
    refine ((v.restrictScalars O).map_smul _ _).trans ?_
    rw [Algebra.smul_def]
    rfl
  have h3 := mul_right_cancel₀ hv (hc.symm.trans h2)
  exact ((residue O).comp (algebraMap K O)).injective h3

end HodgeAtoms
