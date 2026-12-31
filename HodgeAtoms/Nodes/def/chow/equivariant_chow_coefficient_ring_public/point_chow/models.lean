module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.point_chow.product_proj_structure
public import HodgeAtoms.Nodes.Concepts.cb7e60ecb3a37d9e66566772
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Homogeneous
public import Mathlib.LinearAlgebra.TensorProduct.Basis
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.point_chow.stable_comparison
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.point_chow.rational_basis
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.coefficient_bijective
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Pi
import Mathlib.LinearAlgebra.DFinsupp

public section

open CategoryTheory Stacks.Chow
open scoped TensorProduct DirectSum Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u v

local notation "inc[" P ", " i "]" => DirectSum.lof ℚ ℤ (fun j => EquivariantChowGroup P j) i

/-- A stable projective model of the homology computes the coefficient map
whenever operations are detected on the chosen class. -/
theorem equivariantChow_bijective_of_projective_models
    {K : Type u} [Field K] {r : ℕ} (P : AffineEquivariantDMStack K r)
    {M : Type v} [AddCommGroup M] [Module ℚ M] (b : Module.Basis (Fin r) ℚ M)
    (φ : SymmetricAlgebra ℚ M →ₐ[ℚ] equivariantOperationalChowRing P)
    (z : EquivariantChowGroup P 0)
    (hdeg : ∀ p : ℕ, ∀ a ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule ℚ M p,
      (φ a).val ∈ EquivariantOperationalChowClass P (p : ℤ))
    (hdet : ∀ p : ℤ, ∀ c : EquivariantOperationalChowClass P p,
      equivariantChowOperatorAt c.val P (𝟙 _) (inc[P, 0] z) = 0 → c = 0)
    (model : ∀ p : ℕ, ∃ n : ℕ, p ≤ n ∧
      ∃ F : ∀ d : ℤ, chowGroup (fieldChowSituation K) (sX_r K n r) d →
          (⨁ i : ℤ, EquivariantChowGroup P i),
        (∀ i d : ℤ, -(p : ℤ) ≤ i → i + ((r * n : ℕ) : ℤ) = d →
          ∃ E : (ℚ ⊗[ℤ] chowGroup (fieldChowSituation K) (sX_r K n r) d) ≃ₗ[ℚ]
            EquivariantChowGroup P i, ∀ x, F d x = inc[P, i] (E ((1 : ℚ) ⊗ₜ[ℤ] x))) ∧
        F _ (fundamentalChowClass (fieldChowSituation K) (sX_r K n r)
          ((r * n : ℕ) : ℤ)) = inc[P, 0] z ∧
        ∀ (j : Fin r) (d : ℤ), ((r * n : ℕ) : ℤ) - p ≤ d →
          ∀ x : chowGroup (fieldChowSituation K) (sX_r K n r) (d + 1),
            equivariantChowOperatorAt (φ (SymmetricAlgebra.ι ℚ M (b j))).val P (𝟙 _)
              (F (d + 1) x) = F d ((invCap (fieldChowSituation K) (sX_r K n r)
                (productProjLine K n r j)).capOnChow (fieldChowSituation K) (sX_r K n r) d x)) :
    Function.Bijective φ := by
  classical
  let t : EquivariantChowTest P := ⟨P, 𝟙 _⟩
  let L : SymmetricAlgebra ℚ M →ₗ[ℚ] (⨁ i : ℤ, EquivariantChowGroup P i) :=
    (LinearMap.applyₗ (inc[P, 0] z)).comp ((LinearMap.proj t).comp
      (((equivariantOperationalChowRing P).val.comp φ).toLinearMap))
  have compare (p : ℕ) (i : ℤ) (hi : i = -(p : ℤ)) :
      ∃ e : TauCeti.SymmetricAlgebra.homogeneousSubmodule ℚ M p ≃ₗ[ℚ] EquivariantChowGroup P i,
        ∀ a, L a.val = inc[P, i] (e a) := by
    obtain ⟨n, hn, F, hE, hz, hs⟩ := model p
    obtain ⟨E, he⟩ := hE i (((r * n : ℕ) : ℤ) - p) hi.ge (by omega)
    refine productProj_stable_comparison K n r p hn b L (inc[P, i]) _ rfl E F he ?_ ?_
    · change (φ 1).val t (inc[P, 0] z) = _
      rw [map_one, hz]
      rfl
    · intro j d hd x a ha
      change (φ (SymmetricAlgebra.ι ℚ M (b j) * a)).val t (inc[P, 0] z) = _
      rw [map_mul]
      change (φ (SymmetricAlgebra.ι ℚ M (b j))).val t (L a) = _
      rw [ha]
      exact hs j d hd x
  refine equivariantChow_bijective_of_fundamentalClass P φ z hdeg ?_ ?_ hdet
  · intro i x
    constructor
    · intro hi
      obtain ⟨n, _, F, hE, _⟩ := model 0
      obtain ⟨E, _⟩ := hE i (i + ((r * n : ℕ) : ℤ)) (by omega) rfl
      obtain ⟨B, _⟩ := productProj_rational_basis K n r (i + ((r * n : ℕ) : ℤ))
      apply E.symm.injective
      apply B.ext_elem_iff.mpr
      intro α
      have h := α.property
      rw [← Nat.cast_sum] at h
      omega
    · intro hi
      obtain ⟨e, he⟩ := compare (-i).toNat i (by omega)
      obtain ⟨a, rfl⟩ := e.surjective x
      exact ⟨a.val, a.property, he a⟩
  · intro p a ha hzero
    obtain ⟨e, he⟩ := compare p (-(p : ℤ)) rfl
    have h := (he ⟨a, ha⟩).symm.trans hzero
    have hc := congrArg (DirectSum.component ℚ ℤ (fun j => EquivariantChowGroup P j)
      (-(p : ℤ))) h
    erw [DirectSum.component.lof_self, map_zero] at hc
    exact congrArg Subtype.val (e.map_eq_zero_iff.mp hc)

end HodgeAtoms.Stack
