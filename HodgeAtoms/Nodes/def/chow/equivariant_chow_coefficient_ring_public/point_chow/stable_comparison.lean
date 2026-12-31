module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.point_chow.product_proj_structure
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.point_chow.monomial_transport
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.point_chow.rational_basis
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.point_chow.bounded_basis
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Homogeneous
public import Mathlib.LinearAlgebra.TensorProduct.Basis
import StacksFrontier.AlgebraicGeometry.Chow.ChernClassHigher.ProjectiveBundleRelation

public section

open scoped TensorProduct

namespace HodgeAtoms.Stack

open Stacks.Chow

universe u

/-- A realization of the product Chow groups which intertwines the hyperplane
steps identifies homogeneous polynomials with the realized stable group. -/
theorem productProj_stable_comparison (K : Type u) [Field K] (n r p : ℕ) (hp : p ≤ n)
    {M V H : Type*} [AddCommGroup M] [Module ℚ M] [AddCommGroup V] [Module ℚ V]
    [AddCommGroup H] [Module ℚ H] (b : Module.Basis (Fin r) ℚ M)
    (L : SymmetricAlgebra ℚ M →ₗ[ℚ] V) (inc : H →ₗ[ℚ] V)
    (D : ℤ) (hD : ((r * n : ℕ) : ℤ) - p = D)
    (E : (ℚ ⊗[ℤ] chowGroup (fieldChowSituation K) (sX_r K n r) D) ≃ₗ[ℚ] H)
    (F : ∀ d, chowGroup (fieldChowSituation K) (sX_r K n r) d → V)
    (hE : ∀ x, F D x = inc (E ((1 : ℚ) ⊗ₜ[ℤ] x)))
    (hz : L 1 = F _ (fundamentalChowClass (fieldChowSituation K) (sX_r K n r)
      ((r * n : ℕ) : ℤ)))
    (step : ∀ (j : Fin r) (d : ℤ), D ≤ d →
      ∀ (x : chowGroup (fieldChowSituation K) (sX_r K n r) (d + 1))
        (a : SymmetricAlgebra ℚ M), L a = F (d + 1) x →
      L (SymmetricAlgebra.ι ℚ M (b j) * a) = F d ((invCap (fieldChowSituation K)
        (sX_r K n r) (productProjLine K n r j)).capOnChow
          (fieldChowSituation K) (sX_r K n r) d x)) :
    ∃ e : TauCeti.SymmetricAlgebra.homogeneousSubmodule ℚ M p ≃ₗ[ℚ] H,
      ∀ a, L a.val = inc (e a) := by
  obtain ⟨B, hB⟩ := symmetricPower_bounded_basis b hp D hD
  obtain ⟨C, hC⟩ := productProj_rational_basis K n r D
  let e := (B.equiv C (Equiv.refl _)).trans E
  have he : L.comp (TauCeti.SymmetricAlgebra.homogeneousSubmodule ℚ M p).subtype =
      inc.comp e.toLinearMap := by
    apply B.ext
    intro α
    change L (B α).val = inc (E (B.equiv C (Equiv.refl _) (B α)))
    rw [hB, Module.Basis.equiv_apply, Equiv.refl_apply, hC, ← hE]
    have castF {a d : ℤ} (h : a = d)
        (x : chowGroup (fieldChowSituation K) (sX_r K n r) a) :
        F d (chowGroupCast (fieldChowSituation K) (sX_r K n r) h x) = F a x := by
      subst d
      rw [chowGroupCast_rfl]
    rw [castF]
    exact productProj_monomial_transport K n r (fun j => SymmetricAlgebra.ι ℚ M (b j))
      L D F step _ hz (fun j => (α.val j).val) α.property.ge
  exact ⟨e, fun a => LinearMap.congr_fun he a⟩

end HodgeAtoms.Stack
