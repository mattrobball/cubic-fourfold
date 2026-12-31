module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.triple_root_property.base_change_charpoly
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix

@[expose] public section

open Polynomial
open scoped TensorProduct

namespace HodgeAtoms

/-- Let `K` be a field, `R` a commutative `K`-algebra, `V` a finite-dimensional `K`-vector space,
`S` a subspace of `V` with a finite basis `b`, and `κ` an `R`-linear endomorphism of `R ⊗ V`
preserving `R ⊗ S`. If `κ (1 ⊗ b j) = ∑ l, N l j ⊗ b l` for all `j`, then the characteristic
polynomial of `κ` on `R ⊗ S` is the characteristic polynomial of the matrix `N`. -/
@[blueprint "ROOT.nonempty.general_nonrational.cubic_fails_property.charpoly_of_matrix"]
theorem baseChangeCharpoly_eq_matrix_charpoly {K R V J : Type*} [Field K] [CommRing R]
    [Algebra K R] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [Fintype J] [DecidableEq J] (S : Submodule K V)
    (κ : (R ⊗[K] V) →ₗ[R] (R ⊗[K] V))
    (hκ : ∀ x ∈ S.baseChange R, κ x ∈ S.baseChange R)
    (b : Module.Basis J K S) (N : Matrix J J R)
    (h : ∀ j, κ ((1 : R) ⊗ₜ[K] (b j : V)) = ∑ l, N l j ⊗ₜ[K] (b l : V)) :
    baseChangeCharpoly S κ hκ = N.charpoly := by
  classical
  let B : Module.Basis J R (R ⊗[K] S) := Module.Basis.baseChange R b
  let e := Submodule.toBaseChange.toLinearEquiv R S
  let f : (R ⊗[K] S) →ₗ[R] (R ⊗[K] S) :=
    e.symm.toLinearMap ∘ₗ κ.restrict hκ ∘ₗ e.toLinearMap
  have hB : ∀ j, ((e (B j) : S.baseChange R) : R ⊗[K] V) = (1 : R) ⊗ₜ[K] (b j : V) := by
    intro j
    simp [B, e]
  have hf : ∀ j, f (B j) = ∑ l, N l j • B l := by
    intro j
    apply e.injective
    apply Subtype.ext
    simp only [f, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
      LinearMap.coe_restrict_apply, hB, h, map_sum, map_smul, Submodule.coe_sum,
      Submodule.coe_smul_of_tower, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have hmat : LinearMap.toMatrix B B f = N := by
    ext l j
    rw [LinearMap.toMatrix_apply, hf]
    simp [Finsupp.single_apply]
  change LinearMap.charpoly f = N.charpoly
  rw [← LinearMap.charpoly_toMatrix f B, hmat]

end HodgeAtoms
