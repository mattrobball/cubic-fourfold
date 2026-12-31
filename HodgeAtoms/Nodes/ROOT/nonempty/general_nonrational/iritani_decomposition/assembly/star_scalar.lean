module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.child1

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.child1.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.child1.even_product_self_adjoint.api
public import Mathlib.LinearAlgebra.TensorProduct.Map

public section

open scoped TensorProduct
open HodgeAtoms
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.bulk_coordinate_ideal_filtration
open LinearMap (BilinForm)

open HodgeAtoms.Nodes.Concepts.FilteredActualQuantumCoefficientSubstitution
namespace HodgeAtoms

theorem filteredSubstitution_star_smul_left {A V L M_Y : Type*}
    [Ring A] [Algebra ℂ A]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [Fintype L] [LinearOrder L] [DecidableEq L]
    [CommMonoid M_Y]
    {grading : ℤ × ZMod 2 → Submodule ℂ A}
    [GradedRing grading]
    [SupercommutativeAlgebra A grading]
    {𝒜 : ZMod 2 → Submodule ℂ A}
    [GradedAlgebra 𝒜]
    {𝒱 : ZMod 2 → Submodule ℂ V}
    [DirectSum.Decomposition 𝒱]
    {F : ℕ → Ideal A}
    {φ : Module.Basis L ℂ V}
    {l₀ : L}
    {deg : L → ℤ}
    {B : BilinForm ℂ V}
    {d_dual : L → V}
    {BA : (A ⊗[ℂ] V) →+ (A ⊗[ℂ] V) →+ A}
    {pair : {l : L // l ≠ l₀ ∧ deg l = 2} → M_Y → ℂ}
    {c_Y : M_Y → A}
    {a : L → L → L → M_Y → ({l : L // l ≠ l₀ ∧ deg l ≠ 2} → ℕ) → ℂ}
    {u : L → A}
    {h : {l : L // l ≠ l₀ ∧ deg l = 2} → ℂ}
    {v : {l : L // l ≠ l₀ ∧ deg l = 2} → A}
    {u' : {l : L // l ≠ l₀ ∧ deg l ≠ 2} → A}
    {exp_v : M_Y → A}
    {c_eval : L → L → L → A}
    {star : (A ⊗[ℂ] V) →+ (A ⊗[ℂ] V) →+ (A ⊗[ℂ] V)}
    (hfil : filteredActualQuantumCoefficientSubstitution
      grading 𝒜 𝒱 F φ l₀ deg B d_dual BA pair c_Y a u h v u' exp_v c_eval star)
    (c : ℂ) (x y : A ⊗[ℂ] V) : star (c • x) y = c • star x y := by
  let T : (A ⊗[ℂ] V) →+ (A ⊗[ℂ] V) :=
    (c • LinearMap.id (R := ℂ) (M := A ⊗[ℂ] V)).toAddMonoidHom
  refine DFunLike.congr_fun (addMonoidHom_ext_homogeneous_tmul 𝒜 φ
    (star (c • x)) (T.comp (star x)) ?_) y
  intro q b j hb
  let f := star.flip (b ⊗ₜ[ℂ] φ j)
  refine DFunLike.congr_fun (addMonoidHom_ext_homogeneous_tmul 𝒜 φ
    (f.comp T) (T.comp f) ?_) x
  intro p a i ha
  change star (c • (a ⊗ₜ[ℂ] φ i)) (b ⊗ₜ[ℂ] φ j) =
    c • star (a ⊗ₜ[ℂ] φ i) (b ⊗ₜ[ℂ] φ j)
  rw [TensorProduct.smul_tmul',
      star_tmul hfil p q _ _ _ _ _ _ ((𝒜 p).smul_mem c ha) hb (basis_mem hfil i) (basis_mem hfil j),
      star_tmul hfil p q _ _ _ _ _ _ ha hb (basis_mem hfil i) (basis_mem hfil j),
      smul_mul_assoc, mul_smul_comm, smul_assoc]

end HodgeAtoms
