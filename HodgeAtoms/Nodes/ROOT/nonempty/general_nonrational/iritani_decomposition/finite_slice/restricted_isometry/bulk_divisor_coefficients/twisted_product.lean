module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.child1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.child1.even_product_self_adjoint.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.child1.api

public section

open scoped TensorProduct
open LinearMap (BilinForm)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.bulk_coordinate_ideal_filtration

namespace HodgeAtoms.Nodes.Concepts.FilteredActualQuantumCoefficientSubstitution



/-- The sign of moving a homogeneous scalar through a product combines the
coefficient sign and the tensor sign into the total parity sign. -/
theorem total_parity_sign {A : Type*} [Ring A] (r δ p q : ZMod 2) :
    (-1 : A) ^ (r.val * (p + q).val) * (-1 : A) ^ ((r + δ).val * p.val) =
      (-1 : A) ^ (δ.val * p.val) * (-1 : A) ^ (r.val * q.val) := by
  have he : ∀ a b c d : ZMod 2,
      (a.val * (c + d).val + (a + b).val * c.val) % 2 =
      (b.val * c.val + a.val * d.val) % 2 := by decide
  rw [← pow_add, ← pow_add, neg_one_pow_eq_pow_mod_two, he,
    ← neg_one_pow_eq_pow_mod_two]

/-- Right scalar rule for multiplication by a homogeneous section, including
the parity twist needed in an odd bulk direction. -/
theorem star_smul_right_of_total_parity {A V L M_Y : Type*}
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
    [dv : DirectSum.Decomposition 𝒱]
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

    (δ : ZMod 2) (P : A →ₗ[ℂ] A)
    (hP : ∀ p c, c ∈ 𝒜 p → P c = (-1 : A) ^ (δ.val * p.val) * c)
    (v₀ : L → A) (hv : ∀ i, v₀ i ∈ 𝒜 ((deg i : ZMod 2) + δ))
    (c : A) (y : A ⊗[ℂ] V) :
    star (∑ i, v₀ i ⊗ₜ[ℂ] φ i) (c • y) =
      P c • star (∑ i, v₀ i ⊗ₜ[ℂ] φ i) y := by
  have hpure (i : L) (p q : ZMod 2) (x b : A) (j : L) (hx : x ∈ 𝒜 p) (hb : b ∈ 𝒜 q) :
      star (v₀ i ⊗ₜ[ℂ] φ i) (x • (b ⊗ₜ[ℂ] φ j)) =
        P x • star (v₀ i ⊗ₜ[ℂ] φ i) (b ⊗ₜ[ℂ] φ j) := by
    let r := (deg i : ZMod 2)
    have hxb : x * b ∈ 𝒜 (p + q) := SetLike.GradedMul.mul_mem hx hb
    have hcomm := supercommute hfil (r + δ) p (v₀ i) x (hv i) hx
    rw [TensorProduct.smul_tmul', smul_eq_mul,
      star_tmul hfil _ _ _ _ _ _ _ _ (hv i) hxb (basis_mem hfil i) (basis_mem hfil j),
      star_tmul hfil _ _ _ _ _ _ _ _ (hv i) hb (basis_mem hfil i) (basis_mem hfil j),
      smul_smul, hP p x hx, ← mul_assoc (v₀ i), hcomm]
    congr 1
    calc
      _ = ((-1 : A) ^ (r.val * (p + q).val) * (-1 : A) ^ ((r + δ).val * p.val)) *
            (x * (v₀ i * b)) := by simp only [mul_assoc, r]
      _ = _ := by
        rw [total_parity_sign]
        simp only [mul_assoc]
        rw [← mul_assoc ((-1 : A) ^ (r.val * q.val)) x,
          ((Commute.neg_one_left x).pow_left _).eq, mul_assoc]
  have hterm (i : L) : star (v₀ i ⊗ₜ[ℂ] φ i) (c • y) =
      P c • star (v₀ i ⊗ₜ[ℂ] φ i) y := by
    induction c using DirectSum.Decomposition.inductionOn (ℳ := 𝒜) with
    | zero => simp
    | homogeneous x =>
      let t := star (v₀ i ⊗ₜ[ℂ] φ i)
      let m := smulAddHom A (A ⊗[ℂ] V)
      exact DFunLike.congr_fun (addMonoidHom_ext_homogeneous_tmul 𝒜 φ
        (t.comp (m x)) ((m (P x)).comp t) (fun q b j hb => hpure i _ q x b j x.2 hb)) y
    | add a b ha hb => rw [add_smul, map_add, ha, hb, map_add, add_smul]
  simp only [map_sum, AddMonoidHom.finsetSum_apply, Finset.smul_sum, hterm]

end HodgeAtoms.Nodes.Concepts.FilteredActualQuantumCoefficientSubstitution
