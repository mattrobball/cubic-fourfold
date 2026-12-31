module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.pullback_z_connection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.z_connection_from_homogeneity.operator_values.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.decomposition_of_matrices.matrix_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.z_connection_from_homogeneity.connection_combination

public section

open CategoryTheory
open scoped TensorProduct BigOperators DirectSum

namespace HodgeAtoms

/-- The eigenvalue of a tensor coordinate depends only on its degree, so the equations
pass from any homogeneous expansion to a homogeneous basis. -/
theorem graded_tensor_eigen_coordinates
    {V : ℕ → Type} [∀ n, AddCommGroup (V n)] [∀ n, Module ℂ (V n)]
    {A : Type} [AddCommGroup A] [Module ℂ A]
    {J I : Type} [Fintype J] [Fintype I]
    (b : Module.Basis J ℂ (⨁ n, V n)) (d : J → ℕ)
    (hb : ∀ j, ∃ v, b j = DirectSum.of V (d j) v)
    (s : I → ⨁ n, V n) (q : I → ℕ) (hs : ∀ i, ∃ v, s i = DirectSum.of V (q i) v)
    (x : J → A) (y : I → A) (h : ∑ j, b j ⊗ₜ[ℂ] x j = ∑ i, s i ⊗ₜ[ℂ] y i)
    (D : A →ₗ[ℂ] A) (w : ℕ → ℂ) (hy : ∀ i, D (y i) = w (q i) • y i) :
    ∀ j, D (x j) = w (d j) • x j := by
  let μ := DirectSum.toModule ℂ ℕ (⨁ n, V n) (fun n => w n • DirectSum.lof ℂ ℕ V n)
  have hμ (m : ℕ) (a : ⨁ n, V n) (ha : ∃ v, a = DirectSum.of V m v) : μ a = w m • a := by
    obtain ⟨v, rfl⟩ := ha
    change μ (DirectSum.lof ℂ ℕ V m v) = _
    unfold μ
    rw [DirectSum.toModule_lof]
    simp only [LinearMap.smul_apply, DirectSum.lof_eq_of]
  have he : (D.lTensor (⨁ n, V n)) (∑ j, b j ⊗ₜ[ℂ] x j) =
      (μ.rTensor A) (∑ j, b j ⊗ₜ[ℂ] x j) := by
    rw [h, map_sum, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [LinearMap.lTensor_tmul, LinearMap.rTensor_tmul, hμ _ _ (hs i), hy,
      TensorProduct.tmul_smul, TensorProduct.smul_tmul']
  rw [map_sum, map_sum] at he
  have eq : (fun j => D (x j)) = fun j => w (d j) • x j := by
    apply sum_basis_tmul_injective b
    exact (show (∑ j, b j ⊗ₜ[ℂ] D (x j)) = _ by
      simp only [LinearMap.lTensor_tmul, LinearMap.rTensor_tmul] at he
      refine he.trans ?_
      apply Finset.sum_congr rfl
      intro j _
      rw [hμ _ _ (hb j), TensorProduct.tmul_smul, TensorProduct.smul_tmul'])
  exact congrFun eq

/-- Compute a grading column using scalar Euler equations in any homogeneous expansion
of the parameter and section, independently of the basis defining the product. -/
theorem pullbackZConnection_homogeneous_column
    {V : ℕ → Type} [∀ n, AddCommGroup (V n)] [∀ n, Module ℂ (V n)]
    {J : Type} [Fintype J] (T : AlgCat.{0} ℂ) [TopologicalSpace T]
    {C : Type} [AddCommMonoid C] (d : {k : ℕ // 0 < k} → ℕ)
    {z a : T} {Q : C → T} {b : {k : ℕ // 0 < k} → T}
    (ops : LaurentConeBulkOperators T C d z a Q b)
    (dim : ℕ) (c₁ : ⨁ n, V n) (basis : Module.Basis J ℂ (⨁ n, V n)) (deg : J → ℕ) (u : J → T)
    (star : (T ⊗[ℂ] (⨁ n, V n)) →+ (T ⊗[ℂ] (⨁ n, V n)) →+ (T ⊗[ℂ] (⨁ n, V n)))
    {Ξ : Type} (κ : Ξ → ⨁ n, V n) (χ : Ξ → C →+ ℂ) (w : Ξ → ℂ) (ξ : Ξ)
    {K : Type} [Fintype K] (e : K → {k : ℕ // 0 < k}) (W : ℂ)
    (hbasis : ∀ l, ∃ v, basis l = DirectSum.of V (deg l) v)
    (hstar : ∀ (t : T) f g, star (t • f) g = t • star f g)
    (hz : ∀ t : T, z * t = t * z) (hκ : κ ξ = c₁)
    {I : Type} [Fintype I] (s : I → ⨁ n, V n) (q : I → ℕ)
    (hs : ∀ i, ∃ v, s i = DirectSum.of V (q i) v) (t x : I → T)
    (ht : ∑ l, basis l ⊗ₜ[ℂ] u l = ∑ i, s i ⊗ₜ[ℂ] t i)
    (h0 : ∀ i, ops.zEuler (t i) = 0)
    (hu : ∀ i, ops.curveDerivation (χ ξ) (w ξ) (t i) +
      ∑ α, (1 - (d (e α) : ℂ) / 2) • (b (e α) * ops.bulkDerivative (e α) (t i)) =
        (1 - (q i : ℂ) / 2) • t i)
    (hx : ∀ i, ops.zEuler (x i) + ops.curveDerivation (χ ξ) (w ξ) (x i) +
      ∑ α, (1 - (d (e α) : ℂ) / 2) • (b (e α) * ops.bulkDerivative (e α) (x i)) =
        ((W - (q i : ℂ)) / 2) • x i) :
    let f : (⨁ n, V n) ⊗[ℂ] T := ∑ i, s i ⊗ₜ[ℂ] x i
    let mul (a : T) := LinearMap.lTensor (⨁ n, V n) (LinearMap.mulLeft ℂ a)
    let pull := parameterPullbackOperators T d ops basis u star κ χ w
    (∀ l, ops.zEuler (u l) = 0) ∧
      pullbackZConnection T d ops dim c₁ basis deg u star f =
        ((W - (dim : ℂ)) / 2) • mul z f - pull.2 ξ f -
          ∑ α, (1 - (d (e α) : ℂ) / 2) • mul (b (e α)) (pull.1 (e α) f) := by
  intro f mul pull
  let B : T →ₗ[ℂ] T := ∑ α, (1 - (d (e α) : ℂ) / 2) •
    (LinearMap.mulLeft ℂ (b (e α)) ∘ₗ ops.bulkDerivative (e α))
  have hB (a : T) : B a =
      ∑ α, (1 - (d (e α) : ℂ) / 2) • (b (e α) * ops.bulkDerivative (e α) a) := by
    simp only [B, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearMap.mulLeft_apply]
  have hu0 := graded_tensor_eigen_coordinates basis deg hbasis s q hs u t ht ops.zEuler
    (fun _ => 0) (by simpa only [zero_smul] using h0)
  simp only [zero_smul] at hu0
  refine ⟨hu0, ?_⟩
  obtain ⟨y, hy⟩ := exists_sum_basis_tmul basis f
  have hu' := graded_tensor_eigen_coordinates basis deg hbasis s q hs u t ht
    (ops.curveDerivation (χ ξ) (w ξ) + B) (fun n => 1 - (n : ℂ) / 2)
    (by simpa only [LinearMap.add_apply, hB] using hu)
  have hx' := graded_tensor_eigen_coordinates basis deg hbasis s q hs y x hy.symm
    (ops.zEuler + ops.curveDerivation (χ ξ) (w ξ) + B) (fun n => (W - (n : ℂ)) / 2)
    (by simpa only [LinearMap.add_apply, hB] using hx)
  simp only [LinearMap.add_apply, hB] at hu' hx'
  rw [hy]
  exact pullbackZConnection_eq_combination T d ops dim c₁ basis deg u star κ χ w ξ e y W
    hbasis hstar hz hκ hu0 hu' hx'

end HodgeAtoms
