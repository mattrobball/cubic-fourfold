module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.pullback_z_connection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.z_connection_from_homogeneity.graded_coordinates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.z_connection_from_homogeneity.leibniz

public section
open CategoryTheory
open scoped TensorProduct BigOperators DirectSum
namespace HodgeAtoms

/-- On one summand the grading connection satisfies the scalar Leibniz rule and its
values on homogeneous columns are given by the common Euler combination. -/
theorem finiteSlice_euler_side
    {V : ℕ → Type} [∀ n, AddCommGroup (V n)] [∀ n, Module ℂ (V n)]
    {J : Type} [Fintype J] (T : AlgCat.{0} ℂ) [TopologicalSpace T]
    {C : Type} [AddCommMonoid C] (d : {k : ℕ // 0 < k} → ℕ)
    {z a : T} {Q : C → T} {b : {k : ℕ // 0 < k} → T}
    (ops : LaurentConeBulkOperators T C d z a Q b)
    (dim : ℕ) (c₁ : ⨁ n, V n) (basis : Module.Basis J ℂ (⨁ n, V n)) (deg : J → ℕ) (u : J → T)
    (star : (T ⊗[ℂ] (⨁ n, V n)) →+ (T ⊗[ℂ] (⨁ n, V n)) →+ (T ⊗[ℂ] (⨁ n, V n)))
    {Ξ : Type} (κ : Ξ → ⨁ n, V n) (χ : Ξ → C →+ ℂ) (w : Ξ → ℂ) (ξ : Ξ)
    {K : Type} [Fintype K] (e : K → {k : ℕ // 0 < k}) [Nonempty K] (W : K → ℂ)
    (hbasis : ∀ l, ∃ v, basis l = DirectSum.of V (deg l) v)
    (hstar : ∀ (t : T) f g, star (t • f) g = t • star f g)
    (hz : ∀ t : T, z * t = t * z) (hκ : κ ξ = c₁)
    {I : Type} [Fintype I] (s : I → ⨁ n, V n) (q : I → ℕ)
    (hs : ∀ i, ∃ v, s i = DirectSum.of V (q i) v) (t : I → T) (x : K → I → T)
    (ht : ∑ l, basis l ⊗ₜ[ℂ] u l = ∑ i, s i ⊗ₜ[ℂ] t i)
    (h0 : ∀ i, ops.zEuler (t i) = 0)
    (hu : ∀ i, ops.curveDerivation (χ ξ) (w ξ) (t i) +
      ∑ α, (1 - (d (e α) : ℂ) / 2) • (b (e α) * ops.bulkDerivative (e α) (t i)) =
        (1 - (q i : ℂ) / 2) • t i)
    (he : ∀ (c : T) y, star ((TensorProduct.comm ℂ (⨁ n, V n) T)
      (pullbackEulerField T c₁ basis deg u)) (c • y) =
        c • star ((TensorProduct.comm ℂ (⨁ n, V n) T)
          (pullbackEulerField T c₁ basis deg u)) y)
    (hx : ∀ k i, ops.zEuler (x k i) + ops.curveDerivation (χ ξ) (w ξ) (x k i) +
      ∑ α, (1 - (d (e α) : ℂ) / 2) • (b (e α) * ops.bulkDerivative (e α) (x k i)) =
        ((W k - (q i : ℂ)) / 2) • x k i) :
    let H := ⨁ n, V n
    let swap := TensorProduct.comm ℂ H T
    let mul (a : T) := LinearMap.lTensor H (LinearMap.mulLeft ℂ a)
    let pull := parameterPullbackOperators T d ops basis u star κ χ w
    let Z := pullbackZConnection T d ops dim c₁ basis deg u star
    ∃ L : H ⊗[ℂ] T →+ H ⊗[ℂ] T,
      (∀ x, L x = Z x) ∧
      (∀ c y, swap (L (swap.symm (c • swap y))) =
        (z * ops.zEuler c) • swap y + c • swap (L y)) ∧
      ∀ k, let f := ∑ i, s i ⊗ₜ[ℂ] x k i
           Z f = mul (((W k - (dim : ℂ)) / 2) • z) f - pull.2 ξ f -
             ∑ α, mul ((1 - (d (e α) : ℂ) / 2) • b (e α)) (pull.1 (e α) f) := by
  intro H swap mul pull Z
  have column (k : K) := pullbackZConnection_homogeneous_column T d ops dim c₁ basis deg u
    star κ χ w ξ e (W k) hbasis hstar hz hκ s q hs t (x k) ht h0 hu (hx k)
  obtain ⟨L, hL, hd⟩ := pullbackZConnection_leibniz T d ops dim c₁ basis deg u star hz
    (column (Classical.arbitrary K)).1 he
  refine ⟨L, hL, hd, ?_⟩
  have hm (c : ℂ) (a : T) (y : H ⊗[ℂ] T) : mul (c • a) y = c • mul a y := by
    induction y using TensorProduct.inductionOn with
    | tmul v t =>
      simp only [mul, LinearMap.lTensor_tmul, LinearMap.mulLeft_apply, smul_mul_assoc,
        TensorProduct.tmul_smul]
    | add y y' hy hy' => rw [map_add, map_add, smul_add, hy, hy']
  intro k f
  simp only [hm]
  exact (column k).2

end HodgeAtoms
