module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.structure_constant_uniqueness.graded_pairing_reconstruction.scalar_extension_left_dual_reconstruction
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Properties

public section

open scoped TensorProduct
open Module
open LinearMap (BilinForm)

/-- Graded reconstruction of a vector from its pairings against a basis.

`R` is a `ZMod 2`-graded (`𝒜`) supercommutative `K`-algebra, `V` a finite-dimensional
`ZMod 2`-graded (`𝒱`) `K`-vector space with a homogeneous basis `e`, and `B` an even
nondegenerate bilinear form with left-dual family `d` (`B (d i) (e j) = δ`). The carrier of the
extension is `R ⊗[K] V`, with coefficients on the left. `BR` is a biadditive pairing on it,
characterised by the Koszul-signed rule `BR (a ⊗ x) (b ⊗ y) = (-1) ^ (|x| |b|) a b B(x, y)` for
homogeneous `a, b, x, y`. The conclusion is `z = ∑ i, BR z (1 ⊗ e i) • (1 ⊗ d i)`, the node's
`z = ∑ B_R(z, eᵢ ⊗ 1)(eⁱ ⊗ 1)`.

Supercommutativity `_hsc` and evenness `_hBeven` are part of the node's setting; the proof does
not use them, so they are underscore-named. -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.structure_constant_uniqueness.graded_pairing_reconstruction"]
theorem HodgeAtoms.graded_pairing_reconstruction
    {K : Type*} [Field K]
    {R : Type*} [Ring R] [Algebra K R]
    (𝒜 : ZMod 2 → Submodule K R) [GradedAlgebra 𝒜]
    (_hsc : ∀ (i j : ZMod 2) (a b : R), a ∈ 𝒜 i → b ∈ 𝒜 j →
      a * b = (-1 : R) ^ (i.val * j.val) * (b * a))
    {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (𝒱 : ZMod 2 → Submodule K V) [DirectSum.Decomposition 𝒱]
    {I : Type*} [Fintype I] [DecidableEq I]
    (e : Basis I K V) (par : I → ZMod 2) (he : ∀ i, e i ∈ 𝒱 (par i))
    (B : BilinForm K V) (hB : B.Nondegenerate)
    (_hBeven : ∀ (i j : ZMod 2) (x y : V), x ∈ 𝒱 i → y ∈ 𝒱 j → i + j ≠ 0 → B x y = 0)
    (d : I → V) (hd : ∀ i j, B (d i) (e j) = if j = i then 1 else 0)
    (BR : (R ⊗[K] V) →+ (R ⊗[K] V) →+ R)
    (hBR : ∀ (i j k l : ZMod 2) (a b : R) (x y : V),
      a ∈ 𝒜 i → b ∈ 𝒜 j → x ∈ 𝒱 k → y ∈ 𝒱 l →
      BR (a ⊗ₜ[K] x) (b ⊗ₜ[K] y) =
        (-1 : R) ^ (k.val * j.val) * (a * b * algebraMap K R (B x y)))
    (z : R ⊗[K] V) :
    z = ∑ i, BR z (1 ⊗ₜ[K] e i) • ((1 : R) ⊗ₜ[K] d i) := by
  have hdual : ∀ i, d i = B.dualBasis hB e i := by
    intro i
    have h0 : B (d i - B.dualBasis hB e i) = 0 := by
      refine e.ext fun j => ?_
      simp [hd, LinearMap.BilinForm.apply_dualBasis_left]
    have := hB.1 (d i - B.dualBasis hB e i) (fun y => by simp [h0])
    exact sub_eq_zero.mp this
  have hP : ∀ (a : R) (x : V) (i : I),
      BR (a ⊗ₜ[K] x) (1 ⊗ₜ[K] e i) = a * algebraMap K R (B x (e i)) := by
    intro a x i
    induction a using DirectSum.Decomposition.inductionOn 𝒜 with
    | zero => simp
    | homogeneous a =>
      induction x using DirectSum.Decomposition.inductionOn 𝒱 with
      | zero => simp
      | homogeneous x =>
        have h := hBR _ _ _ _ (a : R) 1 (x : V) (e i) a.2 (SetLike.GradedOne.one_mem)
          x.2 (he i)
        simpa using h
      | add x x' hx hx' =>
        rw [TensorProduct.tmul_add, map_add, AddMonoidHom.add_apply, hx, hx']
        simp [mul_add]
    | add a a' ha ha' =>
      rw [TensorProduct.add_tmul, map_add, AddMonoidHom.add_apply, ha, ha', add_mul]
  have key := HodgeAtoms.scalar_extension_left_dual_reconstruction e B hB
    (fun z w => BR z w) (fun z w y => by simp) hP z
  conv_lhs => rw [key]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hdual i, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
