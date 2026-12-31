module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.structure_constant_uniqueness.graded_pairing_reconstruction
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.RingTheory.GradedAlgebra.Basic

public section

open scoped TensorProduct
open Module
open LinearMap (BilinForm)

/-- Uniqueness of a biadditive Koszul-linear product from its structure constants.

`R` is a `ZMod 2`-graded supercommutative `K`-algebra and `V` a finite-dimensional
`ZMod 2`-graded `K`-vector space with homogeneous basis `e`. The pairing `B` is even and
nondegenerate, with left-dual family `d`. The carrier is `R ⊗[K] V` (coefficients on the
left). `BR` is the Koszul-signed extension of `B`. Two biadditive maps `μ, ν` that obey the
same Koszul rule on homogeneous pure tensors and have the same structure constants
`BR (μ (1 ⊗ e i) (1 ⊗ e j)) (1 ⊗ e ℓ) = c i j ℓ` reconstruct on each basis pair by
`graded_pairing_reconstruction`, hence agree there; expanding arbitrary tensors in the
left-coefficient basis and applying biadditivity and the Koszul rule gives `μ = ν`. -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.structure_constant_uniqueness"]
theorem HodgeAtoms.structure_constant_uniqueness
    {K : Type*} [Field K]
    {R : Type*} [Ring R] [Algebra K R]
    (𝒜 : ZMod 2 → Submodule K R) [GradedAlgebra 𝒜]
    (hsc : ∀ (i j : ZMod 2) (a b : R), a ∈ 𝒜 i → b ∈ 𝒜 j →
      a * b = (-1 : R) ^ (i.val * j.val) * (b * a))
    {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (𝒱 : ZMod 2 → Submodule K V) [DirectSum.Decomposition 𝒱]
    {I : Type*} [Fintype I] [DecidableEq I]
    (e : Basis I K V) (par : I → ZMod 2) (he : ∀ i, e i ∈ 𝒱 (par i))
    (B : BilinForm K V) (hB : B.Nondegenerate)
    (hBeven : ∀ (i j : ZMod 2) (x y : V), x ∈ 𝒱 i → y ∈ 𝒱 j → i + j ≠ 0 → B x y = 0)
    (d : I → V) (hd : ∀ i j, B (d i) (e j) = if j = i then 1 else 0)
    (BR : (R ⊗[K] V) →+ (R ⊗[K] V) →+ R)
    (hBR : ∀ (i j k l : ZMod 2) (a b : R) (x y : V),
      a ∈ 𝒜 i → b ∈ 𝒜 j → x ∈ 𝒱 k → y ∈ 𝒱 l →
      BR (a ⊗ₜ[K] x) (b ⊗ₜ[K] y) =
        (-1 : R) ^ (k.val * j.val) * (a * b * algebraMap K R (B x y)))
    (c : I → I → I → R)
    (μ ν : (R ⊗[K] V) →+ (R ⊗[K] V) →+ (R ⊗[K] V))
    (hμ : ∀ (i j k l : ZMod 2) (a b : R) (x y : V),
      a ∈ 𝒜 i → b ∈ 𝒜 j → x ∈ 𝒱 k → y ∈ 𝒱 l →
      μ (a ⊗ₜ[K] x) (b ⊗ₜ[K] y) =
        ((-1 : R) ^ (k.val * j.val) * (a * b)) • μ (1 ⊗ₜ[K] x) (1 ⊗ₜ[K] y))
    (hν : ∀ (i j k l : ZMod 2) (a b : R) (x y : V),
      a ∈ 𝒜 i → b ∈ 𝒜 j → x ∈ 𝒱 k → y ∈ 𝒱 l →
      ν (a ⊗ₜ[K] x) (b ⊗ₜ[K] y) =
        ((-1 : R) ^ (k.val * j.val) * (a * b)) • ν (1 ⊗ₜ[K] x) (1 ⊗ₜ[K] y))
    (hcμ : ∀ i j ℓ, BR (μ (1 ⊗ₜ[K] e i) (1 ⊗ₜ[K] e j)) (1 ⊗ₜ[K] e ℓ) = c i j ℓ)
    (hcν : ∀ i j ℓ, BR (ν (1 ⊗ₜ[K] e i) (1 ⊗ₜ[K] e j)) (1 ⊗ₜ[K] e ℓ) = c i j ℓ) :
    (∀ i j, μ (1 ⊗ₜ[K] e i) (1 ⊗ₜ[K] e j) = ∑ ℓ, c i j ℓ • (1 ⊗ₜ[K] d ℓ)) ∧
    (∀ i j, ν (1 ⊗ₜ[K] e i) (1 ⊗ₜ[K] e j) = ∑ ℓ, c i j ℓ • (1 ⊗ₜ[K] d ℓ)) ∧
    μ = ν := by
  have recon (z : R ⊗[K] V) :
      z = ∑ i, BR z (1 ⊗ₜ[K] e i) • (1 ⊗ₜ[K] d i) :=
    HodgeAtoms.graded_pairing_reconstruction 𝒜 hsc 𝒱 e par he B hB hBeven d hd BR hBR z
  have hμexp : ∀ i j,
      μ (1 ⊗ₜ[K] e i) (1 ⊗ₜ[K] e j) = ∑ ℓ, c i j ℓ • (1 ⊗ₜ[K] d ℓ) := by
    intro i j
    rw [recon (μ (1 ⊗ₜ[K] e i) (1 ⊗ₜ[K] e j))]
    exact Finset.sum_congr rfl fun ℓ _ => by rw [hcμ]
  have hνexp : ∀ i j,
      ν (1 ⊗ₜ[K] e i) (1 ⊗ₜ[K] e j) = ∑ ℓ, c i j ℓ • (1 ⊗ₜ[K] d ℓ) := by
    intro i j
    rw [recon (ν (1 ⊗ₜ[K] e i) (1 ⊗ₜ[K] e j))]
    exact Finset.sum_congr rfl fun ℓ _ => by rw [hcν]
  have hbasis : ∀ i j,
      μ (1 ⊗ₜ[K] e i) (1 ⊗ₜ[K] e j) = ν (1 ⊗ₜ[K] e i) (1 ⊗ₜ[K] e j) := by
    intro i j
    rw [hμexp, hνexp]
  have hpure : ∀ (a b : R) (i j : I),
      μ (a ⊗ₜ[K] e i) (b ⊗ₜ[K] e j) = ν (a ⊗ₜ[K] e i) (b ⊗ₜ[K] e j) := by
    intro a b i j
    induction a using DirectSum.Decomposition.inductionOn 𝒜 with
    | zero => simp [TensorProduct.zero_tmul]
    | homogeneous a =>
      induction b using DirectSum.Decomposition.inductionOn 𝒜 with
      | zero => simp [TensorProduct.zero_tmul]
      | homogeneous b =>
        rw [hμ _ _ _ _ (a : R) (b : R) (e i) (e j) a.2 b.2 (he i) (he j),
          hν _ _ _ _ (a : R) (b : R) (e i) (e j) a.2 b.2 (he i) (he j), hbasis]
      | add b b' hb hb' =>
        rw [TensorProduct.add_tmul, map_add, map_add, hb, hb']
    | add a a' ha ha' =>
      rw [TensorProduct.add_tmul, map_add, AddMonoidHom.add_apply,
        map_add, AddMonoidHom.add_apply, ha, ha']
  have hsumL :
      ∀ (φ : (R ⊗[K] V) →+ (R ⊗[K] V) →+ (R ⊗[K] V)) (s : Finset I)
        (f : I → R ⊗[K] V) (w : R ⊗[K] V),
        φ (∑ i ∈ s, f i) w = ∑ i ∈ s, φ (f i) w := by
    intro φ s f w
    refine Finset.induction_on s ?_ ?_
    · simp
    · intro i s hi ih
      rw [Finset.sum_insert hi, map_add, AddMonoidHom.add_apply, ih, Finset.sum_insert hi]
  have hsumR :
      ∀ (φ : (R ⊗[K] V) →+ (R ⊗[K] V) →+ (R ⊗[K] V)) (s : Finset I)
        (z : R ⊗[K] V) (g : I → R ⊗[K] V),
        φ z (∑ j ∈ s, g j) = ∑ j ∈ s, φ z (g j) := by
    intro φ s z g
    refine Finset.induction_on s ?_ ?_
    · simp
    · intro j s hj ih
      rw [Finset.sum_insert hj, map_add, ih, Finset.sum_insert hj]
  have hdecomp (z : R ⊗[K] V) :
      z = ∑ i, (e.baseChange R).repr z i ⊗ₜ[K] e i := by
    conv_lhs => rw [← (e.baseChange R).sum_repr z]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Module.Basis.baseChange_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  refine ⟨hμexp, hνexp, ?_⟩
  ext z w
  rw [hdecomp z, hdecomp w, hsumL μ _ _ _, hsumL ν _ _ _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hsumR μ _ _ _, hsumR ν _ _ _]
  exact Finset.sum_congr rfl fun j _ => hpure _ _ i j
