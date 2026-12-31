module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import Mathlib.RingTheory.Filtration
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.Etale.Basic
public import TauCeti.RingTheory.Ideal.Maps
public import Hironaka.Resolution.Algebraic.Wlo05.ChainIdealCorners
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.luna_fundamental_lemma.graded_cofinality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.luna_fundamental_lemma.formal_quotients

public section

open scoped TensorProduct Pointwise

namespace HodgeAtoms

universe uA uB0 uB uA0

/-- Graded core of the elementary proof of Luna's fundamental lemma: for a graded formally
étale map `φ : A → B` inducing a bijection `A ⧸ I → B ⧸ J`, the canonical map
`ψ : A ⊗[A₀] B₀ → B` is bijective up to elements outside the prime `n` of `B₀`: every kernel
element is killed by some element outside `n`, and every element of `B` is hit after
multiplication by some element outside `n`. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.luna_fundamental_lemma.graded_core"]
theorem gradedTensor_torsion_bijective
    {A0 : Type uA0} {B0 : Type uB0} {A : Type uA} {B : Type uB}
    [CommRing A0] [CommRing B0] [CommRing A] [CommRing B]
    [Algebra A0 B0] [Algebra A0 A] [Algebra B0 B] [Algebra A B] [Algebra A0 B]
    [IsScalarTower A0 A B] [IsScalarTower A0 B0 B]
    [Algebra B0 (A ⊗[A0] B0)]
    [IsNoetherianRing A] [IsNoetherianRing B] [IsNoetherianRing B0]
    [Algebra.FormallyEtale A B]
    (𝒜 : ℤ → Submodule A0 A) [GradedRing 𝒜] [DirectSum.Decomposition 𝒜]
    (halg𝒜0 : ∀ r : A0, algebraMap A0 A r ∈ 𝒜 0)
    (h𝒜0 : ∀ x ∈ 𝒜 0, ∃ r : A0, algebraMap A0 A r = x)
    (𝒝 : ℤ → Submodule B0 B) [GradedRing 𝒝] [DirectSum.Decomposition 𝒝]
    (halg𝒝0 : ∀ r : B0, algebraMap B0 B r ∈ 𝒝 0)
    (h𝒝0 : ∀ x ∈ 𝒝 0, ∃ r : B0, algebraMap B0 B r = x)
    (φ : A →ₐ[A0] B) (hφmap : ∀ x : A, algebraMap A B x = φ x)
    (hφgrad : ∀ (d : ℤ), ∀ x ∈ 𝒜 d, φ x ∈ 𝒝 d)
    (ψ : (A ⊗[A0] B0) →ₐ[B0] B)
    (halgR : ∀ b : B0, algebraMap B0 (A ⊗[A0] B0) b = 1 ⊗ₜ[A0] b)
    (hψ : ∀ (a : A) (b : B0), ψ (a ⊗ₜ[A0] b) = algebraMap A B a * algebraMap B0 B b)
    (I : Ideal A) (J : Ideal B) (m : Ideal A0) (n : Ideal B0) [n.IsPrime]
    (hIhom : ∀ x ∈ I, ∀ d : ℤ, (DirectSum.decompose 𝒜 x d : A) ∈ I)
    (hJhom : ∀ x ∈ J, ∀ d : ℤ, (DirectSum.decompose 𝒝 x d : B) ∈ J)
    (hm : I.comap (algebraMap A0 A) = m) (hn : J.comap (algebraMap B0 B) = n)
    (hIJ : I ≤ J.comap (Algebra.ofId A B))
    (hbij : Function.Bijective
      (Ideal.quotientMapₐ (J^1) (Algebra.ofId A B)
        (Ideal.pow_le_comap_pow_of_le_comap (Algebra.ofId A B) hIJ 1)))
    (hfinA : ∀ k : ℕ, IsArtinianRing (A0 ⧸ m^k))
    (hfinB : ∀ k : ℕ, IsArtinianRing (B0 ⧸ n^k))
    (hB0inj : Function.Injective (algebraMap B0 B)) :
    (∀ x : A ⊗[A0] B0, ψ x = 0 → ∃ a ∉ n, a • x = 0) ∧
    (∀ y : B, ∃ a ∉ n, ∃ x : A ⊗[A0] B0, a • y = ψ x) := by
  classical
  -- Component helpers in `B`.
  have hproj_mem : ∀ (x : B) (d : ℤ), (DirectSum.decompose 𝒝 x d : B) ∈ 𝒝 d :=
    fun x d => (DirectSum.decompose 𝒝 x d).2
  have hproj_add : ∀ (x y : B) (d : ℤ),
      (DirectSum.decompose 𝒝 (x + y) d : B) =
        (DirectSum.decompose 𝒝 x d : B) + (DirectSum.decompose 𝒝 y d : B) := by
    intro x y d
    simp [map_add, DirectSum.add_apply]
  have hproj_sub : ∀ (x y : B) (d : ℤ),
      (DirectSum.decompose 𝒝 (x - y) d : B) =
        (DirectSum.decompose 𝒝 x d : B) - (DirectSum.decompose 𝒝 y d : B) := by
    intro x y d
    simp [map_sub, DirectSum.sub_apply]
  have hproj_zero : ∀ d : ℤ, (DirectSum.decompose 𝒝 (0 : B) d : B) = 0 := by
    intro d
    simp
  have hproj_sum : ∀ {ι : Type uB} (s : Finset ι) (f : ι → B) (d : ℤ),
      (DirectSum.decompose 𝒝 (∑ i ∈ s, f i) d : B) =
        ∑ i ∈ s, (DirectSum.decompose 𝒝 (f i) d : B) := by
    intro ι s f d
    induction s using Finset.induction with
    | empty => simp [hproj_zero]
    | insert a s ha ih => rw [Finset.sum_insert ha, hproj_add, ih, Finset.sum_insert ha]
  have hproj_sumZ : ∀ (s : Finset ℤ) (f : ℤ → B) (d : ℤ),
      (DirectSum.decompose 𝒝 (∑ i ∈ s, f i) d : B) =
        ∑ i ∈ s, (DirectSum.decompose 𝒝 (f i) d : B) := by
    intro s f d
    induction s using Finset.induction with
    | empty => simp [hproj_zero]
    | insert a s ha ih => rw [Finset.sum_insert ha, hproj_add, ih, Finset.sum_insert ha]
  have hproj_of_mem : ∀ {e : ℤ} {x : B}, x ∈ 𝒝 e → ∀ d : ℤ,
      (DirectSum.decompose 𝒝 x d : B) = if d = e then x else 0 := by
    intro e x hx d
    by_cases hd : d = e
    · subst hd
      rw [if_pos rfl, DirectSum.decompose_of_mem 𝒝 hx, DirectSum.of_eq_same]
    · have h0 : (DirectSum.of (fun i => ↥(𝒝 i)) e (⟨x, hx⟩ : 𝒝 e)) d = 0 :=
        DirectSum.of_eq_of_ne e d _ hd
      rw [if_neg hd, DirectSum.decompose_of_mem 𝒝 hx, h0]
      rfl
  have hdecomp : ∀ x : B, x = ∑ i ∈ (DirectSum.decompose 𝒝 x).support,
      (DirectSum.decompose 𝒝 x i : B) :=
    fun x => (DirectSum.sum_support_decompose 𝒝 x).symm
  have hproj_notMem : ∀ (x : B) {d : ℤ}, d ∉ (DirectSum.decompose 𝒝 x).support →
      (DirectSum.decompose 𝒝 x d : B) = 0 := by
    intro x d hd
    rw [DFinsupp.notMem_support_iff.mp hd]
    rfl
  have hmul_mem : ∀ {i j : ℤ} {x y : B}, x ∈ 𝒝 i → y ∈ 𝒝 j → x * y ∈ 𝒝 (i + j) :=
    fun hx hy => SetLike.GradedMul.mul_mem hx hy
  have hproj_mul_homog : ∀ (i : ℤ) (s : B), s ∈ 𝒝 i → ∀ (x : B) (d : ℤ),
      (DirectSum.decompose 𝒝 (s * x) d : B) =
        s * (DirectSum.decompose 𝒝 x (d - i) : B) := by
    intro i s hs x d
    have hx2 : s * x = ∑ j ∈ (DirectSum.decompose 𝒝 x).support,
        s * (DirectSum.decompose 𝒝 x j : B) := by
      conv_lhs => rw [hdecomp x]
      rw [Finset.mul_sum]
    rw [hx2, hproj_sumZ]
    have hterm : ∀ j : ℤ, (DirectSum.decompose 𝒝 (s * (DirectSum.decompose 𝒝 x j : B)) d : B) =
        if j = d - i then s * (DirectSum.decompose 𝒝 x j : B) else 0 := by
      intro j
      have hmem : s * (DirectSum.decompose 𝒝 x j : B) ∈ 𝒝 (i + j) :=
        hmul_mem hs (hproj_mem x j)
      rw [hproj_of_mem hmem d]
      by_cases h : j = d - i
      · have hd : d = i + j := by omega
        rw [if_pos hd, if_pos h]
      · have hd : d ≠ i + j := by omega
        rw [if_neg hd, if_neg h]
    rw [Finset.sum_congr rfl (fun j _ => hterm j), Finset.sum_ite_eq']
    by_cases hd : d - i ∈ (DirectSum.decompose 𝒝 x).support
    · rw [if_pos hd]
    · rw [if_neg hd, hproj_notMem x hd, mul_zero]
  have hproj_mul_homog_left : ∀ (s : B), s ∈ 𝒝 0 → ∀ (x : B) (d : ℤ),
      (DirectSum.decompose 𝒝 (s * x) d : B) = s * (DirectSum.decompose 𝒝 x d : B) := by
    intro s hs x d
    have h := hproj_mul_homog 0 s hs x d
    rwa [sub_zero] at h
  have hproj_mul_decomp : ∀ (u v : B) (d : ℤ),
      (DirectSum.decompose 𝒝 (u * v) d : B) =
        ∑ i ∈ (DirectSum.decompose 𝒝 u).support,
          (DirectSum.decompose 𝒝 u i : B) * (DirectSum.decompose 𝒝 v (d - i) : B) := by
    intro u v d
    have e : u * v = ∑ i ∈ (DirectSum.decompose 𝒝 u).support,
        (DirectSum.decompose 𝒝 u i : B) * v := by
      conv_lhs => rw [hdecomp u]
      rw [Finset.sum_mul]
    rw [e, hproj_sumZ]
    apply Finset.sum_congr rfl
    intro i _
    exact hproj_mul_homog i _ (hproj_mem u i) v d
  -- Component helpers in `A` (only what is used below).
  have hproj_mem𝒜 : ∀ (x : A) (d : ℤ), (DirectSum.decompose 𝒜 x d : A) ∈ 𝒜 d :=
    fun x d => (DirectSum.decompose 𝒜 x d).2
  have hdecomp𝒜 : ∀ x : A, x = ∑ i ∈ (DirectSum.decompose 𝒜 x).support,
      (DirectSum.decompose 𝒜 x i : A) :=
    fun x => (DirectSum.sum_support_decompose 𝒜 x).symm
  have hproj_notMem𝒜 : ∀ (x : A) {d : ℤ}, d ∉ (DirectSum.decompose 𝒜 x).support →
      (DirectSum.decompose 𝒜 x d : A) = 0 := by
    intro x d hd
    rw [DFinsupp.notMem_support_iff.mp hd]
    rfl
  -- The piece maps `ψd`.
  letI : ∀ d : ℤ, Module B0 (𝒜 d ⊗[A0] B0) := fun d =>
    { smul := fun b x => TensorProduct.map
        (LinearMap.id : (𝒜 d) →ₗ[A0] (𝒜 d)) (Algebra.lmul A0 B0 b) x
      one_smul := by
        intro x
        induction x using TensorProduct.induction_on with
        | zero =>
          show TensorProduct.map (LinearMap.id : (𝒜 d) →ₗ[A0] (𝒜 d))
            (Algebra.lmul A0 B0 (1 : B0)) (0 : 𝒜 d ⊗[A0] B0) = 0
          exact map_zero _
        | tmul a c =>
          show TensorProduct.map (LinearMap.id : (𝒜 d) →ₗ[A0] (𝒜 d))
            (Algebra.lmul A0 B0 (1 : B0)) (a ⊗ₜ[A0] c) = a ⊗ₜ[A0] c
          simp [TensorProduct.map_tmul]
        | add x y hx hy =>
          have hx' : TensorProduct.map (LinearMap.id : (𝒜 d) →ₗ[A0] (𝒜 d))
              (Algebra.lmul A0 B0 (1 : B0)) x = x := hx
          have hy' : TensorProduct.map (LinearMap.id : (𝒜 d) →ₗ[A0] (𝒜 d))
              (Algebra.lmul A0 B0 (1 : B0)) y = y := hy
          show TensorProduct.map (LinearMap.id : (𝒜 d) →ₗ[A0] (𝒜 d))
            (Algebra.lmul A0 B0 (1 : B0)) (x + y) = x + y
          rw [map_add, hx', hy']
      mul_smul := by
        intro b₁ b₂ x
        induction x using TensorProduct.induction_on with
        | zero =>
          show TensorProduct.map (LinearMap.id : (𝒜 d) →ₗ[A0] (𝒜 d))
            (Algebra.lmul A0 B0 (b₁ * b₂)) (0 : 𝒜 d ⊗[A0] B0) =
            TensorProduct.map (LinearMap.id : (𝒜 d) →ₗ[A0] (𝒜 d))
              (Algebra.lmul A0 B0 b₁)
              (TensorProduct.map (LinearMap.id : (𝒜 d) →ₗ[A0] (𝒜 d))
                (Algebra.lmul A0 B0 b₂) (0 : 𝒜 d ⊗[A0] B0))
          simp
        | tmul a c =>
          show TensorProduct.map (LinearMap.id : (𝒜 d) →ₗ[A0] (𝒜 d))
            (Algebra.lmul A0 B0 (b₁ * b₂)) (a ⊗ₜ[A0] c) =
            TensorProduct.map (LinearMap.id : (𝒜 d) →ₗ[A0] (𝒜 d))
              (Algebra.lmul A0 B0 b₁)
              (TensorProduct.map (LinearMap.id : (𝒜 d) →ₗ[A0] (𝒜 d))
                (Algebra.lmul A0 B0 b₂) (a ⊗ₜ[A0] c))
          simp [TensorProduct.map_tmul, mul_assoc]
        | add x y hx hy =>
          have hx' : TensorProduct.map (LinearMap.id : (𝒜 d) →ₗ[A0] (𝒜 d))
              (Algebra.lmul A0 B0 (b₁ * b₂)) x =
            TensorProduct.map (LinearMap.id : (𝒜 d) →ₗ[A0] (𝒜 d))
              (Algebra.lmul A0 B0 b₁)
              (TensorProduct.map (LinearMap.id : (𝒜 d) →ₗ[A0] (𝒜 d))
                (Algebra.lmul A0 B0 b₂) x) := hx
          have hy' : TensorProduct.map (LinearMap.id : (𝒜 d) →ₗ[A0] (𝒜 d))
              (Algebra.lmul A0 B0 (b₁ * b₂)) y =
            TensorProduct.map (LinearMap.id : (𝒜 d) →ₗ[A0] (𝒜 d))
              (Algebra.lmul A0 B0 b₁)
              (TensorProduct.map (LinearMap.id : (𝒜 d) →ₗ[A0] (𝒜 d))
                (Algebra.lmul A0 B0 b₂) y) := hy
          show TensorProduct.map (LinearMap.id : (𝒜 d) →ₗ[A0] (𝒜 d))
            (Algebra.lmul A0 B0 (b₁ * b₂)) (x + y) =
            TensorProduct.map (LinearMap.id : (𝒜 d) →ₗ[A0] (𝒜 d))
              (Algebra.lmul A0 B0 b₁)
              (TensorProduct.map (LinearMap.id : (𝒜 d) →ₗ[A0] (𝒜 d))
                (Algebra.lmul A0 B0 b₂) (x + y))
          rw [map_add, map_add, map_add, hx', hy']
      smul_add := by
        intro b x y
        show TensorProduct.map (LinearMap.id : (𝒜 d) →ₗ[A0] (𝒜 d))
          (Algebra.lmul A0 B0 b) (x + y) =
          TensorProduct.map (LinearMap.id : (𝒜 d) →ₗ[A0] (𝒜 d))
            (Algebra.lmul A0 B0 b) x +
          TensorProduct.map (LinearMap.id : (𝒜 d) →ₗ[A0] (𝒜 d))
            (Algebra.lmul A0 B0 b) y
        exact map_add _ _ _
      smul_zero := by
        intro b
        show TensorProduct.map (LinearMap.id : (𝒜 d) →ₗ[A0] (𝒜 d))
          (Algebra.lmul A0 B0 b) (0 : 𝒜 d ⊗[A0] B0) = 0
        exact map_zero _
      add_smul := by
        intro b₁ b₂ x
        induction x using TensorProduct.induction_on with
        | zero =>
          show TensorProduct.map (LinearMap.id : (𝒜 d) →ₗ[A0] (𝒜 d))
            (Algebra.lmul A0 B0 (b₁ + b₂)) (0 : 𝒜 d ⊗[A0] B0) =
            TensorProduct.map (LinearMap.id : (𝒜 d) →ₗ[A0] (𝒜 d))
              (Algebra.lmul A0 B0 b₁) (0 : 𝒜 d ⊗[A0] B0) +
            TensorProduct.map (LinearMap.id : (𝒜 d) →ₗ[A0] (𝒜 d))
              (Algebra.lmul A0 B0 b₂) (0 : 𝒜 d ⊗[A0] B0)
          simp
        | tmul a c =>
          show TensorProduct.map (LinearMap.id : (𝒜 d) →ₗ[A0] (𝒜 d))
            (Algebra.lmul A0 B0 (b₁ + b₂)) (a ⊗ₜ[A0] c) =
            TensorProduct.map (LinearMap.id : (𝒜 d) →ₗ[A0] (𝒜 d))
              (Algebra.lmul A0 B0 b₁) (a ⊗ₜ[A0] c) +
            TensorProduct.map (LinearMap.id : (𝒜 d) →ₗ[A0] (𝒜 d))
              (Algebra.lmul A0 B0 b₂) (a ⊗ₜ[A0] c)
          simp [TensorProduct.map_tmul, add_mul, TensorProduct.tmul_add]
        | add x y hx hy =>
          have hx' : TensorProduct.map (LinearMap.id : (𝒜 d) →ₗ[A0] (𝒜 d))
              (Algebra.lmul A0 B0 (b₁ + b₂)) x =
            TensorProduct.map (LinearMap.id : (𝒜 d) →ₗ[A0] (𝒜 d))
              (Algebra.lmul A0 B0 b₁) x +
            TensorProduct.map (LinearMap.id : (𝒜 d) →ₗ[A0] (𝒜 d))
              (Algebra.lmul A0 B0 b₂) x := hx
          have hy' : TensorProduct.map (LinearMap.id : (𝒜 d) →ₗ[A0] (𝒜 d))
              (Algebra.lmul A0 B0 (b₁ + b₂)) y =
            TensorProduct.map (LinearMap.id : (𝒜 d) →ₗ[A0] (𝒜 d))
              (Algebra.lmul A0 B0 b₁) y +
            TensorProduct.map (LinearMap.id : (𝒜 d) →ₗ[A0] (𝒜 d))
              (Algebra.lmul A0 B0 b₂) y := hy
          show TensorProduct.map (LinearMap.id : (𝒜 d) →ₗ[A0] (𝒜 d))
            (Algebra.lmul A0 B0 (b₁ + b₂)) (x + y) =
            TensorProduct.map (LinearMap.id : (𝒜 d) →ₗ[A0] (𝒜 d))
              (Algebra.lmul A0 B0 b₁) (x + y) +
            TensorProduct.map (LinearMap.id : (𝒜 d) →ₗ[A0] (𝒜 d))
              (Algebra.lmul A0 B0 b₂) (x + y)
          calc TensorProduct.map (LinearMap.id : (𝒜 d) →ₗ[A0] (𝒜 d))
                (Algebra.lmul A0 B0 (b₁ + b₂)) (x + y)
              = TensorProduct.map (LinearMap.id : (𝒜 d) →ₗ[A0] (𝒜 d))
                  (Algebra.lmul A0 B0 (b₁ + b₂)) x +
                TensorProduct.map (LinearMap.id : (𝒜 d) →ₗ[A0] (𝒜 d))
                  (Algebra.lmul A0 B0 (b₁ + b₂)) y := map_add _ _ _
            _ = (TensorProduct.map (LinearMap.id : (𝒜 d) →ₗ[A0] (𝒜 d))
                  (Algebra.lmul A0 B0 b₁) x +
                TensorProduct.map (LinearMap.id : (𝒜 d) →ₗ[A0] (𝒜 d))
                  (Algebra.lmul A0 B0 b₂) x) +
                (TensorProduct.map (LinearMap.id : (𝒜 d) →ₗ[A0] (𝒜 d))
                  (Algebra.lmul A0 B0 b₁) y +
                TensorProduct.map (LinearMap.id : (𝒜 d) →ₗ[A0] (𝒜 d))
                  (Algebra.lmul A0 B0 b₂) y) := by rw [hx', hy']
            _ = (TensorProduct.map (LinearMap.id : (𝒜 d) →ₗ[A0] (𝒜 d))
                  (Algebra.lmul A0 B0 b₁) x +
                TensorProduct.map (LinearMap.id : (𝒜 d) →ₗ[A0] (𝒜 d))
                  (Algebra.lmul A0 B0 b₁) y) +
                (TensorProduct.map (LinearMap.id : (𝒜 d) →ₗ[A0] (𝒜 d))
                  (Algebra.lmul A0 B0 b₂) x +
                TensorProduct.map (LinearMap.id : (𝒜 d) →ₗ[A0] (𝒜 d))
                  (Algebra.lmul A0 B0 b₂) y) := by rw [add_add_add_comm]
            _ = TensorProduct.map (LinearMap.id : (𝒜 d) →ₗ[A0] (𝒜 d))
                  (Algebra.lmul A0 B0 b₁) (x + y) +
                TensorProduct.map (LinearMap.id : (𝒜 d) →ₗ[A0] (𝒜 d))
                  (Algebra.lmul A0 B0 b₂) (x + y) := by rw [map_add, map_add]
      zero_smul := by
        intro x
        induction x using TensorProduct.induction_on with
        | zero =>
          show TensorProduct.map (LinearMap.id : (𝒜 d) →ₗ[A0] (𝒜 d))
            (Algebra.lmul A0 B0 (0 : B0)) (0 : 𝒜 d ⊗[A0] B0) = 0
          exact map_zero _
        | tmul a c =>
          show TensorProduct.map (LinearMap.id : (𝒜 d) →ₗ[A0] (𝒜 d))
            (Algebra.lmul A0 B0 (0 : B0)) (a ⊗ₜ[A0] c) = 0
          simp [TensorProduct.map_tmul]
        | add x y hx hy =>
          have hx' : TensorProduct.map (LinearMap.id : (𝒜 d) →ₗ[A0] (𝒜 d))
              (Algebra.lmul A0 B0 (0 : B0)) x = 0 := hx
          have hy' : TensorProduct.map (LinearMap.id : (𝒜 d) →ₗ[A0] (𝒜 d))
              (Algebra.lmul A0 B0 (0 : B0)) y = 0 := hy
          show TensorProduct.map (LinearMap.id : (𝒜 d) →ₗ[A0] (𝒜 d))
            (Algebra.lmul A0 B0 (0 : B0)) (x + y) = 0
          rw [map_add, hx', hy', add_zero] }
  let mapd : ∀ d : ℤ, (𝒜 d ⊗[A0] B0) →ₗ[B0] (A ⊗[A0] B0) := fun d =>
    { toFun := TensorProduct.map (𝒜 d).subtype LinearMap.id
      map_add' := map_add _
      map_smul' := by
        intro b x
        simp only [RingHom.id_apply]
        induction x using TensorProduct.induction_on with
        | zero => simp
        | tmul a c =>
          show TensorProduct.map (𝒜 d).subtype LinearMap.id
              (TensorProduct.map (LinearMap.id : (𝒜 d) →ₗ[A0] (𝒜 d))
                (Algebra.lmul A0 B0 b) (a ⊗ₜ[A0] c)) =
            b • TensorProduct.map (𝒜 d).subtype LinearMap.id (a ⊗ₜ[A0] c)
          rw [Algebra.smul_def, halgR]
          simp [TensorProduct.map_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_comm, mul_assoc]
        | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy, smul_add] }
  let ψdB : ∀ d : ℤ, (𝒜 d ⊗[A0] B0) →ₗ[B0] B := fun d => ψ.toLinearMap.comp (mapd d)
  have hψdB_tmul : ∀ (d : ℤ) (a : 𝒜 d) (b : B0),
      ψdB d (a ⊗ₜ[A0] b) = φ a.1 * algebraMap B0 B b := by
    intro d a b
    show ψ (a.1 ⊗ₜ[A0] b) = _
    rw [hψ, hφmap]
  let ψd : ∀ d : ℤ, (𝒜 d ⊗[A0] B0) →ₗ[B0] (𝒝 d) := fun d =>
    (ψdB d).codRestrict (𝒝 d) (by
      intro x
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul a b =>
        show ψdB d (a ⊗ₜ[A0] b) ∈ 𝒝 d
        rw [hψdB_tmul]
        simpa using hmul_mem (hφgrad d a.1 a.2) (halg𝒝0 b)
      | add x y hx hy => rw [map_add]; exact add_mem hx hy)
  have hψdcoe : ∀ (d : ℤ) (x : 𝒜 d ⊗[A0] B0),
      ((ψd d x : 𝒝 d) : B) =
        ψ (TensorProduct.map (𝒜 d).subtype LinearMap.id x) := by
    intro d x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => rfl
    | add x y hx hy =>
      have e1 : ((ψd d (x + y) : 𝒝 d) : B) =
          ((ψd d x : 𝒝 d) : B) + ((ψd d y : 𝒝 d) : B) := by simp [map_add]
      rw [e1, hx, hy]
      simp [map_add]
  have hψdtmul : ∀ (d : ℤ) (a : 𝒜 d) (b : B0),
      ((ψd d (a ⊗ₜ[A0] b) : 𝒝 d) : B) = φ a.1 * algebraMap B0 B b := by
    intro d a b
    rw [hψdcoe]
    show ψ (a.1 ⊗ₜ[A0] b) = φ a.1 * algebraMap B0 B b
    rw [hψ, hφmap]
  -- File 1 corollaries.
  have h1B := gradedPieceNoetherian_and_cofinal (𝒝 := 𝒝) halg𝒝0 h𝒝0 n J hJhom hn hfinB
  have h1A := gradedPieceNoetherian_and_cofinal (𝒝 := 𝒜) halg𝒜0 h𝒜0 m I hIhom hm hfinA
  have h1aB : ∀ d : ℤ, IsNoetherian B0 (𝒝 d) := h1B.1
  have h1bB : ∀ (k : ℕ) (d : ℤ), ∃ j : ℕ, ∀ x ∈ 𝒝 d, x ∈ J^j → x ∈ (n^k) • 𝒝 d := h1B.2
  have h1aA : ∀ d : ℤ, IsNoetherian A0 (𝒜 d) := h1A.1
  have h1bA : ∀ (k : ℕ) (d : ℤ), ∃ j : ℕ, ∀ x ∈ 𝒜 d, x ∈ I^j → x ∈ (m^k) • 𝒜 d := h1A.2
  -- File 2 corollaries.
  have hFile2surj : ∀ (j : ℕ) (b : B), ∃ a : A, φ a - b ∈ J^j := by
    intro j b
    obtain ⟨q, hq⟩ := (formallyEtale_quotient_pow_bijective (R := A0) I J hIJ hbij j).2
      (Ideal.Quotient.mk (J^j) b)
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
    refine ⟨a, ?_⟩
    have hmk : Ideal.Quotient.mk (J^j) (φ a) = Ideal.Quotient.mk (J^j) b := by
      have h := hq
      simp only [Ideal.quotient_map_mkₐ, Ideal.Quotient.mkₐ_eq_mk] at h
      rwa [← hφmap a]
    exact Ideal.Quotient.eq.mp hmk
  have hFile2inj : ∀ (j : ℕ) (a : A), φ a ∈ J^j → a ∈ I^j := by
    intro j a ha
    have hinj := (formallyEtale_quotient_pow_bijective (R := A0) I J hIJ hbij j).1
    have hmk : Ideal.Quotient.mk (I^j) a = 0 := by
      apply hinj
      simp only [Ideal.quotient_map_mkₐ, Ideal.Quotient.mkₐ_eq_mk, map_zero]
      show Ideal.Quotient.mk (J^j) (algebraMap A B a) = 0
      rw [hφmap a]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr ha
    exact Ideal.Quotient.eq_zero_iff_mem.mp hmk
  -- `φ` respects components.
  have hφproj : ∀ (a : A) (d : ℤ),
      (DirectSum.decompose 𝒝 (φ a) d : B) = φ (DirectSum.decompose 𝒜 a d : A) := by
    intro a d
    have e : φ a = ∑ i ∈ (DirectSum.decompose 𝒜 a).support,
        φ (DirectSum.decompose 𝒜 a i : A) := by
      conv_lhs => rw [hdecomp𝒜 a]
      rw [map_sum]
    rw [e, hproj_sumZ]
    have hterm : ∀ i : ℤ,
        (DirectSum.decompose 𝒝 (φ (DirectSum.decompose 𝒜 a i : A)) d : B) =
          if i = d then φ (DirectSum.decompose 𝒜 a i : A) else 0 := by
      intro i
      have hmem : φ (DirectSum.decompose 𝒜 a i : A) ∈ 𝒝 i :=
        hφgrad i _ (hproj_mem𝒜 a i)
      rw [hproj_of_mem hmem d]
      by_cases h : i = d
      · subst h; rw [if_pos rfl]
      · have hd : d ≠ i := fun hd => h hd.symm
        rw [if_neg hd, if_neg h]
    rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_ite_eq']
    by_cases hd : d ∈ (DirectSum.decompose 𝒜 a).support
    · rw [if_pos hd]
    · rw [if_neg hd, hproj_notMem𝒜 a hd, map_zero]
  -- Powers of `J` are homogeneous.
  have hJpowhom : ∀ (j : ℕ) (x : B), x ∈ J^j → ∀ d : ℤ,
      (DirectSum.decompose 𝒝 x d : B) ∈ J^j := by
    intro j
    induction j with
    | zero =>
      intro x _ d
      simp
    | succ j ih =>
      intro x hx d
      rw [pow_succ] at hx
      exact Submodule.mul_induction_on hx
        (fun u hu v hv => by
          rw [hproj_mul_decomp, pow_succ]
          apply sum_mem
          intro i _
          exact Ideal.mul_mem_mul (ih u hu i) (hJhom v hv _))
        (fun y z ihy ihz => by rw [hproj_add]; exact add_mem ihy ihz)
  -- Components of `(n^k).map (algebraMap B0 B)` land in `n^k • 𝒝 d`.
  have hKcomp : ∀ (k : ℕ) (x : B), x ∈ (n^k).map (algebraMap B0 B) → ∀ d : ℤ,
      (DirectSum.decompose 𝒝 x d : B) ∈ (n^k) • 𝒝 d := by
    intro k x hx d
    have hx' : x ∈ Submodule.span B ((algebraMap B0 B) '' ((n^k : Ideal B0) : Set B0)) := hx
    rw [Finsupp.mem_span_iff_linearCombination] at hx'
    obtain ⟨l, hl⟩ := hx'
    rw [← hl, Finsupp.linearCombination_apply]
    change (DirectSum.decompose 𝒝 (∑ i ∈ l.support, l i • (i : B)) d : B) ∈ (n^k) • 𝒝 d
    rw [hproj_sum]
    apply Submodule.sum_mem
    intro i _
    obtain ⟨t, ht, hit⟩ := i.2
    have hterm : (DirectSum.decompose 𝒝 (l i • (i : B)) d : B) =
        algebraMap B0 B t * (DirectSum.decompose 𝒝 (l i) d : B) := by
      rw [smul_eq_mul, ← hit, mul_comm, hproj_mul_homog_left _ (halg𝒝0 t)]
    rw [hterm, ← Algebra.smul_def]
    exact Submodule.smul_mem_smul ht (hproj_mem (l i) d)
  have hrep : ∀ (k : ℕ) (w : B), w ∈ 𝒝 0 → w ∈ (n^k).map (algebraMap B0 B) →
      ∃ t ∈ n^k, algebraMap B0 B t = w := by
    intro k w hw0 hwK
    have hw' : w ∈ Submodule.span B ((algebraMap B0 B) '' ((n^k : Ideal B0) : Set B0)) := hwK
    rw [Finsupp.mem_span_iff_linearCombination] at hw'
    obtain ⟨l, hl⟩ := hw'
    have htchoice : ∀ i : ((algebraMap B0 B) '' ((n^k : Ideal B0) : Set B0)),
        ∃ t ∈ n^k, algebraMap B0 B t = (i : B) := fun i => i.2
    let tfun : ((algebraMap B0 B) '' ((n^k : Ideal B0) : Set B0)) → B0 :=
      fun i => Classical.choose (htchoice i)
    have htspec : ∀ i, tfun i ∈ n^k ∧ algebraMap B0 B (tfun i) = (i : B) :=
      fun i => Classical.choose_spec (htchoice i)
    let sfun : ((algebraMap B0 B) '' ((n^k : Ideal B0) : Set B0)) → B0 :=
      fun i => Classical.choose (h𝒝0 _ (hproj_mem (l i) 0))
    have hsspec : ∀ i, algebraMap B0 B (sfun i) = (DirectSum.decompose 𝒝 (l i) 0 : B) :=
      fun i => Classical.choose_spec (h𝒝0 _ (hproj_mem (l i) 0))
    refine ⟨∑ i ∈ l.support, tfun i * sfun i,
      sum_mem (fun i _ => Ideal.mul_mem_right (sfun i) (n^k) (htspec i).1), ?_⟩
    rw [map_sum]
    have hprojw : (DirectSum.decompose 𝒝 w 0 : B) = w := by
      rw [hproj_of_mem hw0 0, if_pos rfl]
    rw [← hprojw, ← hl, Finsupp.linearCombination_apply]
    change _ = (DirectSum.decompose 𝒝 (∑ i ∈ l.support, l i • (i : B)) 0 : B)
    rw [hproj_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul, hsspec i, smul_eq_mul, ← (htspec i).2,
      mul_comm (l i) (algebraMap B0 B (tfun i)), hproj_mul_homog_left _ (halg𝒝0 _)]
  have hφ0le : m.map (algebraMap A0 B0) ≤ n := by
    rw [Ideal.map_le_iff_le_comap]
    intro s hs
    rw [Ideal.mem_comap, ← hn, Ideal.mem_comap]
    have hsI : algebraMap A0 A s ∈ I := by
      have h : s ∈ I.comap (algebraMap A0 A) := by rw [hm]; exact hs
      exact h
    have hJ : algebraMap A B (algebraMap A0 A s) ∈ J := hIJ hsI
    show algebraMap B0 B (algebraMap A0 B0 s) ∈ J
    rw [← IsScalarTower.algebraMap_apply A0 B0 B, IsScalarTower.algebraMap_apply A0 A B]
    exact hJ
  have h0surj : ∀ (k : ℕ) (b : B0), ∃ a0 : A0, b - algebraMap A0 B0 a0 ∈ n^k := by
    intro k b
    obtain ⟨j0, hj0⟩ := h1bB k 0
    obtain ⟨a, ha⟩ := hFile2surj j0 (algebraMap B0 B b)
    have hwJ : φ (DirectSum.decompose 𝒜 a 0 : A) - algebraMap B0 B b ∈ J^j0 := by
      have h1 : (DirectSum.decompose 𝒝 (φ a - algebraMap B0 B b) 0 : B) ∈ J^j0 :=
        hJpowhom j0 _ ha 0
      rw [hproj_sub, hφproj, hproj_of_mem (halg𝒝0 b) 0, if_pos rfl] at h1
      exact h1
    have hw𝒝 : φ (DirectSum.decompose 𝒜 a 0 : A) - algebraMap B0 B b ∈ 𝒝 0 :=
      Submodule.sub_mem _ (hφgrad 0 _ (hproj_mem𝒜 a 0)) (halg𝒝0 b)
    have hwsmul : φ (DirectSum.decompose 𝒜 a 0 : A) - algebraMap B0 B b ∈ (n^k) • 𝒝 0 :=
      hj0 _ hw𝒝 hwJ
    obtain ⟨a0, ha0⟩ := h𝒜0 _ (hproj_mem𝒜 a 0)
    have hφ0 : φ (DirectSum.decompose 𝒜 a 0 : A) = algebraMap B0 B (algebraMap A0 B0 a0) := by
      rw [← ha0, AlgHom.commutes φ a0, IsScalarTower.algebraMap_apply A0 B0 B a0]
    rw [hφ0] at hwsmul
    have hwK : algebraMap B0 B (algebraMap A0 B0 a0) - algebraMap B0 B b ∈
        (n^k).map (algebraMap B0 B) := by
      have hle : (n^k) • 𝒝 0 ≤ ((n^k).map (algebraMap B0 B)).restrictScalars B0 := by
        rw [Submodule.smul_le]
        intro t ht y _
        rw [Algebra.smul_def]
        show algebraMap B0 B t * y ∈ (n^k).map (algebraMap B0 B)
        exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem (algebraMap B0 B) ht)
      exact hle hwsmul
    have hw𝒝0 : algebraMap B0 B (algebraMap A0 B0 a0) - algebraMap B0 B b ∈ 𝒝 0 := by
      rw [← hφ0]; exact hw𝒝
    obtain ⟨t, ht, hteq⟩ := hrep k _ hw𝒝0 hwK
    refine ⟨a0, ?_⟩
    have hEq : algebraMap B0 B (b - algebraMap A0 B0 a0) = algebraMap B0 B (-t) := by
      rw [map_sub, map_neg, hteq]
      abel
    have hEq2 : b - algebraMap A0 B0 a0 = -t := hB0inj hEq
    rw [hEq2]; exact neg_mem ht
  -- Transfers between `n^k • 𝒝 d` in `B` and in the subtype `𝒝 d`.
  have htransfer : ∀ (k : ℕ) (d : ℤ) (z : 𝒝 d),
      z ∈ (n^k) • (⊤ : Submodule B0 (𝒝 d)) → ((z : B)) ∈ (n^k) • 𝒝 d := by
    intro k d z hz
    exact Submodule.smul_induction_on hz
      (fun t ht y _ => Submodule.smul_mem_smul ht y.2)
      (fun x y ihx ihy => add_mem ihx ihy)
  have hnsmul_le : ∀ d : ℤ, n • 𝒝 d ≤ 𝒝 d := by
    intro d
    rw [Submodule.smul_le]
    intro t _ y hy
    rw [Algebra.smul_def]
    simpa using hmul_mem (halg𝒝0 t) hy
  have htransfer2 : ∀ (d : ℤ) (z : B) (hz : z ∈ 𝒝 d), z ∈ n • 𝒝 d →
      (⟨z, hz⟩ : 𝒝 d) ∈ n • (⊤ : Submodule B0 (𝒝 d)) := by
    intro d z hz hze
    revert hz
    exact Submodule.smul_induction_on' hze
      (fun t ht y hy hz => by
        show t • (⟨y, hy⟩ : 𝒝 d) ∈ n • (⊤ : Submodule B0 (𝒝 d))
        exact Submodule.smul_mem_smul ht Submodule.mem_top)
      (fun x hx y hy ihx ihy hz => add_mem (ihx (hnsmul_le d hx)) (ihy (hnsmul_le d hy)))
  have hsmul_smul_le : ∀ {M : Type uB} [AddCommGroup M] [Module B0 M]
      (I J : Ideal B0) (S : Submodule B0 M), I • (J • S) ≤ (I * J) • S := by
    intro M _ _ I J S
    rw [Submodule.smul_le]
    intro r hr x hx
    exact Submodule.smul_induction_on hx
      (fun s hs y hy => by
        rw [← mul_smul]
        exact Submodule.smul_mem_smul (Ideal.mul_mem_mul hr hs) hy)
      (fun x y ihx ihy => by rw [smul_add]; exact add_mem ihx ihy)
  have hmul_mem𝒜 : ∀ {i j : ℤ} {x y : A}, x ∈ 𝒜 i → y ∈ 𝒜 j → x * y ∈ 𝒜 (i + j) :=
    fun hx hy => SetLike.GradedMul.mul_mem hx hy
  have hAsmul_le : ∀ (K : Ideal A0) (d : ℤ), K • 𝒜 d ≤ 𝒜 d := by
    intro K d
    rw [Submodule.smul_le]
    intro t _ y hy
    rw [Algebra.smul_def]
    simpa using hmul_mem𝒜 (halg𝒜0 t) hy
  have hmap_smul : ∀ (d : ℤ) (b : B0) (y : 𝒜 d ⊗[A0] B0),
      TensorProduct.map (𝒜 d).subtype LinearMap.id (b • y) =
        b • TensorProduct.map (𝒜 d).subtype LinearMap.id y := by
    intro d b y
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul a c =>
      show TensorProduct.map (𝒜 d).subtype LinearMap.id
          (TensorProduct.map (LinearMap.id : (𝒜 d) →ₗ[A0] (𝒜 d))
            (Algebra.lmul A0 B0 b) (a ⊗ₜ[A0] c)) =
        b • TensorProduct.map (𝒜 d).subtype LinearMap.id (a ⊗ₜ[A0] c)
      rw [Algebra.smul_def, halgR]
      simp [TensorProduct.map_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_comm, mul_assoc]
    | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy, smul_add]
  -- Piece injectivity, up to elements outside `n`.
  have hψd_inj : ∀ (d : ℤ) (x : 𝒜 d ⊗[A0] B0), ψd d x = 0 → ∃ a ∉ n, a • x = 0 := by
    intro d x hxker
    haveI : Module.Finite B0 (𝒜 d ⊗[A0] B0) := by
      haveI := h1aA d
      haveI : Module.Finite A0 (𝒜 d) := inferInstance
      obtain ⟨s, hs⟩ := (Module.Finite.fg_top (R := A0) (M := 𝒜 d))
      refine ⟨⟨s.image (fun a => a ⊗ₜ[A0] (1 : B0)), ?_⟩⟩
      rw [Submodule.eq_top_iff']
      have htmul : ∀ (a : 𝒜 d) (b : B0),
          a ⊗ₜ[A0] b ∈ Submodule.span B0 ((s.image (fun a => a ⊗ₜ[A0] (1 : B0)) : Finset _) : Set _) := by
        intro a b
        have ha : a ∈ Submodule.span A0 (↑s : Set (𝒜 d)) := by
          rw [hs]; exact Submodule.mem_top
        induction ha using Submodule.span_induction with
        | mem a ha =>
          have e : a ⊗ₜ[A0] b = b • (a ⊗ₜ[A0] (1 : B0)) := by
            show a ⊗ₜ[A0] b =
              TensorProduct.map (LinearMap.id : (𝒜 d) →ₗ[A0] (𝒜 d))
                (Algebra.lmul A0 B0 b) (a ⊗ₜ[A0] (1 : B0))
            simp [TensorProduct.map_tmul]
          rw [e]
          apply Submodule.smul_mem
          apply Submodule.subset_span
          exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨a, ha, rfl⟩)
        | zero => simp
        | add a₁ a₂ _ _ ih1 ih2 => rw [TensorProduct.add_tmul]; exact add_mem ih1 ih2
        | smul r a _ ih =>
          have e : (r • a) ⊗ₜ[A0] b = (algebraMap A0 B0 r) • (a ⊗ₜ[A0] b) := by
            show (r • a) ⊗ₜ[A0] b =
              TensorProduct.map (LinearMap.id : (𝒜 d) →ₗ[A0] (𝒜 d))
                (Algebra.lmul A0 B0 (algebraMap A0 B0 r)) (a ⊗ₜ[A0] b)
            rw [TensorProduct.smul_tmul]
            simp [TensorProduct.map_tmul, Algebra.smul_def, mul_comm, mul_assoc]
          rw [e]; exact Submodule.smul_mem _ _ ih
      intro x
      induction x using TensorProduct.induction_on with
      | zero => exact Submodule.zero_mem _
      | tmul a b => exact htmul a b
      | add x y hx hy => exact add_mem hx hy
    have hmem : ∀ k' : ℕ, x ∈ (n^k') • (⊤ : Submodule B0 (𝒜 d ⊗[A0] B0)) := by
      intro k'
      obtain ⟨k₁, hk₁⟩ := h1bA k' d
      set k := max k₁ k' with hkdef
      have hdecomp_x : ∃ (a : 𝒜 d) (w : 𝒜 d ⊗[A0] B0),
          w ∈ (n^k) • (⊤ : Submodule B0 (𝒜 d ⊗[A0] B0)) ∧ x = (a ⊗ₜ[A0] (1 : B0)) + w := by
        clear hxker
        induction x using TensorProduct.induction_on with
        | zero => exact ⟨0, 0, Submodule.zero_mem _, by simp⟩
        | tmul a₀ b₀ =>
          obtain ⟨c, hc⟩ := h0surj k b₀
          refine ⟨c • a₀, a₀ ⊗ₜ[A0] (b₀ - algebraMap A0 B0 c), ?_, ?_⟩
          · have e : a₀ ⊗ₜ[A0] (b₀ - algebraMap A0 B0 c) =
                (b₀ - algebraMap A0 B0 c) • (a₀ ⊗ₜ[A0] (1 : B0)) := by
              show a₀ ⊗ₜ[A0] (b₀ - algebraMap A0 B0 c) =
                TensorProduct.map (LinearMap.id : (𝒜 d) →ₗ[A0] (𝒜 d))
                  (Algebra.lmul A0 B0 (b₀ - algebraMap A0 B0 c)) (a₀ ⊗ₜ[A0] (1 : B0))
              simp [TensorProduct.map_tmul]
            rw [e]
            exact Submodule.smul_mem_smul hc Submodule.mem_top
          · calc a₀ ⊗ₜ[A0] b₀ = a₀ ⊗ₜ[A0] (algebraMap A0 B0 c + (b₀ - algebraMap A0 B0 c)) := by
                    rw [add_sub_cancel]
              _ = a₀ ⊗ₜ[A0] (algebraMap A0 B0 c) + a₀ ⊗ₜ[A0] (b₀ - algebraMap A0 B0 c) :=
                    TensorProduct.tmul_add _ _ _
              _ = (c • a₀) ⊗ₜ[A0] (1 : B0) + a₀ ⊗ₜ[A0] (b₀ - algebraMap A0 B0 c) := by
                    congr 1
                    rw [TensorProduct.smul_tmul]
                    congr 1
                    simp [Algebra.smul_def]
        | add x y hx hy =>
          obtain ⟨a₁, w₁, hw₁, hx1⟩ := hx
          obtain ⟨a₂, w₂, hw₂, hy1⟩ := hy
          exact ⟨a₁ + a₂, w₁ + w₂, add_mem hw₁ hw₂, by
            rw [hx1, hy1, TensorProduct.add_tmul]; abel⟩
      obtain ⟨a, w, hw, rfl⟩ := hdecomp_x
      have hφaJ : algebraMap A B a.1 ∈ J^k := by
        have h1 : ψd d (a ⊗ₜ[A0] (1 : B0)) = ψd d (-w) := by
          have h := hxker
          rw [map_add] at h
          exact (eq_neg_of_add_eq_zero_left h).trans (map_neg (ψd d) w).symm
        have e1 : ((ψd d (a ⊗ₜ[A0] (1 : B0)) : 𝒝 d) : B) = algebraMap A B a.1 := by
          simp [hψdtmul, hφmap]
        have hψdw : ((ψd d w : 𝒝 d) : B) ∈ J^k := by
          have hle1 : ψd d w ∈ (n^k) • (⊤ : Submodule B0 (𝒝 d)) := by
            have hle : (n^k) • (⊤ : Submodule B0 (𝒜 d ⊗[A0] B0)) ≤
                ((n^k) • (⊤ : Submodule B0 (𝒝 d))).comap (ψd d) := by
              rw [Submodule.smul_le]
              intro t ht z _
              show ψd d (t • z) ∈ (n^k) • (⊤ : Submodule B0 (𝒝 d))
              rw [map_smul]
              exact Submodule.smul_mem_smul ht Submodule.mem_top
            exact hle hw
          have hB : ((ψd d w : 𝒝 d) : B) ∈ (n^k) • 𝒝 d := htransfer k d _ hle1
          have hle2 : (n^k) • 𝒝 d ≤ (J^k).restrictScalars B0 := by
            rw [Submodule.smul_le]
            intro t ht y _
            rw [Algebra.smul_def]
            show algebraMap B0 B t * y ∈ J^k
            have hmap : (n^k).map (algebraMap B0 B) ≤ J^k := by
              rw [Ideal.map_pow]
              apply pow_le_pow_left'
              rw [Ideal.map_le_iff_le_comap, hn]
            exact Ideal.mul_mem_right _ _ (hmap (Ideal.mem_map_of_mem _ ht))
          exact hle2 hB
        have e2 : ((ψd d (-w) : 𝒝 d) : B) ∈ J^k := by
          have hneg : ((ψd d (-w) : 𝒝 d) : B) = -((ψd d w : 𝒝 d) : B) := by
            rw [map_neg (ψd d) w]
            rfl
          rw [hneg]; exact neg_mem hψdw
        rw [← e1, h1]; exact e2
      have haI : a.1 ∈ I^k := hFile2inj k a.1 (hφmap a.1 ▸ hφaJ)
      have ham : a.1 ∈ (m^k') • 𝒜 d :=
        hk₁ a.1 a.2 ((Ideal.pow_le_pow_right (le_max_left k₁ k')) haI)
      have ha1 : (a ⊗ₜ[A0] (1 : B0)) ∈ (n^k') • (⊤ : Submodule B0 (𝒜 d ⊗[A0] B0)) := by
        obtain ⟨a₁, ha₁⟩ := a
        refine Submodule.smul_induction_on'
          (p := fun z hz => ((⟨z, hAsmul_le _ _ hz⟩ : 𝒜 d) ⊗ₜ[A0] (1 : B0)) ∈
            (n^k') • (⊤ : Submodule B0 (𝒜 d ⊗[A0] B0))) ham ?_ ?_
        · intro t ht y hy
          show (t • (⟨y, hy⟩ : 𝒜 d)) ⊗ₜ[A0] (1 : B0) ∈
            (n^k') • (⊤ : Submodule B0 (𝒜 d ⊗[A0] B0))
          have e : (t • (⟨y, hy⟩ : 𝒜 d)) ⊗ₜ[A0] (1 : B0) =
              (algebraMap A0 B0 t) • ((⟨y, hy⟩ : 𝒜 d) ⊗ₜ[A0] (1 : B0)) := by
            show (t • (⟨y, hy⟩ : 𝒜 d)) ⊗ₜ[A0] (1 : B0) =
              TensorProduct.map (LinearMap.id : (𝒜 d) →ₗ[A0] (𝒜 d))
                (Algebra.lmul A0 B0 (algebraMap A0 B0 t)) ((⟨y, hy⟩ : 𝒜 d) ⊗ₜ[A0] (1 : B0))
            rw [TensorProduct.smul_tmul]
            simp [TensorProduct.map_tmul, Algebra.smul_def]
          rw [e]
          apply Submodule.smul_mem_smul _ Submodule.mem_top
          have hmap2 : (m^k').map (algebraMap A0 B0) ≤ n^k' := by
            rw [Ideal.map_pow]
            exact pow_le_pow_left' hφ0le _
          exact hmap2 (Ideal.mem_map_of_mem _ ht)
        · intro x hx y hy ihx ihy
          show ((⟨x, hAsmul_le _ _ hx⟩ : 𝒜 d) + ⟨y, hAsmul_le _ _ hy⟩) ⊗ₜ[A0] (1 : B0) ∈
            (n^k') • (⊤ : Submodule B0 (𝒜 d ⊗[A0] B0))
          rw [TensorProduct.add_tmul]
          exact add_mem ihx ihy
      have hwle : w ∈ (n^k') • (⊤ : Submodule B0 (𝒜 d ⊗[A0] B0)) := by
        have hle : (n^k) • (⊤ : Submodule B0 (𝒜 d ⊗[A0] B0)) ≤
            (n^k') • (⊤ : Submodule B0 (𝒜 d ⊗[A0] B0)) := by
          rw [Submodule.smul_le]
          intro t ht z _
          exact Submodule.smul_mem_smul ((Ideal.pow_le_pow_right (le_max_right k₁ k')) ht)
            Submodule.mem_top
        exact hle hw
      exact add_mem ha1 hwle
    have hmemInf : x ∈ ⨅ k', (n^k') • (⊤ : Submodule B0 (𝒜 d ⊗[A0] B0)) := by
      rw [Submodule.mem_iInf]; exact hmem
    obtain ⟨r, hr⟩ := (Ideal.mem_iInf_smul_pow_eq_bot_iff n x).mp hmemInf
    refine ⟨1 - (r : B0), ?_, ?_⟩
    · intro hmem1
      have h1 : (1 : B0) ∈ n := by
        have h := add_mem hmem1 r.2
        rwa [sub_add_cancel] at h
      exact (Ideal.IsPrime.ne_top (inferInstance : n.IsPrime))
        (Ideal.eq_top_of_isUnit_mem n h1 isUnit_one)
    · have h2 : (1 - (r : B0)) • x + (r : B0) • x = x := by
        rw [← add_smul, sub_add_cancel, one_smul]
      have hsm : (1 - (r : B0)) • x = x - (r : B0) • x := eq_sub_of_add_eq h2
      rw [hsm, hr, sub_self]
  -- Piece surjectivity, up to elements outside `n`.
  have hψd_surj : ∀ (d : ℤ) (y : 𝒝 d), ∃ a ∉ n, ∃ x : 𝒜 d ⊗[A0] B0, a • y = ψd d x := by
    intro d y
    set N : Submodule B0 (𝒝 d) := LinearMap.range (ψd d) with hNdef
    have hstep : ∀ z : 𝒝 d, z ∈ N ⊔ (n • (⊤ : Submodule B0 (𝒝 d))) := by
      intro z
      obtain ⟨j1, hj1⟩ := h1bB 1 d
      obtain ⟨a, ha⟩ := hFile2surj j1 (z : B)
      have hw𝒝 : φ (DirectSum.decompose 𝒜 a d : A) - (z : B) ∈ 𝒝 d :=
        Submodule.sub_mem _ (hφgrad d _ (hproj_mem𝒜 a d)) z.2
      have hwJ : φ (DirectSum.decompose 𝒜 a d : A) - (z : B) ∈ J^j1 := by
        have h1 : (DirectSum.decompose 𝒝 (φ a - (z : B)) d : B) ∈ J^j1 :=
          hJpowhom j1 _ ha d
        rw [hproj_sub, hφproj, hproj_of_mem z.2 d, if_pos rfl] at h1
        exact h1
      have hwsmul : φ (DirectSum.decompose 𝒜 a d : A) - (z : B) ∈ n • 𝒝 d := by
        have h := hj1 _ hw𝒝 hwJ
        rwa [pow_one] at h
      refine Submodule.mem_sup.mpr
        ⟨ψd d ((⟨DirectSum.decompose 𝒜 a d, hproj_mem𝒜 a d⟩ : 𝒜 d) ⊗ₜ[A0] (1 : B0)),
          ⟨_, rfl⟩,
          -(⟨φ (DirectSum.decompose 𝒜 a d : A) - (z : B), hw𝒝⟩ : 𝒝 d),
          neg_mem (htransfer2 d _ hw𝒝 hwsmul), ?_⟩
      apply Subtype.ext
      show ((ψd d ((⟨DirectSum.decompose 𝒜 a d, hproj_mem𝒜 a d⟩ : 𝒜 d) ⊗ₜ[A0] (1 : B0)) : 𝒝 d) : B) +
          ((-⟨φ (DirectSum.decompose 𝒜 a d : A) - (z : B), hw𝒝⟩ : 𝒝 d) : B) = (z : B)
      have e1 : ((ψd d ((⟨DirectSum.decompose 𝒜 a d, hproj_mem𝒜 a d⟩ : 𝒜 d) ⊗ₜ[A0] (1 : B0)) : 𝒝 d) : B) =
          φ (DirectSum.decompose 𝒜 a d : A) := by
        simp [hψdtmul]
      rw [e1]
      show φ (DirectSum.decompose 𝒜 a d : A) +
          (-(φ (DirectSum.decompose 𝒜 a d : A) - (z : B))) = (z : B)
      abel
    have hquot : ∀ (k : ℕ) (z : 𝒝 d), N.mkQ z ∈ (n^k) • (⊤ : Submodule B0 (𝒝 d ⧸ N)) := by
      intro k
      induction k with
      | zero =>
        intro z
        simp
      | succ k ih =>
        intro z
        obtain ⟨w, hwN, e, he, rfl⟩ := Submodule.mem_sup.mp (hstep z)
        have hmk : N.mkQ (w + e) = N.mkQ e := by
          rw [map_add]
          have hw0 : N.mkQ w = 0 := by
            have hmem : w ∈ LinearMap.ker N.mkQ := by
              rw [Submodule.ker_mkQ]; exact hwN
            exact hmem
          rw [hw0, zero_add]
        rw [hmk]
        refine Submodule.smul_induction_on he ?_ ?_
        · intro t ht u _
          rw [map_smul]
          have h2 := hsmul_smul_le n (n^k) (⊤ : Submodule B0 (𝒝 d ⧸ N))
            (Submodule.smul_mem_smul ht (ih u))
          rwa [← pow_succ'] at h2
        · intro x y ihx ihy
          rw [map_add]
          exact add_mem ihx ihy
    haveI := h1aB d
    haveI : Module.Finite B0 (𝒝 d) := inferInstance
    haveI : Module.Finite B0 (𝒝 d ⧸ N) := inferInstance
    have hmemInf : N.mkQ y ∈ ⨅ k, (n^k) • (⊤ : Submodule B0 (𝒝 d ⧸ N)) := by
      rw [Submodule.mem_iInf]; exact fun k => hquot k y
    obtain ⟨r, hr⟩ := (Ideal.mem_iInf_smul_pow_eq_bot_iff n (N.mkQ y)).mp hmemInf
    refine ⟨1 - (r : B0), ?_, ?_⟩
    · intro hmem1
      have h1 : (1 : B0) ∈ n := by
        have h := add_mem hmem1 r.2
        rwa [sub_add_cancel] at h
      exact (Ideal.IsPrime.ne_top (inferInstance : n.IsPrime))
        (Ideal.eq_top_of_isUnit_mem n h1 isUnit_one)
    · have h2 : (1 - (r : B0)) • N.mkQ y + (r : B0) • N.mkQ y = N.mkQ y := by
        rw [← add_smul, sub_add_cancel, one_smul]
      have hsm : (1 - (r : B0)) • N.mkQ y = N.mkQ y - (r : B0) • N.mkQ y :=
        eq_sub_of_add_eq h2
      have h0 : N.mkQ ((1 - (r : B0)) • y) = 0 := by
        rw [map_smul, hsm, hr, sub_self]
      have hmemN : (1 - (r : B0)) • y ∈ N := by
        have hmem : (1 - (r : B0)) • y ∈ LinearMap.ker N.mkQ := h0
        rwa [Submodule.ker_mkQ] at hmem
      obtain ⟨x, hx⟩ := hmemN
      exact ⟨x, hx.symm⟩
  -- Decomposition of tensors into homogeneous pieces.
  have htens_decomp : ∀ x : A ⊗[A0] B0, ∃ (s : Finset ℤ) (xs : ∀ d : ℤ, 𝒜 d ⊗[A0] B0),
      x = ∑ d ∈ s, TensorProduct.map (𝒜 d).subtype LinearMap.id (xs d) := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => exact ⟨∅, fun _ => 0, by simp⟩
    | tmul a b =>
      refine ⟨(DirectSum.decompose 𝒜 a).support,
        fun d => (⟨DirectSum.decompose 𝒜 a d, hproj_mem𝒜 a d⟩ : 𝒜 d) ⊗ₜ[A0] b, ?_⟩
      simp only [TensorProduct.map_tmul, Submodule.coe_subtype]
      conv_lhs => rw [hdecomp𝒜 a]
      exact TensorProduct.sum_tmul _ _ _
    | add x y hx hy =>
      obtain ⟨s₁, xs₁, hx1⟩ := hx
      obtain ⟨s₂, xs₂, hy1⟩ := hy
      refine ⟨s₁ ∪ s₂, fun d => (if d ∈ s₁ then xs₁ d else 0) + (if d ∈ s₂ then xs₂ d else 0), ?_⟩
      have e1 : ∀ d : ℤ, TensorProduct.map (𝒜 d).subtype LinearMap.id
          ((if d ∈ s₁ then xs₁ d else 0) + (if d ∈ s₂ then xs₂ d else 0)) =
          (if d ∈ s₁ then TensorProduct.map (𝒜 d).subtype LinearMap.id (xs₁ d) else 0) +
          (if d ∈ s₂ then TensorProduct.map (𝒜 d).subtype LinearMap.id (xs₂ d) else 0) := by
        intro d
        by_cases h1 : d ∈ s₁ <;> by_cases h2 : d ∈ s₂ <;> simp [h1, h2, map_add]
      rw [hx1, hy1, Finset.sum_congr rfl (fun d _ => e1 d), Finset.sum_add_distrib]
      congr 1
      · rw [← Finset.sum_subset Finset.subset_union_left (fun d _ hd => if_neg hd)]
        exact Finset.sum_congr rfl (fun d hd => by rw [if_pos hd])
      · rw [← Finset.sum_subset Finset.subset_union_right (fun d _ hd => if_neg hd)]
        exact Finset.sum_congr rfl (fun d hd => by rw [if_pos hd])
  refine ⟨fun x hxker => ?_, fun y => ?_⟩
  · obtain ⟨s, xs, hxdecomp⟩ := htens_decomp x
    have hpiece : ∀ e ∈ s, ψd e (xs e) = 0 := by
      intro e he
      apply Subtype.ext
      have hproj0 : (DirectSum.decompose 𝒝 (ψ x) e : B) = 0 := by
        rw [hxker]; exact hproj_zero e
      rw [hxdecomp, map_sum, hproj_sumZ] at hproj0
      have hterm : ∀ d ∈ s,
          (DirectSum.decompose 𝒝
            (ψ (TensorProduct.map (𝒜 d).subtype LinearMap.id (xs d))) e : B) =
            if d = e then ((ψd e (xs e) : 𝒝 e) : B) else 0 := by
        intro d _
        rw [← hψdcoe]
        by_cases h : d = e
        · subst h; rw [hproj_of_mem (ψd d (xs d)).2 d, if_pos rfl]
        · have hd : e ≠ d := fun hd => h hd.symm
          rw [hproj_of_mem (ψd d (xs d)).2 e, if_neg hd, if_neg h]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', if_pos he] at hproj0
      exact hproj0
    have hchoose : ∀ e ∈ s, ∃ a ∉ n, a • xs e = 0 :=
      fun e he => hψd_inj e (xs e) (hpiece e he)
    let afun : (e : ℤ) → e ∈ s → B0 := fun e he => Classical.choose (hchoose e he)
    have hafun : ∀ e (he : e ∈ s), afun e he ∉ n ∧ afun e he • xs e = 0 :=
      fun e he => Classical.choose_spec (hchoose e he)
    refine ⟨∏ e ∈ s, (if he : e ∈ s then afun e he else 1), ?_, ?_⟩
    · apply Hironaka.Resolution.prod_notMem_of_forall_notMem inferInstance
      intro e he
      rw [dif_pos he]
      exact (hafun e he).1
    · rw [hxdecomp, Finset.smul_sum]
      apply Finset.sum_eq_zero
      intro e he
      rw [← hmap_smul]
      obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun e => if he : e ∈ s then afun e he else 1) he
      rw [hc, mul_comm, mul_smul, dif_pos he, (hafun e he).2, smul_zero, map_zero]
  · set s := (DirectSum.decompose 𝒝 y).support with hsdef
    have hpiece : ∀ d ∈ s, ∃ a ∉ n, ∃ x : 𝒜 d ⊗[A0] B0,
        a • (⟨DirectSum.decompose 𝒝 y d, hproj_mem y d⟩ : 𝒝 d) = ψd d x :=
      fun d _ => hψd_surj d _
    choose afun hafun xfun hxfun using hpiece
    let cfun : (d : ℤ) → d ∈ s → B0 := fun d hd =>
      Classical.choose (Finset.dvd_prod_of_mem (fun e => if he : e ∈ s then afun e he else 1) hd)
    have hcspec : ∀ d (hd : d ∈ s),
        (∏ e ∈ s, (if he : e ∈ s then afun e he else 1)) =
          (if he : d ∈ s then afun d he else 1) * cfun d hd := by
      intro d hd
      exact Classical.choose_spec
        (Finset.dvd_prod_of_mem (fun e => if he : e ∈ s then afun e he else 1) hd)
    refine ⟨∏ e ∈ s, (if he : e ∈ s then afun e he else 1), ?_,
      ∑ d ∈ s, TensorProduct.map (𝒜 d).subtype LinearMap.id
        (if hd : d ∈ s then cfun d hd • xfun d hd else 0), ?_⟩
    · apply Hironaka.Resolution.prod_notMem_of_forall_notMem inferInstance
      intro e he
      rw [dif_pos he]
      exact hafun e he
    · rw [hdecomp y, Finset.smul_sum, map_sum]
      apply Finset.sum_congr rfl
      intro d hd
      rw [dif_pos hd, ← hψdcoe]
      have h1 : ((afun d hd) • (⟨DirectSum.decompose 𝒝 y d, hproj_mem y d⟩ : 𝒝 d) : B) =
          ((ψd d (xfun d hd) : 𝒝 d) : B) := congrArg Subtype.val (hxfun d hd)
      calc (∏ e ∈ s, (if he : e ∈ s then afun e he else 1)) •
              (DirectSum.decompose 𝒝 y d : B)
          = (cfun d hd) • ((afun d hd) • (DirectSum.decompose 𝒝 y d : B)) := by
            rw [hcspec d hd, dif_pos hd, mul_smul, smul_comm]
        _ = (cfun d hd) • ((ψd d (xfun d hd) : 𝒝 d) : B) := by rw [← h1]
        _ = ((ψd d ((cfun d hd) • xfun d hd) : 𝒝 d) : B) := by rw [map_smul]; rfl

end HodgeAtoms

