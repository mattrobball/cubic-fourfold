module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.Algebra.Algebra.Operations
public import Mathlib.RingTheory.Ideal.Defs
public import Mathlib.LinearAlgebra.Basis.Defs
public import TauCeti.LinearAlgebra.Graded.LinearMap

public section

open scoped BigOperators

namespace HodgeAtoms

/-- For a ring `A`, a finite index type `ι`, and a two-sided ideal `J`, an element of
`ι → A` lies in `J • ⊤` if and only if every coordinate lies in `J`. -/
theorem ideal_smul_top_pi_iff {A : Type*} [Ring A] {ι : Type*} [Fintype ι]
    (J : Ideal A) [J.IsTwoSided] (x : ι → A) :
    x ∈ J • (⊤ : Submodule A (ι → A)) ↔ ∀ i, x i ∈ J := by
  classical
  constructor
  · intro hx i
    refine Submodule.smul_induction_on hx ?_ ?_
    · intro r hr n _hn
      rw [Pi.smul_apply]
      change r * n i ∈ J
      exact Ideal.mul_mem_right (n i) J hr
    · intro x y hx hy
      exact J.add_mem hx hy
  · intro hx
    let b := Pi.basisFun A ι
    have hxsum : x = ∑ i : ι, x i • b i := by
      conv_lhs => rw [← b.sum_repr x]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Pi.basisFun_repr]
    rw [hxsum]
    refine Submodule.sum_mem (p := J • (⊤ : Submodule A (ι → A))) fun i _ => ?_
    exact Submodule.smul_mem_smul (hx i) Submodule.mem_top

/-- For a ring `A`, a finite index type `ι`, and a two-sided ideal `J`, an endomorphism
of `ι → A` carries every vector into `J • ⊤` if and only if all its matrix entries on the
standard basis lie in `J`. -/
theorem end_ideal_smul_top_pi_iff {A : Type*} [Ring A] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (J : Ideal A) [J.IsTwoSided]
    (f : Module.End A (ι → A)) :
    (∀ x, f x ∈ J • (⊤ : Submodule A (ι → A))) ↔
      ∀ i j, f (Pi.basisFun A ι j) i ∈ J := by
  constructor
  · intro h i j
    exact (ideal_smul_top_pi_iff J (f (Pi.basisFun A ι j))).mp (h (Pi.basisFun A ι j)) i
  · intro h x
    rw [ideal_smul_top_pi_iff J (f x)]
    intro i
    let b := Pi.basisFun A ι
    have hxsum : x = ∑ j : ι, x j • b j := by
      conv_lhs => rw [← b.sum_repr x]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Pi.basisFun_repr]
    rw [hxsum]
    -- the conclusion is a coordinate of a sum of endomorphism images
    rw [map_sum, Finset.sum_apply]
    refine Submodule.sum_mem (p := J) fun j _ => ?_
    rw [map_smul, Pi.smul_apply, smul_eq_mul]
    exact Ideal.mul_mem_left J (x j) (h i j)

/-- Extend a matrix-encoded endomorphism of `ι → A` along a ring homomorphism `σ : A →+* B`
to an endomorphism of `ι → B`. -/
noncomputable def matrixEndExtend {A B : Type*} [Ring A] [Ring B] (σ : A →+* B)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Module.End A (ι → A)) : Module.End B (ι → B) :=
  (Pi.basisFun B ι).constr ℕ (fun j i => σ (f (Pi.basisFun A ι j) i))

/-- The value of an extended matrix endomorphism on a standard basis vector is the
entrywise image of the original column. -/
theorem matrixEndExtend_basis_apply {A B : Type*} [Ring A] [Ring B] (σ : A →+* B)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Module.End A (ι → A)) (j : ι) :
    matrixEndExtend σ f (Pi.basisFun B ι j) =
      fun i => σ (f (Pi.basisFun A ι j) i) := by
  unfold matrixEndExtend
  rw [Module.Basis.constr_basis]

/-- The value of an extended matrix endomorphism on any vector, written with the standard
basis expansion of the input. -/
theorem matrixEndExtend_apply {A B : Type*} [Ring A] [Ring B] (σ : A →+* B)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Module.End A (ι → A)) (x : ι → B) :
    matrixEndExtend σ f x =
      fun i => ∑ j : ι, x j * σ (f (Pi.basisFun A ι j) i) := by
  unfold matrixEndExtend
  rw [Module.Basis.constr_apply_fintype]
  funext i
  simp [Pi.basisFun_equivFun, Pi.smul_apply, smul_eq_mul]

/-- Extending along the identity ring homomorphism leaves a matrix endomorphism unchanged. -/
theorem matrixEndExtend_id {A : Type*} [Ring A] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Module.End A (ι → A)) :
    matrixEndExtend (RingHom.id A) f = f := by
  refine (Pi.basisFun A ι).ext fun j => ?_
  funext i
  rw [matrixEndExtend_basis_apply]
  rfl

/-- Extending along two composable ring homomorphisms equals extending along their
composition. -/
theorem matrixEndExtend_comp {A B C : Type*} [Ring A] [Ring B] [Ring C]
    (σ : A →+* B) (τ : B →+* C) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Module.End A (ι → A)) :
    matrixEndExtend τ (matrixEndExtend σ f) = matrixEndExtend (τ.comp σ) f := by
  refine (Pi.basisFun C ι).ext fun j => ?_
  rw [matrixEndExtend_basis_apply (σ := τ) (f := matrixEndExtend σ f),
    matrixEndExtend_basis_apply (σ := σ) (f := f),
    matrixEndExtend_basis_apply (σ := τ.comp σ) (f := f)]
  funext i
  rfl

theorem matrixEndExtend_zero {A B : Type*} [Ring A] [Ring B] (σ : A →+* B)
    {ι : Type*} [Fintype ι] [DecidableEq ι] :
    matrixEndExtend σ (0 : Module.End A (ι → A)) = 0 := by
  refine (Pi.basisFun B ι).ext fun j => ?_
  funext i
  rw [matrixEndExtend_basis_apply]
  simp

theorem matrixEndExtend_add {A B : Type*} [Ring A] [Ring B] (σ : A →+* B)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f g : Module.End A (ι → A)) :
    matrixEndExtend σ (f + g) = matrixEndExtend σ f + matrixEndExtend σ g := by
  refine (Pi.basisFun B ι).ext fun j => ?_
  rw [matrixEndExtend_basis_apply, LinearMap.add_apply]
  change (fun i => σ ((f + g) (Pi.basisFun A ι j) i)) =
    matrixEndExtend σ f (Pi.basisFun B ι j) +
      matrixEndExtend σ g (Pi.basisFun B ι j)
  rw [matrixEndExtend_basis_apply, matrixEndExtend_basis_apply]
  funext i
  simp [LinearMap.add_apply, map_add, Pi.add_apply]

theorem matrixEndExtend_one {A B : Type*} [Ring A] [Ring B] (σ : A →+* B)
    {ι : Type*} [Fintype ι] [DecidableEq ι] :
    matrixEndExtend σ (1 : Module.End A (ι → A)) = 1 := by
  refine (Pi.basisFun B ι).ext fun j => ?_
  funext i
  rw [matrixEndExtend_basis_apply]
  simp [Module.End.one_apply, Pi.basisFun_apply, Pi.single_apply]

theorem matrixEndExtend_mul {A B : Type*} [Ring A] [Ring B] (σ : A →+* B)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f g : Module.End A (ι → A)) :
    matrixEndExtend σ (f * g) = matrixEndExtend σ f * matrixEndExtend σ g := by
  have hrepr : ∀ (h : Module.End A (ι → A)) (x : ι → A) (i : ι),
      h x i = ∑ k : ι, x k * h (Pi.basisFun A ι k) i := by
    intro h x i
    have hh := congrFun (matrixEndExtend_apply (σ := RingHom.id A) h x) i
    rw [matrixEndExtend_id] at hh
    exact hh
  refine (Pi.basisFun B ι).ext fun j => ?_
  funext i
  calc
    matrixEndExtend σ (f * g) (Pi.basisFun B ι j) i
        = σ ((f * g) (Pi.basisFun A ι j) i) := by
          rw [congrFun (matrixEndExtend_basis_apply σ (f * g) j) i]
    _ = σ (f (g (Pi.basisFun A ι j)) i) := by rw [Module.End.mul_apply]
    _ = σ (∑ k : ι, (g (Pi.basisFun A ι j)) k * f (Pi.basisFun A ι k) i) := by
          rw [hrepr f (g (Pi.basisFun A ι j)) i]
    _ = ∑ k : ι, σ ((g (Pi.basisFun A ι j)) k) *
          σ (f (Pi.basisFun A ι k) i) := by
          rw [map_sum]
          exact Finset.sum_congr rfl fun k _ => map_mul σ _ _
    _ = matrixEndExtend σ f (fun k => σ (g (Pi.basisFun A ι j) k)) i := by
          rw [congrFun (matrixEndExtend_apply (σ := σ) (f := f)
            (x := fun k => σ (g (Pi.basisFun A ι j) k))) i]
    _ = (matrixEndExtend σ f * matrixEndExtend σ g) (Pi.basisFun B ι j) i := by
          rw [Module.End.mul_apply, matrixEndExtend_basis_apply (σ := σ) (f := g)]

noncomputable def matrixEndExtendRingHom {A B : Type*} [Ring A] [Ring B] (σ : A →+* B)
    {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Module.End A (ι → A) →+* Module.End B (ι → B) where
  toFun := matrixEndExtend σ
  map_one' := matrixEndExtend_one σ
  map_mul' := matrixEndExtend_mul σ
  map_zero' := matrixEndExtend_zero σ
  map_add' := matrixEndExtend_add σ

/-- A matrix endomorphism of a free module over a ring is degree-preserving when all its
matrix entries map the degree of the source basis vector to the degree of the target
basis vector. -/
theorem isHomogeneous_of_matrix_entries {A : Type*} [Ring A]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Γ : Type*} [AddCommGroup Γ]
    (G : Γ → AddSubgroup A) (δ : ι → Γ)
    (hmul : ∀ ⦃u v : Γ⦄ ⦃a b : A⦄, a ∈ G u → b ∈ G v → a * b ∈ G (u + v))
    (grading : Γ → AddSubgroup (ι → A))
    (hgrading : ∀ (w : Γ) (x : ι → A),
      x ∈ grading w ↔ ∀ i, x i ∈ G (w - δ i))
    (f : Module.End A (ι → A))
    (hentries : ∀ i j, f (Pi.basisFun A ι j) i ∈ G (δ j - δ i)) :
    LinearMap.IsHomogeneous f grading grading 0 := by
  rw [LinearMap.isHomogeneous_def]
  intro p x hx
  rw [hgrading] at hx
  rw [hgrading]
  intro i
  have hxrepr : x = ∑ j : ι, x j • Pi.basisFun A ι j := by
    conv_lhs => rw [← (Pi.basisFun A ι).sum_repr x]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Pi.basisFun_repr]
  have hfx : f x i = ∑ j : ι, x j * f (Pi.basisFun A ι j) i := by
    conv_lhs => rw [hxrepr]
    rw [map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, Pi.smul_apply, smul_eq_mul]
  rw [hfx]
  have hgoal : (p + 0) - δ i = p - δ i := by simp
  rw [hgoal]
  refine AddSubgroup.sum_mem (G (p - δ i)) fun j _ => ?_
  have h1 := hx j
  have h2 := hentries i j
  have h := hmul h1 h2
  have heq : (p - δ j) + (δ j - δ i) = p - δ i := by abel
  rwa [heq] at h

end HodgeAtoms
