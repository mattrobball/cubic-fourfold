module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Data.Complex.Basic

public noncomputable section

open scoped Matrix BigOperators

namespace HodgeAtoms

/-- Substituting a ring homomorphism into the standard-basis matrices of an
`R`-linear automorphism and of its inverse preserves both composition identities.

The product is the matrix-vector product: each matrix entry is multiplied on the
left of the next vector coordinate. A ring homomorphism preserves that order, and
`Matrix.mulVec_mulVec` reassociates the nested product by `dotProduct_assoc`
without swapping the factors. Commutativity is used only on `R`, where the
linear map is represented by `LinearMap.toMatrix'`. -/
theorem restrictedIsometrySubstitutedComposition
    {R S : Type*} [CommSemiring R] [Semiring S] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : R →+* S) (Ψ : (ι → R) ≃ₗ[R] ι → R) :
    (∀ x : ι → S,
      (fun i => ∑ k, σ (Ψ.symm (Pi.basisFun R ι k) i) *
          (∑ j, σ (Ψ (Pi.basisFun R ι j) k) * x j)) = x) ∧
    (∀ x : ι → S,
      (fun i => ∑ k, σ (Ψ (Pi.basisFun R ι k) i) *
          (∑ j, σ (Ψ.symm (Pi.basisFun R ι j) k) * x j)) = x) := by
  let M : Matrix ι ι R := LinearMap.toMatrix' Ψ.toLinearMap
  let N : Matrix ι ι R := LinearMap.toMatrix' Ψ.symm.toLinearMap
  have hM (j i : ι) : M i j = Ψ (Pi.basisFun R ι j) i := by
    unfold M
    rw [LinearMap.toMatrix'_apply, Pi.basisFun_apply]
    rfl
  have hN (k i : ι) : N i k = Ψ.symm (Pi.basisFun R ι k) i := by
    unfold N
    rw [LinearMap.toMatrix'_apply, Pi.basisFun_apply]
    rfl
  have hcompNM : Ψ.symm.toLinearMap.comp Ψ.toLinearMap = LinearMap.id := by
    ext v
    simp
  have hcompMN : Ψ.toLinearMap.comp Ψ.symm.toLinearMap = LinearMap.id := by
    ext v
    simp
  have hNM : N * M = 1 := by
    unfold M N
    rw [← LinearMap.toMatrix'_comp, hcompNM, LinearMap.toMatrix'_id]
  have hMN : M * N = 1 := by
    unfold M N
    rw [← LinearMap.toMatrix'_comp, hcompMN, LinearMap.toMatrix'_id]
  have hmapNM : N.map σ * M.map σ = 1 := by
    rw [← Matrix.map_mul, hNM]
    ext i j
    simp only [Matrix.map_apply, Matrix.one_apply]
    split_ifs
    · exact map_one σ
    · exact map_zero σ
  have hmapMN : M.map σ * N.map σ = 1 := by
    rw [← Matrix.map_mul, hMN]
    ext i j
    simp only [Matrix.map_apply, Matrix.one_apply]
    split_ifs
    · exact map_one σ
    · exact map_zero σ
  constructor
  · intro x
    ext i
    have hvec :
        (∑ k, σ (Ψ.symm (Pi.basisFun R ι k) i) *
            (∑ j, σ (Ψ (Pi.basisFun R ι j) k) * x j)) =
          ((N.map σ) *ᵥ ((M.map σ) *ᵥ x)) i := by
      rw [Matrix.mulVec_apply_eq_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← hN k i]
      have hcoeff : σ (N i k) = (N.map σ) i k := Matrix.map_apply.symm
      rw [hcoeff]
      rw [Matrix.mulVec_apply_eq_sum]
      refine congrArg (fun t => (N.map σ) i k * t) ?_
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← hM j k]
      exact congrArg (fun t => t * x j) Matrix.map_apply.symm
    rw [hvec, Matrix.mulVec_mulVec, hmapNM, Matrix.one_mulVec]
  · intro x
    ext i
    have hvec :
        (∑ k, σ (Ψ (Pi.basisFun R ι k) i) *
            (∑ j, σ (Ψ.symm (Pi.basisFun R ι j) k) * x j)) =
          ((M.map σ) *ᵥ ((N.map σ) *ᵥ x)) i := by
      rw [Matrix.mulVec_apply_eq_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← hM k i]
      have hcoeff : σ (M i k) = (M.map σ) i k := Matrix.map_apply.symm
      rw [hcoeff]
      rw [Matrix.mulVec_apply_eq_sum]
      refine congrArg (fun t => (M.map σ) i k * t) ?_
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← hN j k]
      exact congrArg (fun t => t * x j) Matrix.map_apply.symm
    rw [hvec, Matrix.mulVec_mulVec, hmapMN, Matrix.one_mulVec]

/-- Substituting a ring homomorphism into the standard-basis matrices of an
`R`-linear automorphism and of its inverse preserves both composition identities
when `R` is only a semiring, provided each matrix entry of `Ψ` commutes with
each matrix entry of `Ψ.symm`.

Left `R`-linearity expands the compositions on the standard basis with the
factors in the opposite order from matrix multiplication. The commute
hypothesis swaps those factors, so both matrix products are the identity.
`Matrix.map` and `Matrix.mulVec_mulVec` push that identity through `σ`
without moving the vector coordinates. -/
theorem restrictedIsometrySubstitutedCompositionOfCommute
    {R S : Type*} [Semiring R] [Semiring S] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : R →+* S) (Ψ : (ι → R) ≃ₗ[R] ι → R)
    (hcomm : ∀ i j k l : ι,
      Ψ (Pi.basisFun R ι j) i * Ψ.symm (Pi.basisFun R ι l) k =
        Ψ.symm (Pi.basisFun R ι l) k * Ψ (Pi.basisFun R ι j) i) :
    (∀ x : ι → S,
      (fun i => ∑ k, σ (Ψ.symm (Pi.basisFun R ι k) i) *
          (∑ j, σ (Ψ (Pi.basisFun R ι j) k) * x j)) = x) ∧
    (∀ x : ι → S,
      (fun i => ∑ k, σ (Ψ (Pi.basisFun R ι k) i) *
          (∑ j, σ (Ψ.symm (Pi.basisFun R ι j) k) * x j)) = x) := by
  let e : ι → (ι → R) := Pi.basisFun R ι
  let M : Matrix ι ι R := Matrix.of fun i j => Ψ (e j) i
  let N : Matrix ι ι R := Matrix.of fun i k => Ψ.symm (e k) i
  have hsingle (j : ι) (r : R) : Pi.single j r = r • Pi.single j (1 : R) := by
    ext t
    by_cases ht : t = j
    · subst ht
      rw [Pi.single_eq_same, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
    · rw [Pi.single_eq_of_ne ht, Pi.smul_apply, Pi.single_eq_of_ne ht, smul_eq_mul, mul_zero]
  have he (j : ι) : e j = Pi.single j (1 : R) := by
    unfold e
    rw [Pi.basisFun_apply]
  have hsum (f : ι → R) : ∑ j, f j • e j = f := by
    have hrewrite : ∑ j, f j • e j = ∑ j, Pi.single j (f j) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [he, ← hsingle]
    rw [hrewrite]
    exact Finset.univ_sum_single f
  have hcoord (a : ι → R) (v : ι → ι → R) (t : ι) :
      (∑ j, a j • v j) t = ∑ j, a j * v j t := by
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Pi.smul_apply, smul_eq_mul]
  have hbasis (j t : ι) : e j t = if t = j then (1 : R) else 0 := by
    rw [he, Pi.single_apply]
  have hlin (j t : ι) : ∑ i, Ψ (e j) i * Ψ.symm (e i) t = e j t := by
    have hpush : Ψ.symm (Ψ (e j)) = ∑ i, Ψ (e j) i • Ψ.symm (e i) := by
      have hdecomp : Ψ (e j) = ∑ i, Ψ (e j) i • e i := (hsum (Ψ (e j))).symm
      calc
        Ψ.symm (Ψ (e j)) = Ψ.symm (∑ i, Ψ (e j) i • e i) := by
          conv_lhs => rw [hdecomp]
        _ = ∑ i, Ψ.symm (Ψ (e j) i • e i) := by rw [map_sum]
        _ = ∑ i, Ψ (e j) i • Ψ.symm (e i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          exact Ψ.symm.map_smul (Ψ (e j) i) (e i)
    calc
      ∑ i, Ψ (e j) i * Ψ.symm (e i) t
          = (∑ i, Ψ (e j) i • Ψ.symm (e i)) t := (hcoord _ _ t).symm
      _ = Ψ.symm (Ψ (e j)) t := by rw [← hpush]
      _ = e j t := by rw [LinearEquiv.symm_apply_apply]
  have hlin' (j t : ι) : ∑ i, Ψ.symm (e j) i * Ψ (e i) t = e j t := by
    have hpush : Ψ (Ψ.symm (e j)) = ∑ i, Ψ.symm (e j) i • Ψ (e i) := by
      have hdecomp : Ψ.symm (e j) = ∑ i, Ψ.symm (e j) i • e i := (hsum (Ψ.symm (e j))).symm
      calc
        Ψ (Ψ.symm (e j)) = Ψ (∑ i, Ψ.symm (e j) i • e i) := by
          conv_lhs => rw [hdecomp]
        _ = ∑ i, Ψ (Ψ.symm (e j) i • e i) := by rw [map_sum]
        _ = ∑ i, Ψ.symm (e j) i • Ψ (e i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          exact Ψ.map_smul (Ψ.symm (e j) i) (e i)
    calc
      ∑ i, Ψ.symm (e j) i * Ψ (e i) t
          = (∑ i, Ψ.symm (e j) i • Ψ (e i)) t := (hcoord _ _ t).symm
      _ = Ψ (Ψ.symm (e j)) t := by rw [← hpush]
      _ = e j t := by rw [LinearEquiv.apply_symm_apply]
  have hNM : N * M = 1 := by
    ext t j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hswap : ∑ i, N t i * M i j = ∑ i, M i j * N t i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hMij : M i j = Ψ (e j) i := Matrix.of_apply ..
      have hNti : N t i = Ψ.symm (e i) t := Matrix.of_apply ..
      rw [hMij, hNti]
      exact (hcomm i j t i).symm
    rw [hswap]
    have h := hlin j t
    simp only [hbasis] at h
    exact h
  have hMN : M * N = 1 := by
    ext t j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hswap : ∑ i, M t i * N i j = ∑ i, N i j * M t i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hMti : M t i = Ψ (e i) t := Matrix.of_apply ..
      have hNij : N i j = Ψ.symm (e j) i := Matrix.of_apply ..
      rw [hMti, hNij]
      exact hcomm t i i j
    rw [hswap]
    have h := hlin' j t
    simp only [hbasis] at h
    exact h
  have hmapNM : N.map σ * M.map σ = 1 := by
    rw [← Matrix.map_mul, hNM]
    ext i j
    simp only [Matrix.map_apply, Matrix.one_apply]
    split_ifs
    · exact map_one σ
    · exact map_zero σ
  have hmapMN : M.map σ * N.map σ = 1 := by
    rw [← Matrix.map_mul, hMN]
    ext i j
    simp only [Matrix.map_apply, Matrix.one_apply]
    split_ifs
    · exact map_one σ
    · exact map_zero σ
  constructor
  · intro x
    ext i
    have hvec :
        (∑ k, σ (Ψ.symm (Pi.basisFun R ι k) i) *
            (∑ j, σ (Ψ (Pi.basisFun R ι j) k) * x j)) =
          ((N.map σ) *ᵥ ((M.map σ) *ᵥ x)) i := by
      rw [Matrix.mulVec_apply_eq_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hNk : σ (Ψ.symm (Pi.basisFun R ι k) i) = (N.map σ) i k := by
        unfold N e
        exact Matrix.map_apply.symm
      rw [hNk]
      rw [Matrix.mulVec_apply_eq_sum]
      refine congrArg (fun t => (N.map σ) i k * t) ?_
      refine Finset.sum_congr rfl fun j _ => ?_
      have hMj : σ (Ψ (Pi.basisFun R ι j) k) = (M.map σ) k j := by
        unfold M e
        exact Matrix.map_apply.symm
      exact congrArg (fun t => t * x j) hMj
    rw [hvec, Matrix.mulVec_mulVec, hmapNM, Matrix.one_mulVec]
  · intro x
    ext i
    have hvec :
        (∑ k, σ (Ψ (Pi.basisFun R ι k) i) *
            (∑ j, σ (Ψ.symm (Pi.basisFun R ι j) k) * x j)) =
          ((M.map σ) *ᵥ ((N.map σ) *ᵥ x)) i := by
      rw [Matrix.mulVec_apply_eq_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hMk : σ (Ψ (Pi.basisFun R ι k) i) = (M.map σ) i k := by
        unfold M e
        exact Matrix.map_apply.symm
      rw [hMk]
      rw [Matrix.mulVec_apply_eq_sum]
      refine congrArg (fun t => (M.map σ) i k * t) ?_
      refine Finset.sum_congr rfl fun j _ => ?_
      have hNj : σ (Ψ.symm (Pi.basisFun R ι j) k) = (N.map σ) k j := by
        unfold N e
        exact Matrix.map_apply.symm
      exact congrArg (fun t => t * x j) hNj
    rw [hvec, Matrix.mulVec_mulVec, hmapMN, Matrix.one_mulVec]

/-- Left-linear extension of a substituted inverse pair.

On a semiring that need not be commutative, a left-linear endomorphism of
`ι → R` acts by `Ψ(x) i = ∑ j, x j * Ψ(e j) i`, with the vector coordinate on
the left of the matrix entry. Substituting a ring homomorphism preserves this
order, and both compositions with the inverse remain the identity, with no
commutation hypothesis on the entries. -/
theorem restrictedIsometrySubstitutedCompositionLeft
    {R S : Type*} [Semiring R] [Semiring S] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : R →+* S) (Ψ : (ι → R) ≃ₗ[R] ι → R) :
    (∀ x : ι → S,
      (fun i => ∑ k, (∑ j, x j * σ (Ψ (Pi.basisFun R ι j) k)) *
          σ (Ψ.symm (Pi.basisFun R ι k) i)) = x) ∧
    (∀ x : ι → S,
      (fun i => ∑ k, (∑ j, x j * σ (Ψ.symm (Pi.basisFun R ι j) k)) *
          σ (Ψ (Pi.basisFun R ι k) i)) = x) := by
  let e : ι → (ι → R) := Pi.basisFun R ι
  have hsingle (j : ι) (r : R) : Pi.single j r = r • Pi.single j (1 : R) := by
    ext t
    by_cases ht : t = j
    · subst ht
      rw [Pi.single_eq_same, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
    · rw [Pi.single_eq_of_ne ht, Pi.smul_apply, Pi.single_eq_of_ne ht, smul_eq_mul, mul_zero]
  have he (j : ι) : e j = Pi.single j (1 : R) := by
    unfold e
    rw [Pi.basisFun_apply]
  have hsum (f : ι → R) : ∑ j, f j • e j = f := by
    have hrewrite : ∑ j, f j • e j = ∑ j, Pi.single j (f j) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [he, ← hsingle]
    rw [hrewrite]
    exact Finset.univ_sum_single f
  have hcoord (a : ι → R) (v : ι → ι → R) (t : ι) :
      (∑ j, a j • v j) t = ∑ j, a j * v j t := by
    rw [Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Pi.smul_apply, smul_eq_mul]
  have hbasis (j t : ι) : e j t = if t = j then (1 : R) else 0 := by
    rw [he, Pi.single_apply]
  have hlin (j t : ι) : ∑ k, Ψ (e j) k * Ψ.symm (e k) t = e j t := by
    have hdecomp : Ψ (e j) = ∑ k, Ψ (e j) k • e k := (hsum (Ψ (e j))).symm
    have hpush : Ψ.symm (Ψ (e j)) = ∑ k, Ψ (e j) k • Ψ.symm (e k) := by
      calc
        Ψ.symm (Ψ (e j)) = Ψ.symm (∑ k, Ψ (e j) k • e k) := by
          conv_lhs => rw [hdecomp]
        _ = ∑ k, Ψ.symm (Ψ (e j) k • e k) := by rw [map_sum]
        _ = ∑ k, Ψ (e j) k • Ψ.symm (e k) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          exact Ψ.symm.map_smul (Ψ (e j) k) (e k)
    calc
      ∑ k, Ψ (e j) k * Ψ.symm (e k) t
          = (∑ k, Ψ (e j) k • Ψ.symm (e k)) t := (hcoord _ _ t).symm
      _ = Ψ.symm (Ψ (e j)) t := by rw [← hpush]
      _ = e j t := by rw [LinearEquiv.symm_apply_apply]
  have hlin' (j t : ι) : ∑ k, Ψ.symm (e j) k * Ψ (e k) t = e j t := by
    have hdecomp : Ψ.symm (e j) = ∑ k, Ψ.symm (e j) k • e k := (hsum (Ψ.symm (e j))).symm
    have hpush : Ψ (Ψ.symm (e j)) = ∑ k, Ψ.symm (e j) k • Ψ (e k) := by
      calc
        Ψ (Ψ.symm (e j)) = Ψ (∑ k, Ψ.symm (e j) k • e k) := by
          conv_lhs => rw [hdecomp]
        _ = ∑ k, Ψ (Ψ.symm (e j) k • e k) := by rw [map_sum]
        _ = ∑ k, Ψ.symm (e j) k • Ψ (e k) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          exact Ψ.map_smul (Ψ.symm (e j) k) (e k)
    calc
      ∑ k, Ψ.symm (e j) k * Ψ (e k) t
          = (∑ k, Ψ.symm (e j) k • Ψ (e k)) t := (hcoord _ _ t).symm
      _ = Ψ (Ψ.symm (e j)) t := by rw [← hpush]
      _ = e j t := by rw [LinearEquiv.apply_symm_apply]
  have hdelta (j i : ι) :
      ∑ k, σ (Ψ (e j) k) * σ (Ψ.symm (e k) i) = if i = j then (1 : S) else 0 := by
    have hsummul :
        ∑ k, σ (Ψ (e j) k) * σ (Ψ.symm (e k) i) =
          σ (∑ k, Ψ (e j) k * Ψ.symm (e k) i) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => (map_mul σ _ _).symm
    rw [hsummul, hlin, hbasis, apply_ite σ, map_one σ, map_zero σ]
  have hdelta' (j i : ι) :
      ∑ k, σ (Ψ.symm (e j) k) * σ (Ψ (e k) i) = if i = j then (1 : S) else 0 := by
    have hsummul :
        ∑ k, σ (Ψ.symm (e j) k) * σ (Ψ (e k) i) =
          σ (∑ k, Ψ.symm (e j) k * Ψ (e k) i) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => (map_mul σ _ _).symm
    rw [hsummul, hlin', hbasis, apply_ite σ, map_one σ, map_zero σ]
  constructor
  · intro x
    ext i
    calc
      ∑ k, (∑ j, x j * σ (Ψ (e j) k)) * σ (Ψ.symm (e k) i)
          = ∑ k, ∑ j, (x j * σ (Ψ (e j) k)) * σ (Ψ.symm (e k) i) := by
            refine Finset.sum_congr rfl fun k _ => Finset.sum_mul _ _ _
      _ = ∑ j, ∑ k, (x j * σ (Ψ (e j) k)) * σ (Ψ.symm (e k) i) := Finset.sum_comm
      _ = ∑ j, ∑ k, x j * (σ (Ψ (e j) k) * σ (Ψ.symm (e k) i)) := by
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => mul_assoc _ _ _
      _ = ∑ j, x j * ∑ k, σ (Ψ (e j) k) * σ (Ψ.symm (e k) i) := by
            refine Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ j, x j * (if i = j then (1 : S) else 0) := by
            refine Finset.sum_congr rfl fun j _ => by rw [hdelta]
      _ = ∑ j, if i = j then x j else 0 := by
            refine Finset.sum_congr rfl fun j _ => ?_
            by_cases hji : i = j
            · subst hji
              simp
            · simp [hji]
      _ = x i := by
            rw [Finset.sum_ite_eq]
            simp
  · intro x
    ext i
    calc
      ∑ k, (∑ j, x j * σ (Ψ.symm (e j) k)) * σ (Ψ (e k) i)
          = ∑ k, ∑ j, (x j * σ (Ψ.symm (e j) k)) * σ (Ψ (e k) i) := by
            refine Finset.sum_congr rfl fun k _ => Finset.sum_mul _ _ _
      _ = ∑ j, ∑ k, (x j * σ (Ψ.symm (e j) k)) * σ (Ψ (e k) i) := Finset.sum_comm
      _ = ∑ j, ∑ k, x j * (σ (Ψ.symm (e j) k) * σ (Ψ (e k) i)) := by
            refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => mul_assoc _ _ _
      _ = ∑ j, x j * ∑ k, σ (Ψ.symm (e j) k) * σ (Ψ (e k) i) := by
            refine Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ j, x j * (if i = j then (1 : S) else 0) := by
            refine Finset.sum_congr rfl fun j _ => by rw [hdelta']
      _ = ∑ j, if i = j then x j else 0 := by
            refine Finset.sum_congr rfl fun j _ => ?_
            by_cases hji : i = j
            · subst hji
              simp
            · simp [hji]
      _ = x i := by
            rw [Finset.sum_ite_eq]
            simp

/-- Packaging: if `v` and an algebra homomorphism `σ` are given with any further
properties `Q v σ` and with the substituted matrix entries of `Ψ` and `Ψ.symm`
(in the basis `B`, which is the standard basis) lying in a set `S`, then both
substituted compositions also act as the identity. The properties `Q` are
carried through unchanged; the two composition clauses are
`restrictedIsometrySubstitutedComposition` transported along `B = Pi.basisFun R ι`. -/
theorem restrictedIsometryChild2FromChild1
    {R Rτ : Type*} [CommRing R] [CommRing Rτ] [Algebra ℂ R] [Algebra ℂ Rτ]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Set Rτ}
    (Ψ : (ι → R) ≃ₗ[R] (ι → R)) (B : Module.Basis ι R (ι → R)) (hB : B = Pi.basisFun R ι)
    {Q : (ι → {x : Rτ // x ∈ S}) → (R →ₐ[ℂ] Rτ) → Prop}
    (hpack : ∃ (v : ι → {x : Rτ // x ∈ S}) (σ : R →ₐ[ℂ] Rτ),
      Q v σ ∧ ∀ i j : ι, σ (Ψ (B j) i) ∈ S ∧ σ (Ψ.symm (B j) i) ∈ S) :
    ∃ (v : ι → {x : Rτ // x ∈ S}) (σ : R →ₐ[ℂ] Rτ),
      Q v σ ∧ (∀ i j : ι, σ (Ψ (B j) i) ∈ S ∧ σ (Ψ.symm (B j) i) ∈ S) ∧
      (∀ x : ι → Rτ, (fun i => ∑ k, σ (Ψ.symm (B k) i) * (∑ j, σ (Ψ (B j) k) * x j)) = x) ∧
      (∀ x : ι → Rτ, (fun i => ∑ k, σ (Ψ (B k) i) * (∑ j, σ (Ψ.symm (B j) k) * x j)) = x) := by
  obtain ⟨v, σ, hQ, hmem⟩ := hpack
  have hcomp := restrictedIsometrySubstitutedComposition σ.toRingHom Ψ
  refine ⟨v, σ, hQ, hmem, ?_, ?_⟩
  · rw [hB]
    exact hcomp.1
  · rw [hB]
    exact hcomp.2

/-- Assemble an existential package from a witness: given `v` and `σ`
satisfying six properties `P1`–`P6`, the membership clause for the
substituted entries of `Ψ` and `Ψ.symm` in the basis `B`, and two further
properties `C1`, `C2`, the same `v` and `σ` witness the conjunction of all
of these. Purely propositional packaging, with no ring hypotheses beyond
those needed to state the types. -/
theorem restrictedIsometryChild2AssembleGeneric
    {R Rτ : Type*} [Semiring R] [Semiring Rτ] [Algebra ℂ R] [Algebra ℂ Rτ]
    {K : Type*} {S : Set Rτ}
    {Ψ : (K → R) ≃ₗ[R] (K → R)} {B : Module.Basis K R (K → R)}
    {P1 P2 P3 P4 P5 P6 C1 C2 : (K → {x : Rτ // x ∈ S}) → (R →ₐ[ℂ] Rτ) → Prop}
    (v : K → {x : Rτ // x ∈ S}) (σ : R →ₐ[ℂ] Rτ)
    (h1 : P1 v σ) (h2 : P2 v σ) (h3 : P3 v σ) (h4 : P4 v σ) (h5 : P5 v σ) (h6 : P6 v σ)
    (h7 : ∀ i j : K, σ (Ψ (B j) i) ∈ S ∧ σ (Ψ.symm (B j) i) ∈ S)
    (hc1 : C1 v σ) (hc2 : C2 v σ) :
    ∃ (v' : K → {x : Rτ // x ∈ S}) (σ' : R →ₐ[ℂ] Rτ),
      P1 v' σ' ∧ P2 v' σ' ∧ P3 v' σ' ∧ P4 v' σ' ∧ P5 v' σ' ∧ P6 v' σ' ∧
        (∀ i j : K, σ' (Ψ (B j) i) ∈ S ∧ σ' (Ψ.symm (B j) i) ∈ S) ∧ C1 v' σ' ∧ C2 v' σ' :=
  ⟨v, σ, h1, h2, h3, h4, h5, h6, h7, hc1, hc2⟩

/-- Assemble the child1 package with both left-linear substituted composition
identities. Given `v` and `σ` satisfying six further properties `P1`–`P6` and
the membership clause for the substituted entries of `Ψ` and `Ψ.symm` in the
standard basis, the same `v` and `σ` also satisfy both composition identities
in the left-linear order, from
`restrictedIsometrySubstitutedCompositionLeft`. -/
theorem restrictedIsometryChild2AssembleLeft
    {R Rτ : Type*} [Semiring R] [Semiring Rτ] [Algebra ℂ R] [Algebra ℂ Rτ]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {S : Set Rτ}
    {Ψ : (ι → R) ≃ₗ[R] (ι → R)}
    {P1 P2 P3 P4 P5 P6 : (ι → {x : Rτ // x ∈ S}) → (R →ₐ[ℂ] Rτ) → Prop}
    (hpack : ∃ (v : ι → {x : Rτ // x ∈ S}) (σ : R →ₐ[ℂ] Rτ),
      P1 v σ ∧ P2 v σ ∧ P3 v σ ∧ P4 v σ ∧ P5 v σ ∧ P6 v σ ∧
        (∀ i j : ι, σ (Ψ (Pi.basisFun R ι j) i) ∈ S ∧
          σ (Ψ.symm (Pi.basisFun R ι j) i) ∈ S)) :
    ∃ (v : ι → {x : Rτ // x ∈ S}) (σ : R →ₐ[ℂ] Rτ),
      P1 v σ ∧ P2 v σ ∧ P3 v σ ∧ P4 v σ ∧ P5 v σ ∧ P6 v σ ∧
        (∀ i j : ι, σ (Ψ (Pi.basisFun R ι j) i) ∈ S ∧
          σ (Ψ.symm (Pi.basisFun R ι j) i) ∈ S) ∧
        (∀ x : ι → Rτ, (fun i => ∑ k, (∑ j, x j * σ (Ψ (Pi.basisFun R ι j) k)) *
          σ (Ψ.symm (Pi.basisFun R ι k) i)) = x) ∧
        (∀ x : ι → Rτ, (fun i => ∑ k, (∑ j, x j * σ (Ψ.symm (Pi.basisFun R ι j) k)) *
          σ (Ψ (Pi.basisFun R ι k) i)) = x) := by
  obtain ⟨v, σ, h1, h2, h3, h4, h5, h6, hmem⟩ := hpack
  have hcomp := restrictedIsometrySubstitutedCompositionLeft σ.toRingHom Ψ
  exact ⟨v, σ, h1, h2, h3, h4, h5, h6, hmem, hcomp.1, hcomp.2⟩

/-- Eliminate a twofold existential package into a constant conclusion. -/
theorem restrictedIsometryExistsElim {α β : Type*} {p : α → β → Prop} {q : Prop}
    (h : ∃ a b, p a b) (H : ∀ a b, p a b → q) : q := by
  obtain ⟨a, b, hab⟩ := h
  exact H a b hab

end HodgeAtoms
