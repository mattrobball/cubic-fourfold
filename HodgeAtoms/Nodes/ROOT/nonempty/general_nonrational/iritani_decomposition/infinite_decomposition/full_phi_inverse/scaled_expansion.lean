module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.e7a1281afbb0d1e7e51d724a
public import TauCeti.LinearAlgebra.Graded.LinearMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.full_phi_inverse.matrices
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.infinite_decomposition.full_phi_inverse.two_stage_expansion

public section

namespace HodgeAtoms

open HodgeAtoms.Nodes.Concepts.CompleteSeparatedFilteredGradedRing

set_option autoImplicit false

/-- The diagonal endomorphism with invertible entries `σ (S j)` is invertible, and its inverse has
the entries `σ (S j)⁻¹`. -/
theorem diagonal_constr_inverse {R B : Type*} [CommRing R] [Ring B] (σ : R →+* B)
    {κ : Type*} [Fintype κ] [DecidableEq κ] (S : κ → R) (hS : ∀ i, IsUnit (S i)) :
    IsUnit ((Pi.basisFun B κ).constr ℕ (fun j => σ (S j) • Pi.basisFun B κ j)) ∧
      Ring.inverse ((Pi.basisFun B κ).constr ℕ (fun j => σ (S j) • Pi.basisFun B κ j)) =
        (Pi.basisFun B κ).constr ℕ (fun j => σ (Ring.inverse (S j)) • Pi.basisFun B κ j) := by
  set f := (Pi.basisFun B κ).constr ℕ (fun j => σ (S j) • Pi.basisFun B κ j) with hf
  set g := (Pi.basisFun B κ).constr ℕ
    (fun j => σ (Ring.inverse (S j)) • Pi.basisFun B κ j) with hg
  have h1 : f * g = 1 := by
    refine (Pi.basisFun B κ).ext fun j => ?_
    rw [Module.End.mul_apply, hg, Module.Basis.constr_basis, map_smul, hf,
      Module.Basis.constr_basis, smul_smul, ← map_mul, Ring.inverse_mul_cancel _ (hS j), map_one,
      one_smul, Module.End.one_apply]
  have h2 : g * f = 1 := by
    refine (Pi.basisFun B κ).ext fun j => ?_
    rw [Module.End.mul_apply, hf, Module.Basis.constr_basis, map_smul, hg,
      Module.Basis.constr_basis, smul_smul, ← map_mul, Ring.mul_inverse_cancel _ (hS j), map_one,
      one_smul, Module.End.one_apply]
  have hu : IsUnit f := isUnit_iff_exists.2 ⟨g, h1, h2⟩
  refine ⟨hu, ?_⟩
  have h3 := congrArg (fun e => e * g) (Ring.inverse_mul_cancel f hu)
  rw [mul_assoc, h1, mul_one, one_mul] at h3
  exact h3

/-- The entries of a diagonal endomorphism applied to a vector. -/
theorem diagonal_constr_apply {R B : Type*} [CommRing R] [Ring B] (σ : R →+* B)
    {κ : Type*} [Fintype κ] [DecidableEq κ] (S : κ → R) (v : κ → B) (i : κ) :
    ((Pi.basisFun B κ).constr ℕ (fun j => σ (S j) • Pi.basisFun B κ j)) v i = v i * σ (S i) := by
  rw [Module.Basis.constr_apply_fintype, Finset.sum_apply, Finset.sum_eq_single i]
  · rw [Pi.smul_apply, Pi.smul_apply, Pi.basisFun_apply, Pi.single_eq_same, smul_eq_mul,
      smul_eq_mul, mul_one, Pi.basisFun_equivFun, LinearEquiv.refl_apply]
  · intro j _ hj
    rw [Pi.smul_apply, Pi.smul_apply, Pi.basisFun_apply, Pi.single_eq_of_ne hj.symm, smul_zero,
      smul_zero]
  · exact fun h => absurd (Finset.mem_univ i) h

/-- Let `Φ` be a degree preserving endomorphism of a finite free module over a completed filtered
graded ring `B` with reduction `π : B → R`, section `σ`, and let `S`, `T` be families of
invertible elements of `R`. Suppose that the reduction of `M = T⁻¹ Φ S` has the entries of
`L + e`, where `L` is an invertible degree preserving matrix over a completed filtered graded
subring `Rplus` of `R` and `e` has entries in the first ideal of `Rplus`. Then `Φ` and `M` are
invertible, and the inverses of the reduction and of `M` are the sums of the two geometric series
in the error matrices. -/
theorem scaled_two_stage_expansion {R B : Type*} [CommRing R] [Ring B] {Γ : Type*}
    [AddCommGroup Γ] [DecidableEq Γ] (Rplus : Subring R)
    (gA : Γ → Submodule ℤ Rplus) [GradedRing gA] (JA : ℕ → Ideal Rplus)
    (hA : completeSeparatedFilteredGradedRing Rplus gA JA) (hAtwo : ∀ p, (JA p).IsTwoSided)
    (gB : Γ → Submodule ℤ B) [GradedRing gB] (JB : ℕ → Ideal B)
    (hB : completeSeparatedFilteredGradedRing B gB JB) (hBtwo : ∀ p, (JB p).IsTwoSided)
    (σ : R →+* B) (π : B →+* R) (hπσ : ∀ x, π (σ x) = x) (hker : ∀ y, π y = 0 → y ∈ JB 1)
    (hσg : ∀ w (x : Rplus), x ∈ gA w → σ x.val ∈ gB w)
    (hπg : ∀ w (x : Rplus) y, y ∈ gB w → π y = x.val → x ∈ gA w)
    {κ : Type*} [Fintype κ] [DecidableEq κ] (sh shS shT : κ → Γ)
    (S T : κ → R) (hS : ∀ i, IsUnit (S i)) (hT : ∀ i, IsUnit (T i))
    (hSg : ∀ i, σ (S i) ∈ gB (sh i - shS i))
    (hTg : ∀ i, σ (Ring.inverse (T i)) ∈ gB (shT i - sh i))
    (Φ : Module.End B (κ → B))
    (hΦ : ∀ i j, Φ (Pi.basisFun B κ j) i ∈ gB (shS j - shT i))
    (L : Module.End Rplus (κ → Rplus)) (hLu : IsUnit L)
    (hL : ∀ i j, L (Pi.basisFun Rplus κ j) i ∈ gA (sh j - sh i))
    (e : κ → κ → Rplus) (he1 : ∀ i j, e i j ∈ JA 1)
    (he : ∀ i j, S j * π (Φ (Pi.basisFun B κ j) i) * Ring.inverse (T i) =
      (L (Pi.basisFun Rplus κ j) i).val + (e i j).val)
    (Sdiag Tdiag M : Module.End B (κ → B))
    (hSdiag : Sdiag = (Pi.basisFun B κ).constr ℕ (fun j => σ (S j) • Pi.basisFun B κ j))
    (hTdiag : Tdiag = (Pi.basisFun B κ).constr ℕ (fun j => σ (T j) • Pi.basisFun B κ j))
    (hMdef : M = Ring.inverse Tdiag * Φ * Sdiag) :
    IsUnit Φ ∧ (∀ i j, π (M (Pi.basisFun B κ j) i) =
        (L (Pi.basisFun Rplus κ j) i).val + (e i j).val) ∧
      ∀ M₀ : Module.End Rplus (κ → Rplus),
        (∀ i j, (M₀ (Pi.basisFun Rplus κ j) i).val = π (M (Pi.basisFun B κ j) i)) →
        IsUnit Sdiag ∧ IsUnit Tdiag ∧ IsUnit M₀ ∧ IsUnit M ∧
        (∀ i j, (M₀ - L) (Pi.basisFun Rplus κ j) i = e i j) ∧
        (∀ n i j, (Ring.inverse M₀ - ∑ k ∈ Finset.range n,
          (-(Ring.inverse L * (M₀ - L))) ^ k * Ring.inverse L) (Pi.basisFun Rplus κ j) i ∈ JA n) ∧
        (∀ i j, (M - matrixEndExtend (σ.comp Rplus.subtype) M₀) (Pi.basisFun B κ j) i ∈ JB 1) ∧
        (∀ n i j, (Ring.inverse M - ∑ k ∈ Finset.range n,
          (-(matrixEndExtend (σ.comp Rplus.subtype) (Ring.inverse M₀) *
            (M - matrixEndExtend (σ.comp Rplus.subtype) M₀))) ^ k *
              matrixEndExtend (σ.comp Rplus.subtype) (Ring.inverse M₀))
                (Pi.basisFun B κ j) i ∈ JB n) ∧
        Ring.inverse Φ = Sdiag * Ring.inverse M * Ring.inverse Tdiag := by
  obtain ⟨hSu, -⟩ := diagonal_constr_inverse σ S hS
  obtain ⟨hTu, hTinv⟩ := diagonal_constr_inverse σ T hT
  rw [← hSdiag] at hSu
  rw [← hTdiag] at hTu hTinv
  have hMe : ∀ i j, M (Pi.basisFun B κ j) i =
      σ (S j) * Φ (Pi.basisFun B κ j) i * σ (Ring.inverse (T i)) := by
    intro i j
    rw [hMdef, Module.End.mul_apply, Module.End.mul_apply, hSdiag, Module.Basis.constr_basis,
      map_smul, hTinv, diagonal_constr_apply, Pi.smul_apply, smul_eq_mul]
  have hMg : ∀ i j, M (Pi.basisFun B κ j) i ∈ gB (sh j - sh i) := by
    intro i j
    rw [hMe]
    have h := SetLike.GradedMul.mul_mem (A := gB)
      (SetLike.GradedMul.mul_mem (A := gB) (hSg j) (hΦ i j)) (hTg i)
    have hw : sh j - shS j + (shS j - shT i) + (shT i - sh i) = sh j - sh i := by abel
    rwa [hw] at h
  have hMπ : ∀ i j, π (M (Pi.basisFun B κ j) i) =
      (L (Pi.basisFun Rplus κ j) i).val + (e i j).val := by
    intro i j
    rw [hMe, map_mul, map_mul, hπσ, hπσ, he]
  have main : ∀ M₀ : Module.End Rplus (κ → Rplus),
      (∀ i j, (M₀ (Pi.basisFun Rplus κ j) i).val = π (M (Pi.basisFun B κ j) i)) →
        (∀ i j, (M₀ - L) (Pi.basisFun Rplus κ j) i = e i j) ∧
        (∀ i j, (M - matrixEndExtend (σ.comp Rplus.subtype) M₀) (Pi.basisFun B κ j) i ∈ JB 1) ∧
        IsUnit M₀ ∧ IsUnit M ∧
        (∀ n i j, (Ring.inverse M₀ - ∑ k ∈ Finset.range n,
          (-(Ring.inverse L * (M₀ - L))) ^ k * Ring.inverse L) (Pi.basisFun Rplus κ j) i ∈ JA n) ∧
        (∀ n i j, (Ring.inverse M - ∑ k ∈ Finset.range n,
          (-(matrixEndExtend (σ.comp Rplus.subtype) (Ring.inverse M₀) *
            (M - matrixEndExtend (σ.comp Rplus.subtype) M₀))) ^ k *
              matrixEndExtend (σ.comp Rplus.subtype) (Ring.inverse M₀))
                (Pi.basisFun B κ j) i ∈ JB n) := by
    intro M₀ hM₀
    have hE : ∀ i j, (M₀ - L) (Pi.basisFun Rplus κ j) i = e i j := by
      intro i j
      rw [LinearMap.sub_apply, Pi.sub_apply, sub_eq_iff_eq_add]
      refine Subtype.ext ?_
      rw [hM₀, hMπ, add_comm]
      rfl
    have hΔ : ∀ i j, (M - matrixEndExtend (σ.comp Rplus.subtype) M₀)
        (Pi.basisFun B κ j) i ∈ JB 1 := by
      intro i j
      refine hker _ ?_
      rw [LinearMap.sub_apply, Pi.sub_apply, map_sub, matrixEndExtend_basis_apply, sub_eq_zero]
      change _ = π (σ (M₀ (Pi.basisFun Rplus κ j) i).val)
      rw [hπσ, hM₀]
    have hEg : ∀ i j, (M₀ - L) (Pi.basisFun Rplus κ j) i ∈ gA (sh j - sh i) := by
      intro i j
      rw [LinearMap.sub_apply, Pi.sub_apply]
      exact sub_mem (hπg _ _ _ (hMg i j) (hM₀ i j).symm) (hL i j)
    have hLE : L + (M₀ - L) = M₀ := add_sub_cancel L M₀
    have h := two_stage_expansion gA JA hA hAtwo gB JB hB hBtwo (σ.comp Rplus.subtype)
      (fun w x hx => hσg w x hx) sh L (M₀ - L) hLu hL hEg
      (fun i j => by rw [hE]; exact he1 i j) M hMg (by rw [hLE]; exact hΔ)
    rw [hLE] at h
    exact ⟨hE, hΔ, h.1, h.2.1, h.2.2.1, h.2.2.2⟩
  have hΦM : Φ = Tdiag * M * Ring.inverse Sdiag := by
    rw [hMdef, mul_assoc (Ring.inverse Tdiag), ← mul_assoc, ← mul_assoc,
      Ring.mul_inverse_cancel _ hTu, one_mul, mul_assoc, Ring.mul_inverse_cancel _ hSu, mul_one]
  obtain ⟨M₁, hM₁⟩ : ∃ M₁ : Module.End Rplus (κ → Rplus),
      ∀ i j, (M₁ (Pi.basisFun Rplus κ j) i).val = π (M (Pi.basisFun B κ j) i) := by
    refine ⟨(Pi.basisFun Rplus κ).constr ℕ
      (fun j i => L (Pi.basisFun Rplus κ j) i + e i j), fun i j => ?_⟩
    rw [Module.Basis.constr_basis, hMπ]
    rfl
  have hMu : IsUnit M := (main M₁ hM₁).2.2.2.1
  have hSiu : IsUnit (Ring.inverse Sdiag) := hSu.ringInverse
  have hΦu : IsUnit Φ := by
    rw [hΦM]
    exact (hTu.mul hMu).mul hSiu
  refine ⟨hΦu, hMπ, fun M₀ hM₀ => ?_⟩
  obtain ⟨hE, hΔ, hu0, hu, hs1, hs2⟩ := main M₀ hM₀
  refine ⟨hSu, hTu, hu0, hu, hE, hs1, hΔ, hs2, ?_⟩
  have h1 : Φ * (Sdiag * Ring.inverse M * Ring.inverse Tdiag) = 1 := by
    rw [hΦM, ← mul_assoc, ← mul_assoc, mul_assoc (Tdiag * M), Ring.inverse_mul_cancel _ hSu,
      mul_one, mul_assoc Tdiag, Ring.mul_inverse_cancel _ hu, mul_one,
      Ring.mul_inverse_cancel _ hTu]
  have h2 := congrArg (fun f => Ring.inverse Φ * f) h1
  beta_reduce at h2
  rw [← mul_assoc, Ring.inverse_mul_cancel _ hΦu, one_mul, mul_one] at h2
  exact h2.symm

end HodgeAtoms
