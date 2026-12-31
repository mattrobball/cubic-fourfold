module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.nat_bulk_generator
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_zero_restriction_public.coneBulkConstantTerm
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_tensor_coefficient

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.nat_bulk_generator.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_zero_restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_tensor_coefficient.api
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import Mathlib.RingTheory.TensorProduct.Basic
import TauCeti.LinearAlgebra.ExteriorAlgebra.AlgebraMapInv
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction
import TauCeti.RingTheory.MvPolynomial.Basic

public section

open scoped Classical TensorProduct

namespace HodgeAtoms

open BlowupCoefficientRings

local notation "EvenIdx[" d "]" => {a : {n : ℕ // 0 < n} // Even (d a)}
local notation "OddIdx[" d "]" => {a : {n : ℕ // 0 < n} // Odd (d a)}
local notation "BulkPoly[" d "]" =>
  (MvPolynomial EvenIdx[d] ℂ ⊗[ℂ] ExteriorAlgebra ℂ (OddIdx[d] →₀ ℂ))
local notation "Raw[" S ", " C ", " d "]" =>
  ((S ⊗[ℂ] AddMonoidAlgebra ℂ C) ⊗[ℂ] BulkPoly[d])

/-- Raw tensor step: a complex-linear map `D` on the raw cone-bulk tensor algebra which
satisfies the product rule relative to `coneBulkConstantTerm`, kills the scalar copy and
every curve monomial, and takes the value `1` on one odd bulk generator and `0` on the
others, is the singleton cone-tensor coefficient at that odd generator. No completion,
Laurent data, or operators. -/
theorem rawDerivation_oddSingletonBulkCoefficient
    {S : Type} [CommRing S] [Algebra ℂ S]
    {C : Type} [AddCommMonoid C]
    {d : {k : ℕ // 0 < k} → ℕ}
    (k : {k : ℕ // 0 < k}) (hk : Odd (d k))
    (D : Raw[S, C, d] →ₗ[ℂ] S)
    (hLeib : ∀ x y : Raw[S, C, d], D (x * y) =
      coneBulkConstantTerm ℂ S C d x * D y +
        D x * coneBulkConstantTerm ℂ S C d y)
    (hScalar : ∀ s : S, D (((s ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ]
        (1 : BulkPoly[d]))) = 0)
    (hCurve : ∀ c : C, D ((((1 : S) ⊗ₜ[ℂ] AddMonoidAlgebra.single c (1 : ℂ)) ⊗ₜ[ℂ]
        (1 : BulkPoly[d]))) = 0)
    (hBulk : ∀ l : {k : ℕ // 0 < k},
      D ((((1 : S) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ]
        natBulkGenerator ℂ d l)) = if k = l then (1 : S) else 0) :
    D = coneTensorCoefficient d (0 : C) (0, {⟨k, hk⟩}) := by
  classical
  let B : Module.Basis (Finset OddIdx[d]) ℂ (ExteriorAlgebra ℂ (OddIdx[d] →₀ ℂ)) :=
    (Finsupp.basisSingleOne (R := ℂ) (ι := OddIdx[d])).ExteriorAlgebra
  have hD1 : D (1 : Raw[S, C, d]) = 0 := by
    have hone : (((1 : S) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ] (1 : BulkPoly[d])) =
        1 := by
      simp [Algebra.TensorProduct.one_def]
    rw [← hone]
    exact hScalar 1
  have hDcurveGen : ∀ u : AddMonoidAlgebra ℂ C,
      D ((((1 : S) ⊗ₜ[ℂ] u) ⊗ₜ[ℂ] (1 : BulkPoly[d]))) = 0 := by
    intro u
    induction u using AddMonoidAlgebra.induction_on with
    | of c =>
      have hc : AddMonoidAlgebra.of ℂ C (Multiplicative.ofAdd c) =
          AddMonoidAlgebra.single c (1 : ℂ) :=
        AddMonoidAlgebra.of_apply (Multiplicative.ofAdd c)
      rw [hc]
      exact hCurve c
    | add u v hu hv =>
      simp only [TensorProduct.tmul_add, TensorProduct.add_tmul, map_add, hu, hv, add_zero]
    | smul r u hu =>
      simp only [TensorProduct.tmul_smul, TensorProduct.smul_tmul, map_smul, hu, smul_zero]
  have hctscalar : ∀ s : S, coneBulkConstantTerm ℂ S C d
      (((s ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ] (1 : BulkPoly[d]))) = s := by
    intro s
    rw [coneBulkConstantTerm_tmul]
    simp [Algebra.TensorProduct.one_def, Module.Basis.tensorProduct_repr_tmul_apply,
      MvPolynomial.basisMonomials_repr_apply, Module.Basis.exteriorAlgebra_repr_empty]
  have hctbulk : ∀ v : BulkPoly[d],
      coneBulkConstantTerm ℂ S C d
          ((((1 : S) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ] v)) =
        (((MvPolynomial.basisMonomials EvenIdx[d] ℂ).tensorProduct
          (Finsupp.basisSingleOne (R := ℂ) (ι := OddIdx[d])).ExteriorAlgebra).repr v
          (0, ∅)) • (1 : S) := by
    intro v
    rw [coneBulkConstantTerm_tmul]
    simp
  have hctext : ∀ w : ExteriorAlgebra ℂ (OddIdx[d] →₀ ℂ),
      coneBulkConstantTerm ℂ S C d
          ((((1 : S) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ]
            ((1 : MvPolynomial EvenIdx[d] ℂ) ⊗ₜ[ℂ] w))) =
        (ExteriorAlgebra.algebraMapInv w) • (1 : S) := by
    intro w
    rw [hctbulk, Module.Basis.tensorProduct_repr_tmul_apply,
      MvPolynomial.basisMonomials_repr_apply, Module.Basis.exteriorAlgebra_repr_empty]
    simp
  let emb : ExteriorAlgebra ℂ (OddIdx[d] →₀ ℂ) →ₗ[ℂ] Raw[S, C, d] :=
    (TensorProduct.mk ℂ (S ⊗[ℂ] AddMonoidAlgebra ℂ C) (BulkPoly[d])
        ((1 : S) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C))).comp
      (TensorProduct.mk ℂ (MvPolynomial EvenIdx[d] ℂ)
        (ExteriorAlgebra ℂ (OddIdx[d] →₀ ℂ)) (1 : MvPolynomial EvenIdx[d] ℂ))
  have hemb : ∀ w : ExteriorAlgebra ℂ (OddIdx[d] →₀ ℂ),
      emb w = ((((1 : S) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ]
        ((1 : MvPolynomial EvenIdx[d] ℂ) ⊗ₜ[ℂ] w))) := by
    intro w
    simp [emb]
  have hemb_mul : ∀ u v : ExteriorAlgebra ℂ (OddIdx[d] →₀ ℂ),
      emb (u * v) = emb u * emb v := by
    intro u v
    rw [hemb u, hemb v, hemb (u * v)]
    simp [Algebra.TensorProduct.tmul_mul_tmul]
  have hDpoly : ∀ a : MvPolynomial EvenIdx[d] ℂ,
      D ((((1 : S) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ]
        (a ⊗ₜ[ℂ] (1 : ExteriorAlgebra ℂ (OddIdx[d] →₀ ℂ))))) = 0 := by
    intro a
    induction a using MvPolynomial.induction_on with
    | C r =>
      have hraw : ((((1 : S) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ]
            ((MvPolynomial.C r) ⊗ₜ[ℂ] (1 : ExteriorAlgebra ℂ (OddIdx[d] →₀ ℂ))))) =
          r • (1 : Raw[S, C, d]) := by
        rw [MvPolynomial.C_eq_algebraMap, Algebra.algebraMap_eq_smul_one,
          TensorProduct.smul_tmul, TensorProduct.tmul_smul]
        simp [Algebra.TensorProduct.one_def]
      rw [hraw, map_smul, hD1, smul_zero]
    | add a b ha hb =>
      rw [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add, ha, hb, add_zero]
    | mul_X a l ha =>
      have hprod : ((((1 : S) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ]
            ((a * MvPolynomial.X l) ⊗ₜ[ℂ]
              (1 : ExteriorAlgebra ℂ (OddIdx[d] →₀ ℂ))))) =
          ((((1 : S) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ]
            (a ⊗ₜ[ℂ] (1 : ExteriorAlgebra ℂ (OddIdx[d] →₀ ℂ))))) *
          ((((1 : S) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ]
            ((MvPolynomial.X l) ⊗ₜ[ℂ]
              (1 : ExteriorAlgebra ℂ (OddIdx[d] →₀ ℂ))))) := by
        simp [Algebra.TensorProduct.tmul_mul_tmul]
      have hcta : coneBulkConstantTerm ℂ S C d
          ((((1 : S) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ]
            (a ⊗ₜ[ℂ] (1 : ExteriorAlgebra ℂ (OddIdx[d] →₀ ℂ))))) =
          (a.coeff 0) • (1 : S) := by
        rw [hctbulk]
        simp [Module.Basis.tensorProduct_repr_tmul_apply,
          MvPolynomial.basisMonomials_repr_apply, Module.Basis.exteriorAlgebra_repr_empty]
      have hctX : coneBulkConstantTerm ℂ S C d
          ((((1 : S) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ]
            ((MvPolynomial.X l) ⊗ₜ[ℂ]
              (1 : ExteriorAlgebra ℂ (OddIdx[d] →₀ ℂ))))) = 0 := by
        rw [hctbulk]
        simp [Module.Basis.tensorProduct_repr_tmul_apply,
          MvPolynomial.basisMonomials_repr_apply, Module.Basis.exteriorAlgebra_repr_empty,
          MvPolynomial.coeff_X, Finsupp.single_ne_zero.mpr one_ne_zero]
      have hDX : D ((((1 : S) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ]
            ((MvPolynomial.X l) ⊗ₜ[ℂ]
              (1 : ExteriorAlgebra ℂ (OddIdx[d] →₀ ℂ))))) = 0 := by
        have hne : k ≠ l.1 := by
          rintro rfl
          exact (Nat.not_even_iff_odd.mpr hk) l.2
        have h1 := hBulk l.1
        rw [natBulkGenerator_of_even ℂ d l.1 l.2] at h1
        simpa using h1.trans (if_neg hne)
      rw [hprod, hLeib, hcta, hctX, ha, hDX]
      simp
  have hDodd : ∀ w : ExteriorAlgebra ℂ (OddIdx[d] →₀ ℂ),
      D (emb w) = (B.repr w {⟨k, hk⟩}) • (1 : S) := by
    let Φ₁ : ExteriorAlgebra ℂ (OddIdx[d] →₀ ℂ) →ₗ[ℂ] S := D.comp emb
    let Φ₂ : ExteriorAlgebra ℂ (OddIdx[d] →₀ ℂ) →ₗ[ℂ] S :=
      (LinearMap.toSpanSingleton ℂ S (1 : S)).comp
        ((Finsupp.lapply ({⟨k, hk⟩} : Finset OddIdx[d])).comp B.repr.toLinearMap)
    have hDlist : ∀ (L : List (ExteriorAlgebra ℂ (OddIdx[d] →₀ ℂ))),
        2 ≤ L.length →
        (∀ x ∈ L, ExteriorAlgebra.algebraMapInv x = 0) →
        D (emb L.prod) = 0 := by
      intro L hL hkill
      match L with
      | [] => simp at hL
      | x :: xs =>
        match xs with
        | [] => simp at hL
        | y :: ys =>
          have hprod : (x :: y :: ys).prod = x * (y :: ys).prod := rfl
          rw [hprod, hemb_mul, hLeib]
          have hctx : coneBulkConstantTerm ℂ S C d (emb x) = 0 := by
            rw [hemb x, hctext, hkill x (by simp)]
            simp
          have hctrest : coneBulkConstantTerm ℂ S C d (emb (y :: ys).prod) = 0 := by
            have hinv : ExteriorAlgebra.algebraMapInv (y :: ys).prod = 0 := by
              rw [List.prod_cons, map_mul]
              have hy : ExteriorAlgebra.algebraMapInv y = 0 := hkill y (by simp)
              rw [hy, zero_mul]
            rw [hemb, hctext, hinv]
            simp
          rw [hctx, hctrest]
          simp
    have hrepr_self : ∀ t : Finset OddIdx[d],
        B.repr (B t) {⟨k, hk⟩} = if t = {⟨k, hk⟩} then (1 : ℂ) else 0 := by
      intro t
      rw [Module.Basis.repr_self, Finsupp.single_apply]
    have hΦ : Φ₁ = Φ₂ := by
      apply Module.Basis.ext B
      intro t
      change D (emb (B t)) = (B.repr (B t) {⟨k, hk⟩}) • (1 : S)
      by_cases ht0 : t = ∅
      · subst t
        have hrepr0 : B.repr (B ∅) {⟨k, hk⟩} = 0 := by
          rw [hrepr_self, if_neg (by simp)]
        rw [hrepr0, zero_smul]
        have hBempty : B ∅ = 1 := by
          rw [Module.Basis.exteriorAlgebra_eq_prod_map_sort]
          simp
        have hemb1 : emb (1 : ExteriorAlgebra ℂ (OddIdx[d] →₀ ℂ)) =
            (1 : Raw[S, C, d]) := by
          simp [emb, Algebra.TensorProduct.one_def]
        rw [hBempty, hemb1, hD1]
      · by_cases ht1 : t.card = 1
        · obtain ⟨l, rfl⟩ := Finset.card_eq_one.mp ht1
          have hbGen : B {l} = ExteriorAlgebra.ι ℂ (Finsupp.single l (1 : ℂ)) := by
            simp [B]
          have hrepr : B.repr (B {l}) {⟨k, hk⟩} =
              if ({l} : Finset OddIdx[d]) = {⟨k, hk⟩} then (1 : ℂ) else 0 :=
            hrepr_self {l}
          by_cases hl : l = ⟨k, hk⟩
          · subst hl
            rw [hrepr, if_pos rfl]
            rw [hbGen, hemb, ← natBulkGenerator_of_odd ℂ d k hk, hBulk k, if_pos rfl]
            simp
          · have hkl : k ≠ l.1 := by
              intro hkl
              exact hl (Subtype.ext hkl.symm)
            have hsetne : ({l} : Finset OddIdx[d]) ≠ {⟨k, hk⟩} := by
              intro hset
              exact hl (Finset.singleton_inj.mp hset)
            rw [hrepr, if_neg hsetne]
            rw [hbGen, hemb, ← natBulkGenerator_of_odd ℂ d l.1 l.2, hBulk l.1,
              if_neg hkl]
            simp
        · have hcard : 2 ≤ t.card := by
            have hpos : 0 < t.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr ht0)
            omega
          have hprodB : B t =
              ((t.sort.map (Finsupp.basisSingleOne (R := ℂ) (ι := OddIdx[d]))).map
                (ExteriorAlgebra.ι ℂ)).prod :=
            Module.Basis.exteriorAlgebra_eq_prod_map_sort
              (Finsupp.basisSingleOne (R := ℂ) (ι := OddIdx[d])) t
          have hlen : 2 ≤ ((t.sort.map (Finsupp.basisSingleOne (R := ℂ) (ι := OddIdx[d]))).map
              (ExteriorAlgebra.ι ℂ)).length := by
            simp only [List.length_map, Finset.length_sort]
            exact hcard
          have hkill : ∀ x ∈ ((t.sort.map (Finsupp.basisSingleOne (R := ℂ) (ι := OddIdx[d]))).map
              (ExteriorAlgebra.ι ℂ)), ExteriorAlgebra.algebraMapInv x = 0 := by
            intro x hx
            rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
            rcases List.mem_map.mp hy with ⟨l, hl, rfl⟩
            exact ExteriorAlgebra.algebraMapInv_ι _
          have hD0 : D (emb (B t)) = 0 := by
            rw [hprodB]
            exact hDlist _ hlen hkill
          have hsetne : t ≠ {⟨k, hk⟩} := by
            intro hset
            rw [hset] at hcard
            simp at hcard
          rw [hD0, hrepr_self, if_neg hsetne]
          simp
    intro w
    have h := DFunLike.congr_fun hΦ w
    have hr : (algebraMap ℂ S) (B.repr w {⟨k, hk⟩}) =
        (B.repr w {⟨k, hk⟩}) • (1 : S) := by
      rw [Algebra.algebraMap_eq_smul_one]
    simpa [Φ₁, Φ₂, Finsupp.lapply_apply, Algebra.algebraMap_eq_smul_one] using h
  have hDodd' : ∀ w : ExteriorAlgebra ℂ (OddIdx[d] →₀ ℂ),
      D ((((1 : S) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ]
        ((1 : MvPolynomial EvenIdx[d] ℂ) ⊗ₜ[ℂ] w))) =
        (B.repr w {⟨k, hk⟩}) • (1 : S) := by
    intro w
    rw [← hemb w]
    exact hDodd w
  have hDbulk : ∀ v : BulkPoly[d],
      D ((((1 : S) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ] v)) =
        (((MvPolynomial.basisMonomials EvenIdx[d] ℂ).tensorProduct
          (Finsupp.basisSingleOne (R := ℂ) (ι := OddIdx[d])).ExteriorAlgebra).repr v
          (0, {⟨k, hk⟩})) • (1 : S) := by
    intro v
    induction v using TensorProduct.inductionOn with
    | add x y hx hy =>
      rw [TensorProduct.tmul_add, map_add, hx, hy, map_add]
      simp [add_smul]
    | tmul a b =>
      have hprod : ((((1 : S) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ] (a ⊗ₜ[ℂ] b))) =
          ((((1 : S) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ]
            (a ⊗ₜ[ℂ] (1 : ExteriorAlgebra ℂ (OddIdx[d] →₀ ℂ))))) *
          ((((1 : S) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ]
            ((1 : MvPolynomial EvenIdx[d] ℂ) ⊗ₜ[ℂ] b))) := by
        simp [Algebra.TensorProduct.tmul_mul_tmul]
      have e1 : ((MvPolynomial.basisMonomials EvenIdx[d] ℂ).tensorProduct
          (Finsupp.basisSingleOne (R := ℂ) (ι := OddIdx[d])).ExteriorAlgebra).repr
            (a ⊗ₜ[ℂ] b) (0, {⟨k, hk⟩}) =
          ((Finsupp.basisSingleOne (R := ℂ) (ι := OddIdx[d])).ExteriorAlgebra).repr b
            {⟨k, hk⟩} * a.coeff 0 := by
        rw [Module.Basis.tensorProduct_repr_tmul_apply,
          MvPolynomial.basisMonomials_repr_apply, smul_eq_mul]
      have e2 : ((MvPolynomial.basisMonomials EvenIdx[d] ℂ).tensorProduct
          (Finsupp.basisSingleOne (R := ℂ) (ι := OddIdx[d])).ExteriorAlgebra).repr
            ((1 : MvPolynomial EvenIdx[d] ℂ) ⊗ₜ[ℂ] b) (0, ∅) =
          ((Finsupp.basisSingleOne (R := ℂ) (ι := OddIdx[d])).ExteriorAlgebra).repr b ∅ := by
        rw [Module.Basis.tensorProduct_repr_tmul_apply,
          MvPolynomial.basisMonomials_repr_apply]
        simp
      rw [hprod, hLeib, hDpoly a, hDodd' b, hctbulk, hctbulk, e2, e1]
      simp
      rw [smul_smul, mul_comm]
  have hRaw : ∀ p : Raw[S, C, d],
      coneTensorCoefficient d (0 : C) (0, {⟨k, hk⟩}) p = D p := by
    intro p
    induction p using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul y v =>
      induction y using TensorProduct.inductionOn with
      | add x y hx hy =>
        simp only [TensorProduct.add_tmul, map_add, hx, hy]
      | tmul s u =>
        have hprod : (((s ⊗ₜ[ℂ] u) ⊗ₜ[ℂ] v) : Raw[S, C, d]) =
            (((s ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ] (1 : BulkPoly[d]))) *
            (((((1 : S) ⊗ₜ[ℂ] u) ⊗ₜ[ℂ] (1 : BulkPoly[d]))) *
            ((((1 : S) ⊗ₜ[ℂ] (1 : AddMonoidAlgebra ℂ C)) ⊗ₜ[ℂ] v))) := by
          simp [Algebra.TensorProduct.tmul_mul_tmul]
        have hctcurve : coneBulkConstantTerm ℂ S C d
            ((((1 : S) ⊗ₜ[ℂ] u) ⊗ₜ[ℂ] (1 : BulkPoly[d]))) =
            (u.coeff 0) • (1 : S) := by
          rw [coneBulkConstantTerm_tmul]
          simp [Algebra.TensorProduct.one_def, Module.Basis.tensorProduct_repr_tmul_apply,
            MvPolynomial.basisMonomials_repr_apply, Module.Basis.exteriorAlgebra_repr_empty]
        rw [coneTensorCoefficient_tmul, hprod, hLeib, hLeib, hScalar s, hDcurveGen u,
          hctscalar s, hctcurve, hDbulk v]
        simp only [zero_mul, add_zero]
        simp [smul_smul, mul_comm]
  exact LinearMap.ext fun p => (hRaw p).symm

end HodgeAtoms
