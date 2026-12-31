module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_free_substitution
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.cone_bulk_substitution_public.bulkLinearSubstitution
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.cone_bulk_substitution.api.bulk_linear_substitution_apply_of_mem
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.cone_bulk_substitution.api.bulk_linear_substitution_apply_of_not_mem
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.nat_bulk_generator.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.admissible_substitution.target_completion_public.bulkSuperParityEquiv
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.Order.Antidiag.Finsupp
import Mathlib.Data.Finset.Sort
public import TauCeti.RingTheory.MvPolynomial.Basic
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction
import Mathlib.Tactic

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.bulk_linear_tensor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.bulk_linear_even
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.bulk_linear_odd

public section

open scoped TensorProduct
open HodgeAtoms

namespace HodgeAtoms

local notation "Pos" => {n : ℕ // 0 < n}
local notation "EvenIdx[" d "]" => {a : {n : ℕ // 0 < n} // Even (d a)}
local notation "OddIdx[" d "]" => {a : {n : ℕ // 0 < n} // Odd (d a)}
local notation "BulkIdx[" d "]" => (EvenIdx[d] →₀ ℕ) × Finset OddIdx[d]
local notation "Bulk[" d "]" => NatBulkSuperPolynomialAlgebra ℂ d

/-- The coefficient at a fixed bulk monomial after a finite linear substitution of bulk
coordinates is a finite linear combination of coefficient functionals of the input. -/
theorem bulkLinearSubstitution_coeff_finite {d : Pos → ℕ} {L : ℕ}
    (j : Fin (L + 1) → Pos) (hj : Function.Injective j)
    (M : Matrix (Fin (L + 1)) (Fin (L + 1)) ℂ)
    (hM : ∀ β α, M β α ≠ 0 → d (j β) = d (j α))
    (φ : Bulk[d] →ₐ[ℂ] Bulk[d])
    (hφ : ∀ k : Pos,
      φ (natBulkGenerator ℂ d k) = bulkLinearSubstitution (natBulkGenerator ℂ d) j M k)
    (mb : BulkIdx[d]) :
    ∃ (S : Finset (BulkIdx[d])) (c : BulkIdx[d] → ℂ),
      ∀ b : Bulk[d],
        (((MvPolynomial.basisMonomials (EvenIdx[d]) ℂ).tensorProduct
          (Finsupp.basisSingleOne (R := ℂ) (ι := OddIdx[d])).ExteriorAlgebra)).repr (φ b) mb =
          ∑ mb' ∈ S, c mb' * (((MvPolynomial.basisMonomials (EvenIdx[d]) ℂ).tensorProduct
          (Finsupp.basisSingleOne (R := ℂ) (ι := OddIdx[d])).ExteriorAlgebra)).repr b mb' := by
  classical
  obtain ⟨gE, LO, hφmap, hg1, hgfix, hLOfix⟩ :=
    linearSubstitution_bulkMap_tensor j hj M hM φ hφ
  let FE : Finset (EvenIdx[d]) :=
    (Finset.univ : Finset (Fin (L + 1))).biUnion fun α =>
      if h : Even (d (j α)) then {⟨j α, h⟩} else ∅
  let FO : Finset (OddIdx[d]) :=
    (Finset.univ : Finset (Fin (L + 1))).biUnion fun α =>
      if h : Odd (d (j α)) then {⟨j α, h⟩} else ∅
  have hFE_mem : ∀ e : EvenIdx[d], (∃ γ : Fin (L + 1), j γ = e.1) → e ∈ FE := by
    intro e he
    obtain ⟨γ, hγ⟩ := he
    simp only [FE, Finset.mem_biUnion, Finset.mem_univ, true_and]
    refine ⟨γ, ?_⟩
    have hγe : Even (d (j γ)) := hγ ▸ e.2
    rw [dif_pos hγe]
    simp only [Finset.mem_singleton]
    exact Subtype.ext hγ.symm
  have hFO_mem : ∀ o : OddIdx[d], (∃ γ : Fin (L + 1), j γ = o.1) → o ∈ FO := by
    intro o ho
    obtain ⟨γ, hγ⟩ := ho
    simp only [FO, Finset.mem_biUnion, Finset.mem_univ, true_and]
    refine ⟨γ, ?_⟩
    have hγo : Odd (d (j γ)) := hγ ▸ o.2
    rw [dif_pos hγo]
    simp only [Finset.mem_singleton]
    exact Subtype.ext hγ.symm
  obtain ⟨SE, cE, hE⟩ := mvPolynomial_coeff_aeval_finite FE gE hg1
    (fun e he => hgfix e (fun h => he (hFE_mem e h))) mb.1
  obtain ⟨SO, cO, hO⟩ := exteriorAlgebra_coeff_map_finite FO LO
    (fun o ho => hLOfix o (fun h => ho (hFO_mem o h))) mb.2
  let S : Finset (BulkIdx[d]) := SE.product SO
  let c : BulkIdx[d] → ℂ := fun mb' => cO mb'.2 * cE mb'.1
  refine ⟨S, c, ?_⟩
  intro b
  have hφmap_apply : ∀ z : Bulk[d],
      φ z = Algebra.TensorProduct.map (MvPolynomial.aeval gE) (ExteriorAlgebra.map LO) z :=
    fun z => by rw [hφmap]
  let basisE := MvPolynomial.basisMonomials (EvenIdx[d]) ℂ
  let basisO := (Finsupp.basisSingleOne (R := ℂ) (ι := OddIdx[d])).ExteriorAlgebra
  change (basisE.tensorProduct basisO).repr (φ b) mb =
    ∑ i ∈ SE.product SO, c i * (basisE.tensorProduct basisO).repr b i
  induction b using TensorProduct.inductionOn with
  | add x y hx hy =>
      simp only [map_add, Finsupp.add_apply, hx, hy, Finset.sum_add_distrib, mul_add]
  | tmul x y =>
      rw [hφmap_apply]
      rw [Algebra.TensorProduct.map_tmul]
      rw [Module.Basis.tensorProduct_repr_tmul_apply]
      have hE' : basisE.repr (MvPolynomial.aeval gE x) mb.1 =
          ∑ J' ∈ SE, cE J' * x.coeff J' := by
        simpa [basisE, MvPolynomial.basisMonomials_repr_apply] using hE x
      have hO' : basisO.repr (ExteriorAlgebra.map LO y) mb.2 =
          ∑ S' ∈ SO, cO S' * basisO.repr y S' := hO y
      rw [hE', hO']
      rw [smul_eq_mul, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      rw [show (∑ mb' ∈ SE.product SO,
            c mb' * ((basisE.tensorProduct basisO).repr (x ⊗ₜ[ℂ] y)) mb') =
          ∑ J' ∈ SE, ∑ S' ∈ SO,
            c (J', S') * ((basisE.tensorProduct basisO).repr (x ⊗ₜ[ℂ] y)) (J', S') from
        Finset.sum_product SE SO (fun mb' =>
          c mb' * ((basisE.tensorProduct basisO).repr (x ⊗ₜ[ℂ] y)) mb')]
      apply Finset.sum_congr rfl
      intro J' _
      apply Finset.sum_congr rfl
      intro S' _
      rw [Module.Basis.tensorProduct_repr_tmul_apply]
      have hbx : basisE.repr x J' = x.coeff J' := by
        simp only [basisE, MvPolynomial.basisMonomials_repr_apply]
      rw [smul_eq_mul, hbx]
      exact mul_mul_mul_comm (cO S') (basisO.repr y S') (cE J') (x.coeff J')

end HodgeAtoms
