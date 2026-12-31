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


public section

open scoped TensorProduct
open HodgeAtoms

namespace HodgeAtoms

local notation "Pos" => {n : ℕ // 0 < n}
local notation "EvenIdx[" d "]" => {a : {n : ℕ // 0 < n} // Even (d a)}
local notation "OddIdx[" d "]" => {a : {n : ℕ // 0 < n} // Odd (d a)}
local notation "BulkIdx[" d "]" => (EvenIdx[d] →₀ ℕ) × Finset OddIdx[d]
local notation "Bulk[" d "]" => NatBulkSuperPolynomialAlgebra ℂ d

/-- For an algebra endomorphism of a multivariate polynomial ring whose generator images are
homogeneous of degree one and which fixes all but finitely many variables, extracting a fixed
coefficient after applying the endomorphism is a finite linear combination of coefficient
functionals. -/
theorem mvPolynomial_coeff_aeval_finite {E : Type*} [DecidableEq E]
    (F : Finset E) (g : E → MvPolynomial E ℂ)
    (hg1 : ∀ e, MvPolynomial.IsHomogeneous (g e) 1)
    (hgfix : ∀ e ∉ F, g e = MvPolynomial.X e)
    (J : E →₀ ℕ) :
    ∃ (S : Finset (E →₀ ℕ)) (c : (E →₀ ℕ) → ℂ),
      ∀ x : MvPolynomial E ℂ,
        (MvPolynomial.aeval g x).coeff J = ∑ J' ∈ S, c J' * x.coeff J' := by
  classical
  let V : Finset E := J.support ∪ F
  let SJ : Finset (E →₀ ℕ) :=
    (Finset.finsuppAntidiag (Finset.univ : Finset V) J.degree).image
      (fun f : V →₀ ℕ => f.mapDomain Subtype.val)
  have hmemSJ : ∀ J' : E →₀ ℕ, J'.support ⊆ V → J'.degree = J.degree → J' ∈ SJ := by
    intro J' hsup hdeg
    let f : V →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun v : V => J' v.1)
    have hf_apply : ∀ v : V, f v = J' v.1 := by
      intro v
      simp [f]
    have hsum : (∑ v : V, f v) = J'.degree := by
      calc
        (∑ v : V, f v) = ∑ v : V, J' v.1 := by
          refine Finset.sum_congr rfl fun v _ => hf_apply v
        _ = ∑ e ∈ V, J' e := by
          rw [Finset.sum_coe_sort V (fun e => J' e)]
        _ = ∑ e ∈ J'.support, J' e := by
          symm
          apply Finset.sum_subset hsup
          intro e heV heNot
          exact Finsupp.notMem_support_iff.mp heNot
        _ = J'.degree := (Finsupp.degree_apply J').symm
    have hf_in : f ∈ Finset.finsuppAntidiag (Finset.univ : Finset V) J.degree := by
      rw [Finset.mem_finsuppAntidiag]
      exact ⟨by rw [hsum, hdeg], Finset.subset_univ _⟩
    have hmap : f.mapDomain Subtype.val = J' := by
      ext e
      by_cases he : e ∈ V
      · let v : V := ⟨e, he⟩
        have h' := Finsupp.mapDomain_apply' (S := Set.univ)
          (f := (Subtype.val : V → E)) (x := f) (hS := by simp)
          (hf := by
            intro x _ y _ h
            exact Subtype.ext h)
          (a := v) (ha := by simp)
        have hval : (Subtype.val : V → E) v = e := rfl
        rw [hval] at h'
        rw [h']
        exact hf_apply v
      · have hsupp : e ∉ (f.mapDomain Subtype.val).support := by
          intro hmem
          rw [Finsupp.mapDomain_support_of_injective Subtype.val_injective f] at hmem
          obtain ⟨a, _, hval⟩ := Finset.mem_image.mp hmem
          exact he (hval ▸ a.2)
        rw [Finsupp.notMem_support_iff.mp hsupp]
        symm
        exact Finsupp.notMem_support_iff.mp (fun hmem => he (hsup hmem))
    exact Finset.mem_image.mpr ⟨f, hf_in, hmap⟩
  have hhom : ∀ J' : E →₀ ℕ,
      MvPolynomial.IsHomogeneous
        (MvPolynomial.aeval g (MvPolynomial.monomial J' (1 : ℂ))) J'.degree := by
    intro J'
    have h := MvPolynomial.IsHomogeneous.aeval (R := ℂ) (S := ℂ) (τ := E)
      (MvPolynomial.isHomogeneous_monomial (R := ℂ) (d := J') (r := (1 : ℂ))
        (n := J'.degree) rfl)
      g hg1
    simpa using h
  have hvan_deg : ∀ J' : E →₀ ℕ, J'.degree ≠ J.degree →
      (MvPolynomial.aeval g (MvPolynomial.monomial J' (1 : ℂ))).coeff J = 0 := by
    intro J' hd
    exact MvPolynomial.IsHomogeneous.coeff_eq_zero (hhom J') (Ne.symm hd)
  have hvan_out : ∀ (J' : E →₀ ℕ) (e : E), e ∈ J'.support → e ∉ V →
      (MvPolynomial.aeval g (MvPolynomial.monomial J' (1 : ℂ))).coeff J = 0 := by
    intro J' e hmem heV
    have heF : e ∉ F := fun h => heV (Finset.mem_union_right J.support h)
    have heJ : e ∉ J.support := fun h => heV (Finset.mem_union_left F h)
    have hgx : g e = MvPolynomial.X e := hgfix e heF
    have hpos : J' e ≠ 0 := Finsupp.mem_support_iff.mp hmem
    let J'' : E →₀ ℕ := J'.erase e
    have hJ' : J' = Finsupp.single e (J' e) + J'' :=
      (Finsupp.single_add_erase e J').symm
    have hmon : MvPolynomial.monomial J' (1 : ℂ) =
        (MvPolynomial.X e : MvPolynomial E ℂ) ^ (J' e) *
          MvPolynomial.monomial J'' (1 : ℂ) := by
      conv_lhs => rw [hJ']
      rw [MvPolynomial.monomial_single_add]
    have haeval : MvPolynomial.aeval g (MvPolynomial.monomial J' (1 : ℂ)) =
        (MvPolynomial.X e : MvPolynomial E ℂ) ^ (J' e) *
          MvPolynomial.aeval g (MvPolynomial.monomial J'' (1 : ℂ)) := by
      simp only [hmon, map_mul, map_pow, MvPolynomial.aeval_X, hgx]
    rw [haeval]
    cases hk : J' e with
    | zero => exact absurd hk hpos
    | succ m =>
      rw [pow_succ', mul_assoc,
        MvPolynomial.coeff_X_mul']
      simp [heJ]
  refine ⟨SJ, fun J' => (MvPolynomial.aeval g (MvPolynomial.monomial J' (1 : ℂ))).coeff J, ?_⟩
  intro x
  have hcoeff_sum : (MvPolynomial.aeval g x).coeff J =
      ∑ v ∈ x.support, x.coeff v *
        (MvPolynomial.aeval g (MvPolynomial.monomial v (1 : ℂ))).coeff J := by
    conv_lhs => rw [MvPolynomial.as_sum x]
    rw [map_sum, MvPolynomial.coeff_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hmono : MvPolynomial.monomial v (x.coeff v) =
        x.coeff v • MvPolynomial.monomial v (1 : ℂ) := by
      rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hmono, map_smul, MvPolynomial.smul_eq_C_mul, MvPolynomial.coeff_C_mul]
  have hzero_extra : ∀ v ∈ x.support, v ∉ SJ →
      x.coeff v * (MvPolynomial.aeval g (MvPolynomial.monomial v (1 : ℂ))).coeff J = 0 := by
    intro v hv hvSJ
    have hf0 : (MvPolynomial.aeval g (MvPolynomial.monomial v (1 : ℂ))).coeff J = 0 := by
      by_cases hsub : v.support ⊆ V
      · have hdeg_ne : v.degree ≠ J.degree := by
          intro hdeg
          exact hvSJ (hmemSJ v hsub hdeg)
        exact hvan_deg v hdeg_ne
      · rw [Finset.not_subset] at hsub
        obtain ⟨e, hev, heV⟩ := hsub
        exact hvan_out v e hev heV
    rw [hf0, mul_zero]
  rw [hcoeff_sum]
  calc
    (∑ v ∈ x.support, x.coeff v *
        (MvPolynomial.aeval g (MvPolynomial.monomial v (1 : ℂ))).coeff J)
        = ∑ v ∈ x.support.filter (fun v => v ∈ SJ), x.coeff v *
            (MvPolynomial.aeval g (MvPolynomial.monomial v (1 : ℂ))).coeff J := by
          symm
          apply Finset.sum_subset
          · intro v hv
            exact (Finset.mem_filter.mp hv).1
          · intro v hv hvnot
            exact hzero_extra v hv (fun hvSJ => hvnot (Finset.mem_filter.mpr ⟨hv, hvSJ⟩))
    _ = ∑ v ∈ SJ, (MvPolynomial.aeval g (MvPolynomial.monomial v (1 : ℂ))).coeff J *
            x.coeff v := by
          rw [show (∑ v ∈ x.support.filter (fun v => v ∈ SJ), x.coeff v *
              (MvPolynomial.aeval g (MvPolynomial.monomial v (1 : ℂ))).coeff J) =
            ∑ v ∈ x.support.filter (fun v => v ∈ SJ),
              (MvPolynomial.aeval g (MvPolynomial.monomial v (1 : ℂ))).coeff J * x.coeff v from
            Finset.sum_congr rfl fun v _ => mul_comm _ _]
          apply Finset.sum_subset
          · intro v hv
            exact (Finset.mem_filter.mp hv).2
          · intro v hvSJ hvnot
            have hxcoeff : x.coeff v = 0 := by
              by_contra hne
              have hvmem : v ∈ x.support := MvPolynomial.mem_support_iff.mpr hne
              exact hvnot (Finset.mem_filter.mpr ⟨hvmem, hvSJ⟩)
            rw [hxcoeff, mul_zero]

end HodgeAtoms
