module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.RingTheory.SuperMvPowerSeries.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Complex.Basic
import TauCeti.LinearAlgebra.TensorProduct.Basis
public import Mathlib.Algebra.Polynomial.Coeff
public import Mathlib.Algebra.Polynomial.AlgebraMap

public section

open scoped TensorProduct

namespace HodgeAtoms

/-- The exponent of a normal-ordered monomial, an exponent vector on the even labels together
with a finite set of odd labels, determines the monomial, is at most one at every odd label,
and every exponent vector with that property occurs. -/
theorem evenOddExponent_bijective {ι : Type*} (w : ι → ℤ)
    (expo : ({α : ι // Even (w α)} →₀ ℕ) × Finset {α : ι // Odd (w α)} → ι →₀ ℕ)
    (hexpo : ∀ ν, expo ν = (ν.1.sum fun α n => Finsupp.single α.val n) +
      (ν.2.sum fun β => Finsupp.single β.val 1)) :
    Function.Injective expo ∧
      (∀ ν, TauCeti.OddSquarefree (fun α => (w α : ZMod 2)) (expo ν)) ∧
      ∀ J, TauCeti.OddSquarefree (fun α => (w α : ZMod 2)) J → ∃ ν, expo ν = J := by
  classical
  have hsum (e : {α : ι // Even (w α)} →₀ ℕ) :
      (e.sum fun α n => Finsupp.single α.val n) =
        Finsupp.embDomain ⟨Subtype.val, Subtype.val_injective⟩ e :=
    (Finsupp.embDomain_eq_mapDomain
      (⟨Subtype.val, Subtype.val_injective⟩ : {α : ι // Even (w α)} ↪ ι) e).symm
  have hodd (s : Finset {α : ι // Odd (w α)}) (a : ι) :
      (s.sum fun β => Finsupp.single β.val 1) a = if ∃ h : Odd (w a), ⟨a, h⟩ ∈ s then 1 else 0 := by
    rw [Finsupp.finsetSum_apply]
    split_ifs with h
    · obtain ⟨h, hs⟩ := h
      rw [Finset.sum_eq_single_of_mem _ hs]
      · exact Finsupp.single_eq_same
      · intro b _ hb
        exact Finsupp.single_eq_of_ne fun hc => hb (Subtype.ext hc.symm)
    · refine Finset.sum_eq_zero fun b hb => Finsupp.single_eq_of_ne fun hc => h ?_
      subst hc
      exact ⟨b.2, hb⟩
  have heven (ν : ({α : ι // Even (w α)} →₀ ℕ) × Finset {α : ι // Odd (w α)})
      (α : {α : ι // Even (w α)}) : expo ν α.val = ν.1 α := by
    rw [hexpo, Finsupp.add_apply, hsum, hodd, ite_eq_right, add_zero]
    · exact Finsupp.embDomain_apply_self
        (⟨Subtype.val, Subtype.val_injective⟩ : {α : ι // Even (w α)} ↪ ι) ν.1 α
    · rintro ⟨h, -⟩
      exact (Int.not_even_iff_odd.mpr h) α.2
  have hoddv (ν : ({α : ι // Even (w α)} →₀ ℕ) × Finset {α : ι // Odd (w α)})
      (β : {α : ι // Odd (w α)}) : expo ν β.val = if β ∈ ν.2 then 1 else 0 := by
    rw [hexpo, Finsupp.add_apply, hsum, hodd, Finsupp.embDomain_of_notMem_range, zero_add]
    · exact if_congr ⟨fun ⟨_, h⟩ => h, fun h => ⟨β.2, h⟩⟩ rfl rfl
    · rintro ⟨α, hα⟩
      have hv : α.val = β.val := hα
      exact (Int.not_even_iff_odd.mpr β.2) (hv ▸ α.2)
  refine ⟨fun ν μ h => ?_, fun ν => ?_, fun J hJ => ?_⟩
  · refine Prod.ext (Finsupp.ext fun α => ?_) (Finset.ext fun β => ?_)
    · rw [← heven ν α, ← heven μ α, h]
    · have h1 : (if β ∈ ν.2 then 1 else 0 : ℕ) = if β ∈ μ.2 then 1 else 0 := by
        rw [← hoddv ν β, ← hoddv μ β, h]
      by_cases h2 : β ∈ ν.2 <;> by_cases h3 : β ∈ μ.2 <;> simp [h2, h3] at h1 ⊢
  · refine TauCeti.oddSquarefree_iff.mpr fun a ha => ?_
    rw [hoddv ν ⟨a, ZMod.intCast_eq_one_iff_odd.mp ha⟩]
    split_ifs <;> simp
  · refine ⟨(J.comapDomain Subtype.val Subtype.val_injective.injOn,
      Finset.subtype (fun a => Odd (w a)) J.support), Finsupp.ext fun a => ?_⟩
    by_cases ha : Even (w a)
    · exact heven _ ⟨a, ha⟩
    · have ho := Int.not_even_iff_odd.mp ha
      refine (hoddv _ ⟨a, ho⟩).trans ?_
      have hle := TauCeti.oddSquarefree_iff.mp hJ a (ZMod.intCast_eq_one_iff_odd.mpr ho)
      have hm : (⟨a, ho⟩ : {α : ι // Odd (w α)}) ∈
          Finset.subtype (fun a => Odd (w a)) J.support ↔ J a ≠ 0 :=
        Finset.mem_subtype.trans Finsupp.mem_support_iff
      by_cases h0 : J a = 0
      · rw [ite_eq_right fun h => hm.mp h h0, h0]
      · rw [ite_eq_left (hm.mpr h0)]
        omega

/-- A vector-valued supercommuting power series with polynomial coefficients is determined by
its coefficients, one for every power of the polynomial variable and every monomial, and a
family of vectors is the family of coefficients of one as soon as for each monomial only
finitely many of them are nonzero. -/
theorem superMvPowerSeries_tensor_existsUnique {ι N : Type*} {par : ι → ZMod 2}
    (expo : N → ι →₀ ℕ) (hinj : Function.Injective expo)
    (hsq : ∀ ν, TauCeti.OddSquarefree par (expo ν))
    (hsurj : ∀ J, TauCeti.OddSquarefree par J → ∃ ν, expo ν = J)
    {V : Type*} [AddCommGroup V] [Module ℂ V] {ιV : Type*} [Finite ιV]
    (bV : Module.Basis ιV ℂ V)
    (F : ℕ → N → TauCeti.SuperMvPowerSeries par
      (AlgHom.id ℂ (Polynomial ℂ) : Polynomial ℂ →ₐ[ℂ] Polynomial ℂ) →ₗ[ℂ] ℂ)
    (hF : ∀ k ν s, F k ν s = (s.coeff (expo ν)).coeff k)
    (u : ℕ → N → V) (hu : ∀ ν, {k | u k ν ≠ 0}.Finite) :
    ∃! t : V ⊗[ℂ] TauCeti.SuperMvPowerSeries par
        (AlgHom.id ℂ (Polynomial ℂ) : Polynomial ℂ →ₐ[ℂ] Polynomial ℂ),
      ∀ k ν, TensorProduct.rid ℂ V ((F k ν).lTensor V t) = u k ν := by
  classical
  let E := TensorProduct.equivFinsuppOfBasisLeft (N := TauCeti.SuperMvPowerSeries par
    (AlgHom.id ℂ (Polynomial ℂ) : Polynomial ℂ →ₐ[ℂ] Polynomial ℂ)) bV
  have key (k : ℕ) (ν : N) (i : ιV) (t : V ⊗[ℂ] TauCeti.SuperMvPowerSeries par
      (AlgHom.id ℂ (Polynomial ℂ) : Polynomial ℂ →ₐ[ℂ] Polynomial ℂ)) :
      bV.repr (TensorProduct.rid ℂ V ((F k ν).lTensor V t)) i = F k ν (E t i) := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul v s =>
      rw [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, map_smul, Finsupp.smul_apply,
        TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply, map_smul, smul_eq_mul,
        smul_eq_mul, mul_comm]
    | add x y hx hy =>
      rw [map_add, map_add, map_add, Finsupp.add_apply, hx, hy, map_add, Finsupp.add_apply,
        map_add]
  let p (i : ιV) (ν : N) : Polynomial ℂ :=
    ∑ k ∈ (hu ν).toFinset, Polynomial.monomial k (bV.repr (u k ν) i)
  have hp (i : ιV) (ν : N) (k : ℕ) : (p i ν).coeff k = bV.repr (u k ν) i := by
    refine (Polynomial.finsetSum_coeff _ _ _).trans ?_
    by_cases h : u k ν = 0
    · rw [h, map_zero, Finsupp.zero_apply]
      refine Finset.sum_eq_zero fun l hl => ?_
      rw [Polynomial.coeff_monomial]
      refine Finsupp.single_eq_of_ne ?_
      rintro rfl
      exact ((hu ν).mem_toFinset.mp hl) h
    · rw [Finset.sum_eq_single_of_mem k ((hu ν).mem_toFinset.mpr h) fun l _ hl => by
        rw [Polynomial.coeff_monomial]; exact Finsupp.single_eq_of_ne hl.symm]
      rw [Polynomial.coeff_monomial, Finsupp.single_eq_same]
  let s (i : ιV) : TauCeti.SuperMvPowerSeries par
      (AlgHom.id ℂ (Polynomial ℂ) : Polynomial ℂ →ₐ[ℂ] Polynomial ℂ) :=
    { coeff := fun J => if h : ∃ ν, expo ν = J then p i h.choose else 0
      coeff_eq_zero_of_not_oddSquarefree := fun {J} hJ => by
        rw [dif_neg]
        rintro ⟨ν, rfl⟩
        exact hJ (hsq ν) }
  have hs (i : ιV) (ν : N) : (s i).coeff (expo ν) = p i ν := by
    have h : ∃ μ, expo μ = expo ν := ⟨ν, rfl⟩
    refine (dif_pos h).trans ?_
    rw [hinj h.choose_spec]
  refine ⟨E.symm (Finsupp.equivFunOnFinite.symm s), fun k ν => ?_, fun t ht => ?_⟩
  · refine bV.repr.injective (Finsupp.ext fun i => ?_)
    rw [key, LinearEquiv.apply_symm_apply, hF]
    exact (congrArg (fun q : Polynomial ℂ => q.coeff k) (hs i ν)).trans (hp i ν k)
  · refine E.injective (Finsupp.ext fun i => ?_)
    rw [LinearEquiv.apply_symm_apply]
    refine TauCeti.SuperMvPowerSeries.ext_of_oddSquarefree fun J hJ => ?_
    obtain ⟨ν, rfl⟩ := hsurj J hJ
    refine Polynomial.ext fun k => ?_
    rw [← hF k ν, ← key, ht]
    exact ((congrArg (fun q : Polynomial ℂ => q.coeff k) (hs i ν)).trans (hp i ν k)).symm

end HodgeAtoms
