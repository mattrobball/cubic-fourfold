module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».scheme_grr.line_operator
public import TauCeti.RingTheory.PowerSeries.MultiplicativeSequence
import HodgeAtoms.Nodes.«def».scheme_grr.rank_two_chern_eval
import HodgeAtoms.Nodes.«def».scheme_grr.rank_two_whitney
import HodgeAtoms.Nodes.«def».scheme_grr.rank_two_total_cap_pow
import StacksFrontier.AlgebraicGeometry.Chow.ChernClassDerived.PowerSumSeries
import StacksFrontier.AlgebraicGeometry.Chow.GenuineChern.ModuleFacts

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks Stacks.Chow
open scoped TensorProduct

universe u

namespace HodgeAtoms.SchemeGRR

/-- For a bundle of rank two which is an extension of the line bundle `B` by the line bundle `A`,
the multiplicative class attached to a power series is the product of the values at `A` and `B`. -/
@[blueprint "scheme_grr.rank_two_multiplicative"]
theorem totalCap_chernEval_extension (C : ChowSituation.{u}) {X : Scheme.{u}} (sX : X ⟶ C.S)
    [LocallyOfFiniteType sX] (S : ShortComplex X.Modules) (hS : S.ShortExact)
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} S.X₁]
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} S.X₂]
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} S.X₃]
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} S.X₁ 1]
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} S.X₃ 1]
    (Q : PowerSeries ℚ) (k : ℕ) :
    totalCap C sX k (chernEval C sX S.X₂ (Q.multiplicativeSequence 2 k)) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
        (PowerSeries.coeff p.1 Q * PowerSeries.coeff p.2 Q) •
          (lineCap C sX S.X₁ ^ p.1 * lineCap C sX S.X₃ ^ p.2) := by
  have hw := totalChernClassOfModule_extension_components C sX S hS
  have hcomp1 : (1 : ℚ) ⊗ₜ[ℤ]
        TotalChowClass.homComponent 1 (totalChernClassOfModule C sX S.X₂) =
      ((1 : ℚ) ⊗ₜ[ℤ] TotalChowClass.homComponent 1 (totalChernClassOfModule C sX S.X₁)) +
        ((1 : ℚ) ⊗ₜ[ℤ]
          TotalChowClass.homComponent 1 (totalChernClassOfModule C sX S.X₃)) := by
    rw [hw.1, TensorProduct.tmul_add]
  have hcomp2 : (1 : ℚ) ⊗ₜ[ℤ]
        TotalChowClass.homComponent 2 (totalChernClassOfModule C sX S.X₂) =
      ((1 : ℚ) ⊗ₜ[ℤ] TotalChowClass.homComponent 1 (totalChernClassOfModule C sX S.X₁)) *
        ((1 : ℚ) ⊗ₜ[ℤ]
          TotalChowClass.homComponent 1 (totalChernClassOfModule C sX S.X₃)) := by
    rw [hw.2]
    simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
  haveI : Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} S.X₂ 2 :=
    Stacks.Chow.GenuineChern.isFiniteLocallyFreeOfRank_of_shortExact S hS 1 1
      inferInstance inferInstance
  set a' : ℚ ⊗[ℤ] (chernRing C sX) :=
    (1 : ℚ) ⊗ₜ[ℤ] (chernSeq C sX S.X₁ 1 1) with ha'def
  set b' : ℚ ⊗[ℤ] (chernRing C sX) :=
    (1 : ℚ) ⊗ₜ[ℤ] (chernSeq C sX S.X₃ 1 1) with hb'def
  set Φ : (ℚ ⊗[ℤ] (chernRing C sX)) →ₐ[ℚ] (ℚ ⊗[ℤ] TotalChowClass C sX) :=
    Algebra.TensorProduct.map (AlgHom.id ℚ ℚ)
      (RingHom.toIntAlgHom (chernRing C sX).subtype) with hΦdef
  have hΦa : Φ a' =
      (1 : ℚ) ⊗ₜ[ℤ] TotalChowClass.homComponent 1 (totalChernClassOfModule C sX S.X₁) := by
    rw [ha'def, hΦdef]
    simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, RingHom.toIntAlgHom_apply]
    show (1 : ℚ) ⊗ₜ[ℤ] TotalChowClass.homComponent 1 (totalChern C sX S.X₁ 1) =
      (1 : ℚ) ⊗ₜ[ℤ] TotalChowClass.homComponent 1 (totalChernClassOfModule C sX S.X₁)
    rw [totalChernClassOfModule_eq_totalChern C sX S.X₁ 1]
  have hΦb : Φ b' =
      (1 : ℚ) ⊗ₜ[ℤ] TotalChowClass.homComponent 1 (totalChernClassOfModule C sX S.X₃) := by
    rw [hb'def, hΦdef]
    simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, RingHom.toIntAlgHom_apply]
    show (1 : ℚ) ⊗ₜ[ℤ] TotalChowClass.homComponent 1 (totalChern C sX S.X₃ 1) =
      (1 : ℚ) ⊗ₜ[ℤ] TotalChowClass.homComponent 1 (totalChernClassOfModule C sX S.X₃)
    rw [totalChernClassOfModule_eq_totalChern C sX S.X₃ 1]
  have hesymm1 : ({a', b'} : Multiset _).esymm 1 = a' + b' := by
    rw [Multiset.esymm_one]
    simp
  have hesymm2 : ({a', b'} : Multiset _).esymm 2 = a' * b' := by
    have hb : ({b'} : Multiset _).esymm 2 = 0 := by simp [Multiset.esymm]
    simp [Multiset.esymm_cons, Multiset.esymm_one, hb]
  have hfun : (fun j : Fin 2 => ({a', b'} : Multiset _).esymm (j.val + 1)) =
      ![a' + b', a' * b'] := by
    funext j
    fin_cases j <;> simp [hesymm1, hesymm2]
  have hcard : ({a', b'} : Multiset _).card = 2 := by simp
  have hcoeff : MvPolynomial.aeval ![a' + b', a' * b'] (Q.multiplicativeSequence 2 k) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
        algebraMap ℚ _ (PowerSeries.coeff p.1 Q * PowerSeries.coeff p.2 Q) *
          (a' ^ p.1 * b' ^ p.2) := by
    have hmk := PowerSeries.mk_aeval_multiplicativeSequence Q 2 ({a', b'} : Multiset _) hcard
    have h := congrArg (PowerSeries.coeff k) hmk
    rw [PowerSeries.coeff_mk, hfun] at h
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Multiset.prod_cons, Multiset.prod_singleton] at h
    rw [PowerSeries.coeff_mul] at h
    rw [h]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [PowerSeries.coeff_rescale, PowerSeries.coeff_rescale, PowerSeries.coeff_map,
      PowerSeries.coeff_map, map_mul]
    ring
  have haevalsum : MvPolynomial.aeval ![a' + b', a' * b'] (Q.multiplicativeSequence 2 k) =
      ∑ m ∈ (Q.multiplicativeSequence 2 k).support,
        algebraMap ℚ _ ((Q.multiplicativeSequence 2 k).coeff m) *
          ((![a' + b', a' * b'] 0) ^ (m 0) * (![a' + b', a' * b'] 1) ^ (m 1)) := by
    have hP : Q.multiplicativeSequence 2 k =
        ∑ m ∈ (Q.multiplicativeSequence 2 k).support,
          MvPolynomial.monomial m ((Q.multiplicativeSequence 2 k).coeff m) := by
      ext n
      rw [MvPolynomial.coeff_sum]
      simp only [MvPolynomial.coeff_monomial]
      by_cases hn : n ∈ (Q.multiplicativeSequence 2 k).support
      · rw [Finset.sum_ite_eq' _ n (fun m => (Q.multiplicativeSequence 2 k).coeff m)]
        simp [hn]
      · simp [hn, MvPolynomial.notMem_support_iff.mp hn]
    conv_lhs => rw [hP]
    simp only [map_sum, MvPolynomial.aeval_monomial]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _)
      (fun i e => ![a' + b', a' * b'] i ^ e) (fun i _ => pow_zero _), Fin.prod_univ_two]
  have hΦ0 : Φ (![a' + b', a' * b'] 0) =
      (1 : ℚ) ⊗ₜ[ℤ] TotalChowClass.homComponent 1 (totalChernClassOfModule C sX S.X₂) := by
    show Φ (a' + b') =
      (1 : ℚ) ⊗ₜ[ℤ] TotalChowClass.homComponent 1 (totalChernClassOfModule C sX S.X₂)
    rw [map_add, hΦa, hΦb]
    exact hcomp1.symm
  have hΦ1 : Φ (![a' + b', a' * b'] 1) =
      (1 : ℚ) ⊗ₜ[ℤ] TotalChowClass.homComponent 2 (totalChernClassOfModule C sX S.X₂) := by
    show Φ (a' * b') =
      (1 : ℚ) ⊗ₜ[ℤ] TotalChowClass.homComponent 2 (totalChernClassOfModule C sX S.X₂)
    rw [map_mul, hΦa, hΦb]
    exact hcomp2.symm
  have hL : chernEval C sX S.X₂ (Q.multiplicativeSequence 2 k) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
        algebraMap ℚ (ℚ ⊗[ℤ] TotalChowClass C sX)
          (PowerSeries.coeff p.1 Q * PowerSeries.coeff p.2 Q) *
          (((1 : ℚ) ⊗ₜ[ℤ]
              TotalChowClass.homComponent 1 (totalChernClassOfModule C sX S.X₁)) ^ p.1 *
            ((1 : ℚ) ⊗ₜ[ℤ]
              TotalChowClass.homComponent 1 (totalChernClassOfModule C sX S.X₃)) ^ p.2) := by
    calc chernEval C sX S.X₂ (Q.multiplicativeSequence 2 k)
        = ∑ m ∈ (Q.multiplicativeSequence 2 k).support,
            ((Q.multiplicativeSequence 2 k).coeff m) ⊗ₜ[ℤ]
              ((TotalChowClass.homComponent 1 (totalChernClassOfModule C sX S.X₂)) ^ (m 0) *
                (TotalChowClass.homComponent 2
                  (totalChernClassOfModule C sX S.X₂)) ^ (m 1)) :=
          chernEval_fin_two_eq_sum C sX S.X₂ _
      _ = ∑ m ∈ (Q.multiplicativeSequence 2 k).support,
            algebraMap ℚ (ℚ ⊗[ℤ] TotalChowClass C sX) ((Q.multiplicativeSequence 2 k).coeff m) *
              (((1 : ℚ) ⊗ₜ[ℤ]
                  TotalChowClass.homComponent 1 (totalChernClassOfModule C sX S.X₂)) ^ (m 0) *
                ((1 : ℚ) ⊗ₜ[ℤ]
                  TotalChowClass.homComponent 2
                    (totalChernClassOfModule C sX S.X₂)) ^ (m 1)) := by
          refine Finset.sum_congr rfl fun m _ => ?_
          simp [Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_mul_tmul,
            Algebra.TensorProduct.algebraMap_apply]
      _ = Φ (MvPolynomial.aeval ![a' + b', a' * b'] (Q.multiplicativeSequence 2 k)) := by
          rw [haevalsum]
          simp only [map_sum, map_mul, map_pow, AlgHom.commutes, hΦ0, hΦ1]
      _ = Φ (∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
            algebraMap ℚ _ (PowerSeries.coeff p.1 Q * PowerSeries.coeff p.2 Q) *
              (a' ^ p.1 * b' ^ p.2)) := by
          rw [hcoeff]
      _ = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
            algebraMap ℚ (ℚ ⊗[ℤ] TotalChowClass C sX)
              (PowerSeries.coeff p.1 Q * PowerSeries.coeff p.2 Q) *
              (((1 : ℚ) ⊗ₜ[ℤ]
                  TotalChowClass.homComponent 1 (totalChernClassOfModule C sX S.X₁)) ^ p.1 *
                ((1 : ℚ) ⊗ₜ[ℤ]
                  TotalChowClass.homComponent 1
                    (totalChernClassOfModule C sX S.X₃)) ^ p.2) := by
          simp only [map_sum, map_mul, map_pow, AlgHom.commutes, hΦa, hΦb]
  have hhom : ∀ t : TotalChowClass C sX,
      (TotalChowClass.homComponent 1 t).IsHomogeneous 1 := by
    intro t p hp
    rw [TotalChowClass.homComponent_apply]
    split_ifs with h
    · exact absurd h hp
    · rfl
  rw [hL, totalCap_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hpk : p.1 + p.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  have hterm : algebraMap ℚ (ℚ ⊗[ℤ] TotalChowClass C sX)
        (PowerSeries.coeff p.1 Q * PowerSeries.coeff p.2 Q) *
      (((1 : ℚ) ⊗ₜ[ℤ] TotalChowClass.homComponent 1 (totalChernClassOfModule C sX S.X₁)) ^ p.1 *
        ((1 : ℚ) ⊗ₜ[ℤ]
          TotalChowClass.homComponent 1 (totalChernClassOfModule C sX S.X₃)) ^ p.2) =
      (PowerSeries.coeff p.1 Q * PowerSeries.coeff p.2 Q) ⊗ₜ[ℤ]
        ((TotalChowClass.homComponent 1 (totalChernClassOfModule C sX S.X₁)) ^ p.1 *
          (TotalChowClass.homComponent 1 (totalChernClassOfModule C sX S.X₃)) ^ p.2) := by
    simp [Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.algebraMap_apply]
  rw [hterm, ← hpk, totalCap_tmul_pow_mul C sX _ _ (hhom _) (hhom _),
    lineCap_eq_tmul C sX S.X₁, lineCap_eq_tmul C sX S.X₃]

/-- The second Chern class of such a bundle is the product of the two first Chern classes. -/
@[blueprint "scheme_grr.rank_two_top"]
theorem totalCap_two_extension (C : ChowSituation.{u}) {X : Scheme.{u}} (sX : X ⟶ C.S)
    [LocallyOfFiniteType sX] (S : ShortComplex X.Modules) (hS : S.ShortExact)
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} S.X₁]
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} S.X₂]
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} S.X₃]
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} S.X₁ 1]
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} S.X₃ 1] :
    totalCap C sX 2 (chernEval C sX S.X₂ (MvPolynomial.X (1 : Fin 2))) =
      lineCap C sX S.X₁ * lineCap C sX S.X₃ := by
  have h := totalCap_chernEval_extension C sX S hS (1 + PowerSeries.X) 2
  have hms : (1 + PowerSeries.X : PowerSeries ℚ).multiplicativeSequence 2 2 =
      MvPolynomial.X (1 : Fin 2) := by
    have hh := PowerSeries.multiplicativeSequence_one_add_X (R := ℚ) (n := 2) (1 : Fin 2)
    exact hh
  rw [hms] at h
  rw [h]
  have hanti : Finset.HasAntidiagonal.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} := by decide
  rw [hanti, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  have hc0 : PowerSeries.coeff 0 (1 + PowerSeries.X : PowerSeries ℚ) = 1 := by simp
  have hc1 : PowerSeries.coeff 1 (1 + PowerSeries.X : PowerSeries ℚ) = 1 := by simp
  have hc2 : PowerSeries.coeff 2 (1 + PowerSeries.X : PowerSeries ℚ) = 0 := by
    simp [PowerSeries.coeff_X]
  simp [hc0, hc1, hc2]

end HodgeAtoms.SchemeGRR
