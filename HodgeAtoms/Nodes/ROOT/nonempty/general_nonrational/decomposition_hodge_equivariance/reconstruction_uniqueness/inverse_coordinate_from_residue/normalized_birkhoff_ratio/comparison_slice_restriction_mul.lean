module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_restriction_coefficient
public import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_action
public import TauCeti.RingTheory.SuperMvPowerSeries.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.cross_exponent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_connection_bulk.slice_restriction
import HodgeAtoms.Nodes.«def».iritani.finite_slice_restriction_coefficient.api
import HodgeAtoms.Nodes.«def».iritani.finite_slice_restriction_coefficient.weight
import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_action.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.koszul
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.koszul.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.signs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign.api
import Mathlib.Algebra.BigOperators.Finprod

public noncomputable section

open scoped BigOperators Classical
open TauCeti

namespace HodgeAtoms

set_option quotPrecheck false
/-- Restricting a `FourierChamberScalarAction` to a finite slice converts the Koszul-sorted
chamber scalar action into super power series multiplication on the slice. -/
theorem finiteSliceRestrictionCoefficient_chamberAction
    {K J L H : Type} [Fintype K] [LinearOrder K] [LinearOrder J]
    [AddCommMonoid L] [Ring H] [Algebra ℂ H]
    (p : K → ZMod 2) (theta : J → ℤ) (coord : K → J →₀ ℂ)
    (hq : ∀ i a, coord i a ≠ 0 → (Odd (theta a) ↔ p i = 1))
    (s : L → (J →₀ ℕ) → Polynomial ℂ) (v out : L → (J →₀ ℕ) → Polynomial H)
    (hact : FourierChamberScalarAction theta s v out)
    (l : L) (n : K →₀ ℕ) (hn : OddSquarefree p n)
    (S : Finset (L × L))
    (hS : ∀ l₁ l₂, l₁ + l₂ = l →
      (∃ μ₁, Finsupp.degree μ₁ ≤ Finsupp.degree n ∧
        (∀ a ∈ μ₁.support, ∃ i, coord i a ≠ 0) ∧ s l₁ μ₁ ≠ 0) →
      (∃ μ₂, Finsupp.degree μ₂ ≤ Finsupp.degree n ∧
        (∀ a ∈ μ₂.support, ∃ i, coord i a ≠ 0) ∧ v l₂ μ₂ ≠ 0) →
      (l₁, l₂) ∈ S) :
    finiteSliceRestrictionCoefficient p coord (out l) n =
      ∑ pL ∈ S, if pL.1 + pL.2 = l then
        ∑ pn ∈ Finset.antidiagonal n,
          ((-1 : ℤˣ) ^ TauCeti.koszulExponent p pn.1 pn.2) •
            ((finiteSliceRestrictionCoefficient p coord (s pL.1) pn.1).map (algebraMap ℂ H) *
              finiteSliceRestrictionCoefficient p coord (v pL.2) pn.2)
      else 0 := by
  let c := coord
  let degK (i : K) : ℤ := if p i = 1 then 1 else 0
  have hp : ∀ i, Odd (degK i) ↔ p i = 1 := by
    intro i
    by_cases h : p i = 1 <;> simp [degK, h]
  have hvalid : ∀ i, Odd (degK i) → n i ≤ 1 := fun i hi =>
    (TauCeti.oddSquarefree_iff.mp hn) i ((hp i).mp hi)
  let LPairs := S.filter fun q => q.1 + q.2 = l
  have hLP_sum : ∀ q ∈ LPairs, q.1 + q.2 = l := fun _ h => (Finset.mem_filter.mp h).2
  let Lf (j : J) : SuperMvPowerSeries p (AlgHom.id ℂ ℂ) :=
    ∑ i, (c i j) • SuperMvPowerSeries.X p (AlgHom.id ℂ ℂ) i
  let W (m : J →₀ ℕ) : SuperMvPowerSeries p (AlgHom.id ℂ ℂ) :=
    ((m.support.sort (· ≤ ·)).map fun j => Lf j ^ m j).prod
  let supp : Finset J := Finset.univ.biUnion fun i => (c i).support
  let Bmul : Polynomial ℂ →ₗ[ℂ] Polynomial H →ₗ[ℂ] Polynomial H :=
    { toFun := fun q =>
        { toFun := fun w => q.map (algebraMap ℂ H) * w
          map_add' := fun w₁ w₂ => mul_add _ _ _
          map_smul' := fun z w => by
            rw [RingHom.id_apply]
            refine AddMonoidAlgebra.ext (Finsupp.ext fun k => ?_)
            change (q.map (algebraMap ℂ H) * z • w).coeff k = (z • (q.map (algebraMap ℂ H) * w)).coeff k
            rw [AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_mul, Polynomial.coeff_mul, Finset.smul_sum]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [AddMonoidAlgebra.coeff_smul_apply, Algebra.mul_smul_comm] }
      map_add' := fun q₁ q₂ => LinearMap.ext fun w => by
        show (q₁ + q₂).map (algebraMap ℂ H) * w = q₁.map (algebraMap ℂ H) * w + q₂.map (algebraMap ℂ H) * w
        rw [Polynomial.map_add, add_mul]
      map_smul' := fun z q => LinearMap.ext fun w => by
        show (z • q).map (algebraMap ℂ H) * w = z • (q.map (algebraMap ℂ H) * w)
        refine AddMonoidAlgebra.ext (Finsupp.ext fun k => ?_)
        rw [AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_mul, Polynomial.coeff_mul, Finset.smul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Polynomial.coeff_map, Polynomial.coeff_map, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul,
          map_mul, mul_assoc, ← Algebra.smul_def] }

  have hcoord : ∀ m : J →₀ ℕ, m.support ⊆ supp → ∀ j ∈ m.support, ∃ i, coord i j ≠ 0 := by
    intro m hm j hj
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp (hm hj)
    exact ⟨i, Finsupp.mem_support_iff.mp hi⟩
  rw [← Finset.sum_filter]
  have hout_eq : ∀ m ∈ ((supp.finsupp fun _ => Finset.range (Finsupp.degree n + 1)).filter
      (fun m => Finsupp.degree m = Finsupp.degree n)),
      out l m = ∑ q ∈ LPairs,
        if ∀ j, Odd (theta j) → m j ≤ 1 then
          ∑ u ∈ Finset.antidiagonal m,
            bulkKoszulSign theta (u.1.toMultiset.sort (· ≤ ·) ++ u.2.toMultiset.sort (· ≤ ·)).get •
              Bmul (s q.1 u.1) (v q.2 u.2)
        else 0 := by
    intro m hm
    have ⟨hm_supp, hm_deg⟩ : m.support ⊆ supp ∧ Finsupp.degree m = Finsupp.degree n := by
      rw [Finset.mem_filter, Finset.mem_finsupp_iff] at hm
      exact ⟨hm.1.1, hm.2⟩
    have hspec := (fourierChamberScalarAction_spec theta s v out hact l m).2
    rw [hspec]
    let embJ : (L × L) × ((J →₀ ℕ) × (J →₀ ℕ)) → (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)) :=
      fun r => ((r.1.1, r.2.1), (r.1.2, r.2.2))
    have hembJ_inj : Function.Injective embJ := by
      rintro ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ ⟨⟨a1', a2'⟩, ⟨b1', b2'⟩⟩ h
      simp only [embJ, Prod.mk.injEq] at h
      obtain ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ := h; rfl
    have hsuppJ : Function.support (fun t : (L × (J →₀ ℕ)) × (L × (J →₀ ℕ)) =>
        if t.1.1 + t.2.1 = l ∧ t.1.2 + t.2.2 = m ∧ (∀ j, Odd (theta j) → m j ≤ 1) then
          bulkKoszulSign theta (t.1.2.toMultiset.sort ++ t.2.2.toMultiset.sort).get •
            ((s t.1.1 t.1.2).map (algebraMap ℂ H) * v t.2.1 t.2.2)
        else 0) ⊆ ((LPairs ×ˢ Finset.antidiagonal m).map ⟨embJ, hembJ_inj⟩) := by
      rintro ⟨⟨l₁, m₁⟩, ⟨l₂, m₂⟩⟩ ht
      rw [Function.mem_support] at ht
      have hc : l₁ + l₂ = l ∧ m₁ + m₂ = m ∧ ∀ j, Odd (theta j) → m j ≤ 1 := by
        by_contra hc; exact ht (ite_eq_right hc)
      rw [ite_eq_left hc] at ht
      have hmul_ne := right_ne_zero_of_smul ht
      have hs_ne : s l₁ m₁ ≠ 0 := fun h0 => hmul_ne (by rw [h0, Polynomial.map_zero, zero_mul])
      have hv_ne : v l₂ m₂ ≠ 0 := fun h0 => hmul_ne (by rw [h0, mul_zero])
      have hs1 : m₁.support ⊆ supp := fun j hj => hm_supp (by
        rw [Finsupp.mem_support_iff] at hj ⊢
        rw [← hc.2.1, Finsupp.add_apply]; omega)
      have hs2 : m₂.support ⊆ supp := fun j hj => hm_supp (by
        rw [Finsupp.mem_support_iff] at hj ⊢
        rw [← hc.2.1, Finsupp.add_apply]; omega)
      have hd1 : Finsupp.degree m₁ ≤ Finsupp.degree n := by
        rw [← hm_deg, ← hc.2.1, map_add]; exact Nat.le_add_right _ _
      have hd2 : Finsupp.degree m₂ ≤ Finsupp.degree n := by
        rw [← hm_deg, ← hc.2.1, map_add]; exact Nat.le_add_left _ _
      have hlp : (l₁, l₂) ∈ LPairs :=
        Finset.mem_filter.mpr ⟨hS _ _ hc.1 ⟨m₁, hd1, hcoord _ hs1, hs_ne⟩
          ⟨m₂, hd2, hcoord _ hs2, hv_ne⟩, hc.1⟩
      exact Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨((l₁, l₂), (m₁, m₂)),
        Finset.mem_product.mpr ⟨hlp, Finset.mem_antidiagonal.mpr hc.2.1⟩, rfl⟩)
    rw [finsum_eq_sum_of_support_subset _ hsuppJ, Finset.sum_map, Finset.sum_product]
    refine Finset.sum_congr rfl fun q hpair => ?_
    have hq_sum := hLP_sum q hpair
    by_cases hmq : ∀ j, Odd (theta j) → m j ≤ 1
    · rw [ite_eq_left hmq]
      refine Finset.sum_congr rfl fun u hu => ?_
      dsimp only [Function.Embedding.coeFn_mk, embJ, Bmul]
      rw [ite_eq_left ⟨hq_sum, Finset.mem_antidiagonal.mp hu, hmq⟩]
      convert rfl
    · rw [ite_eq_right hmq]
      refine Finset.sum_eq_zero fun u _ => ?_
      dsimp only [Function.Embedding.coeFn_mk, embJ]
      exact ite_eq_right fun hc => hmq hc.2.2
  rw [finiteSliceRestrictionCoefficient_def]
  have hswap : (∑ m ∈ ((supp.finsupp fun _ => Finset.range (Finsupp.degree n + 1)).filter
        (fun m => Finsupp.degree m = Finsupp.degree n)),
        (W m).coeff n • out l m) =
      ∑ q ∈ LPairs,
        finiteSliceRestrictionCoefficient p c
          (fun m => if ∀ j, Odd (theta j) → m j ≤ 1 then
            ∑ u ∈ Finset.antidiagonal m,
              bulkKoszulSign theta (u.1.toMultiset.sort (· ≤ ·) ++ u.2.toMultiset.sort (· ≤ ·)).get •
                Bmul (s q.1 u.1) (v q.2 u.2)
            else 0) n := by
    calc (∑ m ∈ ((supp.finsupp fun _ => Finset.range (Finsupp.degree n + 1)).filter
            (fun m => Finsupp.degree m = Finsupp.degree n)), (W m).coeff n • out l m)
        = ∑ m ∈ ((supp.finsupp fun _ => Finset.range (Finsupp.degree n + 1)).filter
            (fun m => Finsupp.degree m = Finsupp.degree n)),
            ∑ q ∈ LPairs, (W m).coeff n •
              (if ∀ j, Odd (theta j) → m j ≤ 1 then
                ∑ u ∈ Finset.antidiagonal m,
                  bulkKoszulSign theta (u.1.toMultiset.sort (· ≤ ·) ++ u.2.toMultiset.sort (· ≤ ·)).get •
                    Bmul (s q.1 u.1) (v q.2 u.2)
                else 0) :=
          Finset.sum_congr rfl fun m hm => by rw [hout_eq m hm, Finset.smul_sum]
      _ = ∑ q ∈ LPairs, ∑ m ∈ ((supp.finsupp fun _ => Finset.range (Finsupp.degree n + 1)).filter
            (fun m => Finsupp.degree m = Finsupp.degree n)),
            (W m).coeff n •
              (if ∀ j, Odd (theta j) → m j ≤ 1 then
                ∑ u ∈ Finset.antidiagonal m,
                  bulkKoszulSign theta (u.1.toMultiset.sort (· ≤ ·) ++ u.2.toMultiset.sort (· ≤ ·)).get •
                    Bmul (s q.1 u.1) (v q.2 u.2)
                else 0) := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun q _ => (finiteSliceRestrictionCoefficient_def _ _ _ _).symm
  show (∑ m ∈ ((supp.finsupp fun _ => Finset.range (Finsupp.degree n + 1)).filter
        (fun m => Finsupp.degree m = Finsupp.degree n)), (W m).coeff n • out l m) = _
  rw [hswap]
  refine Finset.sum_congr rfl fun q hpair => ?_
  rw [finiteSliceRestrictionCoefficient_koszulConv p degK theta hp c hq Bmul (s q.1) (v q.2) n]

  rw [ite_eq_left hvalid]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [bulkKoszulSign_sort_append, bulkCrossExp_eq_koszulExponent degK p hp]
  rcases Nat.even_or_odd (koszulExponent p u.1 u.2) with ⟨k, hk⟩ | ⟨k, hk⟩
  · rw [hk, ← two_mul, pow_mul, pow_mul]
    simp [c, Bmul]
  · rw [hk, pow_succ, pow_succ, pow_mul, pow_mul]
    simp [c, Bmul, Units.neg_smul]

end HodgeAtoms
