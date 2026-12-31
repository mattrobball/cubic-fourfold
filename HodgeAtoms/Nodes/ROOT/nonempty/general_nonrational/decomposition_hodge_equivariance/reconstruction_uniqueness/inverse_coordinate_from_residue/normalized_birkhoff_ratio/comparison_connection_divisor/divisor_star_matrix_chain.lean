module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.loop_bulk_substitution
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.star
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_divisor_derivative.divisor_prime
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.euler_weight_op
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
public import TauCeti.RingTheory.SuperMvPowerSeries.Derivative
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.LinearAlgebra.Matrix.Notation
public import TauCeti.RingTheory.HahnSeries.Map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_connection_bulk.loop_left_deriv_chain
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_connection_divisor.blowup_curve_weight_chain
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.koszul
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.koszul.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.signs
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.star_sum
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.sign.api
import HodgeAtoms.Nodes.«def».iritani.fourier_left_bulk_coefficient.api
import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.coefficients
import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.graded
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.loop_substitution_ring
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.loop_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign.api
import TauCeti.Algebra.Polynomial.Laurent.Coeff
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finsupp.Multiset

public noncomputable section

open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped BigOperators Classical
open TauCeti

namespace HodgeAtoms

set_option quotPrecheck false

local notation "A∞" => LaurentSeries (LaurentPolynomial ℂ)
local notation "𝒮(" p "," e "," A ")" => TauCeti.NovikovSeries
  (TauCeti.SuperMvPowerSeries p (AlgHom.id A A)) _ e

/-- Coefficient formula, `z = 0` support, Laurent lower bound, and decomposition finiteness for a
list product of `z = 0`-supported elements of `RW`. -/
theorem divisorStarMatrix_listProd_coeff
    {Λ K : Type} [AddCommGroup Λ] [Fintype K] [LinearOrder K]
    (Wdeg : AddSubmonoid Λ) (eW : Wdeg →+ ℝ)
    (hpos : ∀ d : Wdeg, d ≠ 0 → 0 < eW d) (hfin_eW : ∀ c : ℝ, {d : Wdeg | eW d < c}.Finite)
    (p : K → ZMod 2) (degK : K → ℤ) (hp : ∀ i, Odd (degK i) ↔ p i = 1)
    (fs : List (𝒮(p, eW, A∞)))
    (hfs : ∀ f ∈ fs, ∀ d m k z, z ≠ 0 → ((((f.coeff d).coeff m).coeff k).coeff z) = 0) :
    let RW := 𝒮(p, eW, A∞)
    let coefW (x : RW) d m k z := (((x.coeff d).coeff m).coeff k).coeff z
    let elemRW (f : RW) (x : (Λ × ℤ) × (K →₀ ℕ)) : ℂ :=
      if h : x.1.1 ∈ Wdeg then coefW f ⟨x.1.1, h⟩ x.2 x.1.2 0 else 0
    (∀ d m k z, z ≠ 0 → coefW fs.prod d m k z = 0) ∧
    (∀ (d : Wdeg) (m : K →₀ ℕ), ∃ lo : ℤ, ∀ k < lo, ∀ ΛL : List ((Λ × ℤ) × (K →₀ ℕ)),
      ΛL.length = fs.length → ΛL.sum = ((d.val, k), m) →
      (∀ r ∈ ΛL.zip fs, elemRW r.2 r.1 ≠ 0) → False) ∧
    (∀ (d : Wdeg) (m : K →₀ ℕ) (k : ℤ), {ΛL : List ((Λ × ℤ) × (K →₀ ℕ)) |
      ΛL.length = fs.length ∧ ΛL.sum = ((d.val, k), m) ∧
      ∀ r ∈ ΛL.zip fs, elemRW r.2 r.1 ≠ 0}.Finite) ∧
    (∀ d m k, OddSquarefree p m →
      coefW fs.prod d m k 0 =
        ∑ᶠ ΛL : List ((Λ × ℤ) × (K →₀ ℕ)),
          if ΛL.length = fs.length ∧ ΛL.sum = ((d.val, k), m) then
            ((bulkKoszulSign degK ((ΛL.flatMap fun x => x.2.toMultiset.sort (· ≤ ·)).get) : ℤ) : ℂ) *
              ((ΛL.zip fs).map fun r => elemRW r.2 r.1).prod
          else 0) := by
  intro RW coefW elemRW
  have hsq_iff : ∀ u' : K →₀ ℕ, OddSquarefree p u' ↔ ∀ i, Odd (degK i) → u' i ≤ 1 := fun u' => by
    rw [TauCeti.oddSquarefree_iff]
    exact forall_congr' fun i => ⟨fun h hi => h ((hp i).mp hi), fun h hi => h ((hp i).mpr hi)⟩
  have hkoszul_eq : ∀ u' v' : K →₀ ℕ, koszulExponent p u' v' = bulkCrossExp degK u' v' := fun u' v' => by
    rw [koszulExponent_apply, bulkCrossExp_def]
    refine Finsupp.sum_congr fun i _ => ?_
    rw [Finsupp.mul_sum]
    refine Finsupp.sum_congr fun j _ => ?_
    by_cases h1 : j < i ∧ p i = 1 ∧ p j = 1
    · have h2 : Odd (degK i) ∧ Odd (degK j) ∧ j < i := ⟨(hp i).mpr h1.2.1, (hp j).mpr h1.2.2, h1.1⟩
      rw [ite_eq_left h1, ite_eq_left h2, mul_comm]
    · have h2 : ¬ (Odd (degK i) ∧ Odd (degK j) ∧ j < i) := fun h =>
        h1 ⟨h.2.2, (hp i).mp h.1, (hp j).mp h.2.1⟩
      rw [ite_eq_right h1, ite_eq_right h2, mul_zero]
  have hmul_z0 : ∀ (x y : RW),
      (∀ d m k z, z ≠ 0 → coefW x d m k z = 0) →
      (∀ d m k z, z ≠ 0 → coefW y d m k z = 0) →
      ∀ d m k z, z ≠ 0 → coefW (x * y) d m k z = 0 := by
    intro x y hx hy d m k z hz
    dsimp only [coefW]
    let sD := (finite_add_eq_of_energy hpos hfin_eW d).toFinset
    rw [NovikovSeries.coeff_mul_eq_sum (s := sD)
      (fun q hq => (Set.Finite.mem_toFinset _).mp hq)
      (fun u' v' huv _ _ => (Set.Finite.mem_toFinset _).mpr huv),
      superCoeff_sum, HahnSeries.coeff_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun q _ => ?_
    by_cases hsq : OddSquarefree p m
    · rw [SuperMvPowerSeries.coeff_mul _ _ hsq, HahnSeries.coeff_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
      simp only [show ∀ n : ℕ, (AlgHom.id A∞ A∞) ^ n = AlgHom.id A∞ A∞ from fun n => one_pow n, AlgHom.id_apply]
      refine Finset.sum_eq_zero fun mm _ => ?_
      have hterm0 : ((((x.coeff q.1).coeff mm.1 * (y.coeff q.2).coeff mm.2).coeff k)).coeff z = 0 := by
        rw [HahnSeries.coeff_mul, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
        refine Finset.sum_eq_zero fun kk _ => ?_
        rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum]
        refine Finset.sum_eq_zero fun ab _ => ?_
        rw [Finsupp.sum]
        refine Finset.sum_eq_zero fun bc _ => ?_
        by_cases hsum : ab + bc = z
        · rw [ite_eq_left hsum]
          by_cases hab0 : ab = 0
          · have hbc0 : bc ≠ 0 := by omega
            have h0 := hy q.2 mm.2 kk.2 bc hbc0
            dsimp only [coefW] at h0; rw [h0, mul_zero]
          · have h0 := hx q.1 mm.1 kk.1 ab hab0
            dsimp only [coefW] at h0; rw [h0, zero_mul]
        · rw [ite_eq_right hsum]
      rcases Int.units_eq_one_or ((-1 : ℤˣ) ^ koszulExponent p mm.1 mm.2) with hu | hu
      · rw [hu, one_smul]; exact hterm0
      · rw [hu, Units.neg_smul, one_smul, HahnSeries.coeff_neg, AddMonoidAlgebra.coeff_neg,
          Finsupp.neg_apply, hterm0, neg_zero]
    · rw [SuperMvPowerSeries.coeff_eq_zero_of_not_oddSquarefree _ hsq, HahnSeries.coeff_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  have hcross_flatMap : ∀ (m₁ : K →₀ ℕ) (ΛL' : List ((Λ × ℤ) × (K →₀ ℕ))),
      monomialCrossCount degK (m₁.toMultiset.sort (· ≤ ·))
        (ΛL'.flatMap fun x => x.2.toMultiset.sort (· ≤ ·)) =
        koszulExponent p m₁ ΛL'.sum.2 := by
    intro m₁ ΛL'
    rw [hkoszul_eq]
    induction ΛL' with
    | nil =>
      simp only [List.flatMap_nil, List.sum_nil, Prod.snd_zero]
      rw [monomialCrossCount_def, bulkCrossExp_def]; simp
    | cons y rest ih =>
      simp only [List.flatMap_cons, List.sum_cons, Prod.snd_add]
      have hcc_app : ∀ (u v₁ v₂ : List K),
          monomialCrossCount degK u (v₁ ++ v₂) =
            monomialCrossCount degK u v₁ + monomialCrossCount degK u v₂ := by
        intro u v₁ v₂
        rw [monomialCrossCount_def, monomialCrossCount_def, monomialCrossCount_def]
        induction u with
        | nil => simp
        | cons x xs ihu =>
          rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
            List.map_cons, List.sum_cons, List.countP_append, ihu]; ring
      have hce_add : ∀ (a b₁ b₂ : K →₀ ℕ),
          bulkCrossExp degK a (b₁ + b₂) = bulkCrossExp degK a b₁ + bulkCrossExp degK a b₂ := by
        intro a b₁ b₂
        rw [bulkCrossExp_def, bulkCrossExp_def, bulkCrossExp_def, ← Finsupp.sum_add]
        refine Finsupp.sum_congr fun i _ => ?_
        rw [Finsupp.sum_add_index' (by intro j; simp)
          (by intro j e₁ e₂; split_ifs <;> ring), mul_add]
      rw [hcc_app, bulkCrossList_sort_eq, ih, hce_add]
  have hHahn_low : ∀ x : A∞, ∃ lo : ℤ, ∀ k₁ < lo, x.coeff k₁ = 0 := by
    intro x
    by_cases hs : x.support.Nonempty
    · refine ⟨(HahnSeries.isWF_support x).min hs, fun k₁ hk₁ => ?_⟩
      by_contra hne
      exact (not_lt_of_ge ((HahnSeries.isWF_support x).min_le hs ((HahnSeries.mem_support x k₁).mpr hne))) hk₁
    · refine ⟨0, fun k₁ _ => ?_⟩
      by_contra hne
      have hmem : k₁ ∈ x.support := (HahnSeries.mem_support x k₁).mpr hne
      rw [Set.not_nonempty_iff_eq_empty.mp hs] at hmem
      exact Set.notMem_empty k₁ hmem
  have hprod_list : ∀ (fs : List RW),
      (∀ f ∈ fs, ∀ d m k z, z ≠ 0 → coefW f d m k z = 0) →
      (∀ d m k z, z ≠ 0 → coefW fs.prod d m k z = 0) ∧
      (∀ (d : Wdeg) (m : K →₀ ℕ), ∃ lo : ℤ, ∀ k < lo, ∀ ΛL : List ((Λ × ℤ) × (K →₀ ℕ)),
        ΛL.length = fs.length → ΛL.sum = ((d.val, k), m) →
        (∀ r ∈ ΛL.zip fs, elemRW r.2 r.1 ≠ 0) → False) ∧
      (∀ (d : Wdeg) (m : K →₀ ℕ) (k : ℤ), {ΛL : List ((Λ × ℤ) × (K →₀ ℕ)) |
        ΛL.length = fs.length ∧ ΛL.sum = ((d.val, k), m) ∧
        ∀ r ∈ ΛL.zip fs, elemRW r.2 r.1 ≠ 0}.Finite) ∧
      (∀ d m k, OddSquarefree p m →
        coefW fs.prod d m k 0 =
          ∑ᶠ ΛL : List ((Λ × ℤ) × (K →₀ ℕ)),
            if ΛL.length = fs.length ∧ ΛL.sum = ((d.val, k), m) then
              ((bulkKoszulSign degK ((ΛL.flatMap fun x => x.2.toMultiset.sort (· ≤ ·)).get) : ℤ) : ℂ) *
                ((ΛL.zip fs).map fun r => elemRW r.2 r.1).prod
            else 0) := by
    intro fs
    induction fs with
    | nil =>
      intro _
      have h1_z0 : ∀ d m k z, z ≠ 0 → coefW (1 : RW) d m k z = 0 := by
        intro d m k z hz
        dsimp only [coefW]
        rw [NovikovSeries.coeff_one]
        by_cases hd : d = 0
        · rw [ite_eq_left hd, SuperMvPowerSeries.coeff_one]
          by_cases hm : m = 0
          · rw [ite_eq_left hm, HahnSeries.coeff_one]
            by_cases hk : k = 0
            · rw [ite_eq_left hk]
              change (1 : LaurentPolynomial ℂ).coeff z = 0
              rw [← map_one (LaurentPolynomial.C : ℂ →+* LaurentPolynomial ℂ),
                LaurentPolynomial.C_apply, ite_eq_right hz]
            · rw [ite_eq_right hk, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
          · rw [ite_eq_right hm, HahnSeries.coeff_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
        · rw [ite_eq_right hd, SuperMvPowerSeries.coeff_zero, HahnSeries.coeff_zero,
            AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      refine ⟨h1_z0, ?_, ?_, ?_⟩
      · intro d m
        refine ⟨0, fun k hk ΛL hlen hsum _ => ?_⟩
        cases ΛL with
        | nil =>
          simp only [List.sum_nil] at hsum
          have hk0 : (0 : ℤ) = k := congrArg (fun p : (Λ × ℤ) × (K →₀ ℕ) => p.1.2) hsum
          omega
        | cons _ _ => simp at hlen
      · intro d m k
        exact (Set.finite_singleton ([] : List ((Λ × ℤ) × (K →₀ ℕ)))).subset fun ΛL hΛ => by
          cases ΛL with
          | nil => exact Set.mem_singleton _
          | cons _ _ => exact absurd hΛ.1 (by simp)
      · intro d m k _
        rw [List.prod_nil,
          finsum_eq_single _ ([] : List ((Λ × ℤ) × (K →₀ ℕ)))
            (fun ΛL hne => ite_eq_right (fun h => hne (List.eq_nil_of_length_eq_zero h.1)))]
        simp only [List.length_nil, List.sum_nil, List.zip_nil_left,
          List.map_nil, List.prod_nil, true_and, mul_one]
        have hnil : bulkKoszulSign degK
            ((List.flatMap (fun x : (Λ × ℤ) × (K →₀ ℕ) => x.2.toMultiset.sort (· ≤ ·)) []).get) = 1 :=
          bulkKoszulSign_empty degK _
        rw [hnil, Int.cast_one]
        dsimp only [coefW]; rw [NovikovSeries.coeff_one]
        by_cases hd : d = 0
        · subst hd; rw [ite_eq_left rfl, SuperMvPowerSeries.coeff_one]
          by_cases hm : m = 0
          · subst hm; rw [ite_eq_left rfl, HahnSeries.coeff_one]
            by_cases hk : k = 0
            · subst hk
              have h00 : (0 : (Λ × ℤ) × (K →₀ ℕ)) = ((↑(0 : Wdeg), 0), 0) := rfl
              rw [ite_eq_left (c := (0 : ℤ) = 0) rfl, ite_eq_left h00,
                ← map_one (LaurentPolynomial.C : ℂ →+* LaurentPolynomial ℂ),
                LaurentPolynomial.C_apply, ite_eq_left rfl]
            · rw [ite_eq_right hk, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply,
                ite_eq_right (fun h => hk (congrArg (fun p : (Λ × ℤ) × (K →₀ ℕ) => p.1.2) h).symm)]
          · rw [ite_eq_right hm, HahnSeries.coeff_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply,
              ite_eq_right (fun h => hm (congrArg Prod.snd h).symm)]
        · rw [ite_eq_right hd, SuperMvPowerSeries.coeff_zero, HahnSeries.coeff_zero,
            AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply,
            ite_eq_right (fun h => hd (Subtype.ext (congrArg (fun p : (Λ × ℤ) × (K →₀ ℕ) => p.1.1) h).symm))]
    | cons f rest ih =>
      intro hfs_z0
      have hf_z0 : ∀ d m k z, z ≠ 0 → coefW f d m k z = 0 := hfs_z0 f (List.mem_cons_self ..)
      obtain ⟨hrest_z0, hrest_low, hrest_fin, hrest_eq⟩ :=
        ih (fun g hg => hfs_z0 g (List.mem_cons_of_mem f hg))
      have hprod_z0 : ∀ d m k z, z ≠ 0 → coefW (f :: rest).prod d m k z = 0 := by
        rw [List.prod_cons]; exact hmul_z0 f rest.prod hf_z0 hrest_z0
      have hsum_mem : ∀ (L : List ((Λ × ℤ) × (K →₀ ℕ))) (gs : List RW),
          L.length = gs.length → (∀ r ∈ L.zip gs, elemRW r.2 r.1 ≠ 0) → L.sum.1.1 ∈ Wdeg := by
        intro L gs
        induction L generalizing gs with
        | nil => intro _ _; exact Wdeg.zero_mem
        | cons x xs ihL =>
          cases gs with
          | nil => intro hlen; simp at hlen
          | cons g gs' =>
            intro hlen hne
            have hx : elemRW g x ≠ 0 := hne (x, g) (by simp)
            have hx_mem : x.1.1 ∈ Wdeg := by by_contra hnm; exact hx (dite_eq_right hnm)
            have hxs_mem : xs.sum.1.1 ∈ Wdeg := ihL gs' (by simpa using hlen)
              (fun r hr => hne r (by simp [hr]))
            simp only [List.sum_cons, Prod.fst_add]; exact Wdeg.add_mem hx_mem hxs_mem
      have hf_low : ∀ (d₁ : Wdeg) (m₁ : K →₀ ℕ), ∃ lo : ℤ, ∀ k₁ < lo,
          (((f.coeff d₁).coeff m₁).coeff k₁) = 0 := fun d₁ m₁ => hHahn_low ((f.coeff d₁).coeff m₁)
      have hcons_low : ∀ (d : Wdeg) (m : K →₀ ℕ), ∃ lo : ℤ, ∀ k < lo, ∀ ΛL : List ((Λ × ℤ) × (K →₀ ℕ)),
          ΛL.length = (f :: rest).length → ΛL.sum = ((d.val, k), m) →
          (∀ r ∈ ΛL.zip (f :: rest), elemRW r.2 r.1 ≠ 0) → False := by
        intro d m
        let sD := (finite_add_eq_of_energy hpos hfin_eW d).toFinset
        let lo1 (d₁ : Wdeg) (m₁ : K →₀ ℕ) : ℤ := (hf_low d₁ m₁).choose
        let lo2 (d₂ : Wdeg) (m₂ : K →₀ ℕ) : ℤ := (hrest_low d₂ m₂).choose
        let P := sD ×ˢ Finset.HasAntidiagonal.antidiagonal m
        let lo : ℤ := if hP : P.Nonempty then P.inf' hP (fun q => lo1 q.1.1 q.2.1 + lo2 q.1.2 q.2.2) else 0
        refine ⟨lo, fun k hk ΛL hlen hsum hne => ?_⟩
        cases ΛL with
        | nil => simp at hlen
        | cons x ΛL' =>
          have hlen' : ΛL'.length = rest.length := by simpa using hlen
          have hx_ne : elemRW f x ≠ 0 := hne (x, f) (by simp)
          have hrest_ne : ∀ r ∈ ΛL'.zip rest, elemRW r.2 r.1 ≠ 0 := fun r hr => hne r (by simp [hr])
          have hx_mem : x.1.1 ∈ Wdeg := by by_contra hnm; exact hx_ne (dite_eq_right hnm)
          have hrest_mem : ΛL'.sum.1.1 ∈ Wdeg := hsum_mem ΛL' rest hlen' hrest_ne
          have hdd : (⟨x.1.1, hx_mem⟩ : Wdeg) + ⟨ΛL'.sum.1.1, hrest_mem⟩ = d :=
            Subtype.ext (congrArg (fun p : (Λ × ℤ) × (K →₀ ℕ) => p.1.1) hsum)
          have hmm : x.2 + ΛL'.sum.2 = m := congrArg Prod.snd hsum
          have hkk : x.1.2 + ΛL'.sum.1.2 = k := by simpa [List.sum_cons] using congrArg (fun p : (Λ × ℤ) × (K →₀ ℕ) => p.1.2) hsum
          have hqP : ((⟨x.1.1, hx_mem⟩, ⟨ΛL'.sum.1.1, hrest_mem⟩), (x.2, ΛL'.sum.2)) ∈ P :=
            Finset.mem_product.mpr ⟨(Set.Finite.mem_toFinset _).mpr hdd, Finset.HasAntidiagonal.mem_antidiagonal.mpr hmm⟩
          have hlo_le : lo ≤ lo1 ⟨x.1.1, hx_mem⟩ x.2 + lo2 ⟨ΛL'.sum.1.1, hrest_mem⟩ ΛL'.sum.2 := by
            dsimp only [lo]; rw [dite_eq_left ⟨_, hqP⟩]
            exact Finset.inf'_le (f := fun q : (Wdeg × Wdeg) × ((K →₀ ℕ) × (K →₀ ℕ)) =>
              lo1 q.1.1 q.2.1 + lo2 q.1.2 q.2.2) hqP
          have hge1 : lo1 ⟨x.1.1, hx_mem⟩ x.2 ≤ x.1.2 := by
            by_contra hlt; dsimp only [lo1] at hlt
            have h0 := (hf_low ⟨x.1.1, hx_mem⟩ x.2).choose_spec x.1.2 (by omega)
            apply hx_ne; dsimp only [elemRW]; rw [dite_eq_left hx_mem]
            dsimp only [coefW]; rw [h0, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
          have hge2 : lo2 ⟨ΛL'.sum.1.1, hrest_mem⟩ ΛL'.sum.2 ≤ ΛL'.sum.1.2 := by
            by_contra hlt; dsimp only [lo2] at hlt
            exact (hrest_low ⟨ΛL'.sum.1.1, hrest_mem⟩ ΛL'.sum.2).choose_spec ΛL'.sum.1.2 (by omega)
              ΛL' hlen' (Prod.ext (Prod.ext rfl rfl) rfl) hrest_ne
          omega
      have hcons_fin : ∀ (d : Wdeg) (m : K →₀ ℕ) (k : ℤ), {ΛL : List ((Λ × ℤ) × (K →₀ ℕ)) |
          ΛL.length = (f :: rest).length ∧ ΛL.sum = ((d.val, k), m) ∧
          ∀ r ∈ ΛL.zip (f :: rest), elemRW r.2 r.1 ≠ 0}.Finite := by
        intro d m k
        let sD := (finite_add_eq_of_energy hpos hfin_eW d).toFinset
        let lo1 (d₁ : Wdeg) (m₁ : K →₀ ℕ) : ℤ := (hf_low d₁ m₁).choose
        let lo2 (d₂ : Wdeg) (m₂ : K →₀ ℕ) : ℤ := (hrest_low d₂ m₂).choose
        let Sbig : Finset (List ((Λ × ℤ) × (K →₀ ℕ))) :=
          sD.biUnion fun dd => (Finset.HasAntidiagonal.antidiagonal m).biUnion fun mm =>
            (Finset.Icc (lo1 dd.1 mm.1) (k - lo2 dd.2 mm.2)).biUnion fun k₁ =>
              (hrest_fin dd.2 mm.2 (k - k₁)).toFinset.image fun ΛL' => ((dd.1.val, k₁), mm.1) :: ΛL'
        refine Sbig.finite_toSet.subset fun ΛL hΛ => ?_
        cases ΛL with
        | nil => exact absurd hΛ.1 (by simp)
        | cons x ΛL' =>
          have hlen' : ΛL'.length = rest.length := by simpa using hΛ.1
          have hx_ne : elemRW f x ≠ 0 := hΛ.2.2 (x, f) (by simp)
          have hrest_ne : ∀ r ∈ ΛL'.zip rest, elemRW r.2 r.1 ≠ 0 := fun r hr => hΛ.2.2 r (by simp [hr])
          have hx_mem : x.1.1 ∈ Wdeg := by by_contra hnm; exact hx_ne (dite_eq_right hnm)
          have hrest_mem : ΛL'.sum.1.1 ∈ Wdeg := hsum_mem ΛL' rest hlen' hrest_ne
          have hdd : (⟨x.1.1, hx_mem⟩ : Wdeg) + ⟨ΛL'.sum.1.1, hrest_mem⟩ = d :=
            Subtype.ext (congrArg (fun p : (Λ × ℤ) × (K →₀ ℕ) => p.1.1) hΛ.2.1)
          have hmm : x.2 + ΛL'.sum.2 = m := congrArg Prod.snd hΛ.2.1
          have hkk : x.1.2 + ΛL'.sum.1.2 = k := by simpa [List.sum_cons] using congrArg (fun p : (Λ × ℤ) × (K →₀ ℕ) => p.1.2) hΛ.2.1
          have hge1 : lo1 ⟨x.1.1, hx_mem⟩ x.2 ≤ x.1.2 := by
            by_contra hlt; dsimp only [lo1] at hlt
            have h0 := (hf_low ⟨x.1.1, hx_mem⟩ x.2).choose_spec x.1.2 (by omega)
            apply hx_ne; dsimp only [elemRW]; rw [dite_eq_left hx_mem]
            dsimp only [coefW]; rw [h0, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
          have hge2 : lo2 ⟨ΛL'.sum.1.1, hrest_mem⟩ ΛL'.sum.2 ≤ ΛL'.sum.1.2 := by
            by_contra hlt; dsimp only [lo2] at hlt
            exact (hrest_low ⟨ΛL'.sum.1.1, hrest_mem⟩ ΛL'.sum.2).choose_spec ΛL'.sum.1.2 (by omega)
              ΛL' hlen' (Prod.ext (Prod.ext rfl rfl) rfl) hrest_ne
          refine Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨(⟨x.1.1, hx_mem⟩, ⟨ΛL'.sum.1.1, hrest_mem⟩),
            (Set.Finite.mem_toFinset _).mpr hdd, Finset.mem_biUnion.mpr ⟨(x.2, ΛL'.sum.2),
            Finset.HasAntidiagonal.mem_antidiagonal.mpr hmm, Finset.mem_biUnion.mpr ⟨x.1.2,
            Finset.mem_Icc.mpr ⟨hge1, by dsimp only; omega⟩, Finset.mem_image.mpr ⟨ΛL', ?_, by cases x with | mk x1 x2 => cases x1; rfl⟩⟩⟩⟩)
          refine (Set.Finite.mem_toFinset _).mpr ⟨hlen', ?_, hrest_ne⟩
          exact Prod.ext (Prod.ext rfl (by dsimp only; omega)) rfl
      refine ⟨hprod_z0, hcons_low, hcons_fin, fun d m k hsq => ?_⟩
      rw [List.prod_cons]
      let sD := (finite_add_eq_of_energy hpos hfin_eW d).toFinset
      let lo1 (d₁ : Wdeg) (m₁ : K →₀ ℕ) : ℤ := (hf_low d₁ m₁).choose
      let lo2 (d₂ : Wdeg) (m₂ : K →₀ ℕ) : ℤ := (hrest_low d₂ m₂).choose
      have hLHS : coefW (f * rest.prod) d m k 0 =
          ∑ dd ∈ sD, ∑ mm ∈ Finset.HasAntidiagonal.antidiagonal m,
            (((-1 : ℤ) ^ koszulExponent p mm.1 mm.2 : ℤ) : ℂ) *
              ∑ k₁ ∈ Finset.Icc (lo1 dd.1 mm.1) (k - lo2 dd.2 mm.2),
                coefW f dd.1 mm.1 k₁ 0 * coefW rest.prod dd.2 mm.2 (k - k₁) 0 := by
        dsimp only [coefW]
        rw [NovikovSeries.coeff_mul_eq_sum (s := sD)
          (fun q hq => (Set.Finite.mem_toFinset _).mp hq)
          (fun u' v' huv _ _ => (Set.Finite.mem_toFinset _).mpr huv),
          superCoeff_sum, HahnSeries.coeff_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
        refine Finset.sum_congr rfl fun dd _ => ?_
        rw [SuperMvPowerSeries.coeff_mul _ _ hsq, HahnSeries.coeff_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
        simp only [show ∀ n : ℕ, (AlgHom.id A∞ A∞) ^ n = AlgHom.id A∞ A∞ from fun n => one_pow n, AlgHom.id_apply]
        refine Finset.sum_congr rfl fun mm hmm => ?_
        have hsq2 : OddSquarefree p mm.2 := by
          rw [hsq_iff]; intro a' ha'; have hle := (hsq_iff m).mp hsq a' ha'
          rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hmm, Finsupp.add_apply] at hle; omega
        have hunit : (((((-1 : ℤˣ) ^ koszulExponent p mm.1 mm.2) •
            (((f.coeff dd.1).coeff mm.1) * ((rest.prod.coeff dd.2).coeff mm.2))).coeff k)).coeff 0 =
            (((-1 : ℤ) ^ koszulExponent p mm.1 mm.2 : ℤ) : ℂ) *
            (((((f.coeff dd.1).coeff mm.1) * ((rest.prod.coeff dd.2).coeff mm.2)).coeff k)).coeff 0 := by
          have hcast : (((((-1 : ℤˣ) ^ koszulExponent p mm.1 mm.2 : ℤˣ) : ℤ) : ℂ)) =
              (((-1 : ℤ) ^ koszulExponent p mm.1 mm.2 : ℤ) : ℂ) := by
            rw [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
          rw [← hcast]
          rcases Int.units_eq_one_or ((-1 : ℤˣ) ^ koszulExponent p mm.1 mm.2) with hu | hu
          · rw [hu, one_smul, Units.val_one, Int.cast_one, one_mul]
          · rw [hu, Units.neg_smul, one_smul, Units.val_neg, Units.val_one, Int.cast_neg,
              Int.cast_one, neg_mul, one_mul, HahnSeries.coeff_neg, AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply]
        rw [hunit]; congr 1
        rw [HahnSeries.coeff_mul, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
        have hmul0 : ∀ k₁ k₂ : ℤ,
            ((((f.coeff dd.1).coeff mm.1).coeff k₁ * ((rest.prod.coeff dd.2).coeff mm.2).coeff k₂)).coeff 0 =
              coefW f dd.1 mm.1 k₁ 0 * coefW rest.prod dd.2 mm.2 k₂ 0 := by
          intro k₁ k₂
          rw [AddMonoidAlgebra.coeff_mul]
          have hsupp1 : ∀ a ∈ (((f.coeff dd.1).coeff mm.1).coeff k₁).coeff.support, a = 0 := by
            intro a ha; by_contra ha0; exact Finsupp.mem_support_iff.mp ha (hf_z0 dd.1 mm.1 k₁ a ha0)
          have hsupp2 : ∀ b ∈ (((rest.prod.coeff dd.2).coeff mm.2).coeff k₂).coeff.support, b = 0 := by
            intro b hb; by_contra hb0; exact Finsupp.mem_support_iff.mp hb (hrest_z0 dd.2 mm.2 k₂ b hb0)
          rw [Finsupp.sum, Finset.sum_eq_single (0 : ℤ)
            (fun a ha ha0 => absurd (hsupp1 a ha) ha0)
            (fun h0 => by
              have hc0 : (((f.coeff dd.1).coeff mm.1).coeff k₁).coeff 0 = 0 := Finsupp.notMem_support_iff.mp h0
              rw [hc0]; simp)]
          rw [Finsupp.sum, Finset.sum_eq_single (0 : ℤ)
            (fun b hb hb0 => absurd (hsupp2 b hb) hb0)
            (fun h0 => by
              have hc0 : (((rest.prod.coeff dd.2).coeff mm.2).coeff k₂).coeff 0 = 0 := Finsupp.notMem_support_iff.mp h0
              rw [hc0]; simp)]
          simp [coefW]
        simp_rw [hmul0]
        symm
        refine Finset.sum_bij_ne_zero (fun k₁ _ _ => (k₁, k - k₁)) ?_ ?_ ?_ (fun _ _ _ => rfl)
        · intro k₁ _ hne
          have hf_ne : coefW f dd.1 mm.1 k₁ 0 ≠ 0 := left_ne_zero_of_mul hne
          have hr_ne : coefW rest.prod dd.2 mm.2 (k - k₁) 0 ≠ 0 := right_ne_zero_of_mul hne
          refine Finset.mem_antidiagonal.mpr ⟨?_, ?_, by omega⟩
          · exact (HahnSeries.mem_support _ _).mpr fun h0 => hf_ne (by dsimp only [coefW]; rw [h0]; rfl)
          · exact (HahnSeries.mem_support _ _).mpr fun h0 => hr_ne (by dsimp only [coefW]; rw [h0]; rfl)
        · intro k₁ _ _ k₁' _ _ h; exact congrArg Prod.fst h
        · intro kk hkk hne
          have h12 : kk.1 + kk.2 = k := (Finset.mem_antidiagonal.mp hkk).2.2
          have hf_ne : coefW f dd.1 mm.1 kk.1 0 ≠ 0 := left_ne_zero_of_mul hne
          have hr_ne : coefW rest.prod dd.2 mm.2 kk.2 0 ≠ 0 := right_ne_zero_of_mul hne
          have hge1 : lo1 dd.1 mm.1 ≤ kk.1 := by
            by_contra hlt; dsimp only [lo1] at hlt
            have h0 := (hf_low dd.1 mm.1).choose_spec kk.1 (by omega)
            exact hf_ne (by dsimp only [coefW]; rw [h0]; rfl)
          have hge2 : lo2 dd.2 mm.2 ≤ kk.2 := by
            by_contra hlt; apply hr_ne
            rw [hrest_eq dd.2 mm.2 kk.2 hsq2]
            refine finsum_eq_zero_of_forall_eq_zero fun ΛL' => ?_
            by_cases hcond : ΛL'.length = rest.length ∧ ΛL'.sum = ((dd.2.val, kk.2), mm.2)
            · rw [ite_eq_left hcond]
              by_cases hall : ∀ r ∈ ΛL'.zip rest, elemRW r.2 r.1 ≠ 0
              · dsimp only [lo2] at hlt
                exact absurd ((hrest_low dd.2 mm.2).choose_spec kk.2 (by omega) ΛL' hcond.1 hcond.2 hall) id
              · push Not at hall; obtain ⟨r, hr, hr0⟩ := hall
                rw [List.prod_eq_zero (List.mem_map.mpr ⟨r, hr, hr0⟩), mul_zero]
            · rw [ite_eq_right hcond]
          refine ⟨kk.1, Finset.mem_Icc.mpr ⟨hge1, by omega⟩, ?_, Prod.ext rfl (by omega)⟩
          have : k - kk.1 = kk.2 := by omega
          rw [this]; exact hne
      rw [hLHS]
      let Sbig : Finset (List ((Λ × ℤ) × (K →₀ ℕ))) :=
        sD.biUnion fun dd => (Finset.HasAntidiagonal.antidiagonal m).biUnion fun mm =>
          (Finset.Icc (lo1 dd.1 mm.1) (k - lo2 dd.2 mm.2)).biUnion fun k₁ =>
            (hrest_fin dd.2 mm.2 (k - k₁)).toFinset.image fun ΛL' => ((dd.1.val, k₁), mm.1) :: ΛL'
      let Rterm (ΛL : List ((Λ × ℤ) × (K →₀ ℕ))) : ℂ :=
        if ΛL.length = (f :: rest).length ∧ ΛL.sum = ((d.val, k), m) then
          ((bulkKoszulSign degK ((ΛL.flatMap fun x => x.2.toMultiset.sort (· ≤ ·)).get) : ℤ) : ℂ) *
            ((ΛL.zip (f :: rest)).map fun r => elemRW r.2 r.1).prod
        else 0
      have hsuppR : Function.support Rterm ⊆ (Sbig : Set _) := by
        intro ΛL hΛ; rw [Function.mem_support] at hΛ
        have hcond : ΛL.length = (f :: rest).length ∧ ΛL.sum = ((d.val, k), m) := by
          by_contra hc; exact hΛ (ite_eq_right hc)
        have hall : ∀ r ∈ ΛL.zip (f :: rest), elemRW r.2 r.1 ≠ 0 := by
          intro r hr h0; apply hΛ; dsimp only [Rterm]
          rw [ite_eq_left hcond, List.prod_eq_zero (List.mem_map.mpr ⟨r, hr, h0⟩), mul_zero]
        cases ΛL with
        | nil => exact absurd hcond.1 (by simp)
        | cons x ΛL' =>
          have hlen' : ΛL'.length = rest.length := by simpa using hcond.1
          have hx_ne : elemRW f x ≠ 0 := hall (x, f) (by simp)
          have hrest_ne : ∀ r ∈ ΛL'.zip rest, elemRW r.2 r.1 ≠ 0 := fun r hr => hall r (by simp [hr])
          have hx_mem : x.1.1 ∈ Wdeg := by by_contra hnm; exact hx_ne (dite_eq_right hnm)
          have hrest_mem : ΛL'.sum.1.1 ∈ Wdeg := hsum_mem ΛL' rest hlen' hrest_ne
          have hdd : (⟨x.1.1, hx_mem⟩ : Wdeg) + ⟨ΛL'.sum.1.1, hrest_mem⟩ = d :=
            Subtype.ext (congrArg (fun p : (Λ × ℤ) × (K →₀ ℕ) => p.1.1) hcond.2)
          have hmm : x.2 + ΛL'.sum.2 = m := congrArg Prod.snd hcond.2
          have hkk : x.1.2 + ΛL'.sum.1.2 = k := by simpa [List.sum_cons] using congrArg (fun p : (Λ × ℤ) × (K →₀ ℕ) => p.1.2) hcond.2
          have hge1 : lo1 ⟨x.1.1, hx_mem⟩ x.2 ≤ x.1.2 := by
            by_contra hlt; dsimp only [lo1] at hlt
            have h0 := (hf_low ⟨x.1.1, hx_mem⟩ x.2).choose_spec x.1.2 (by omega)
            apply hx_ne; dsimp only [elemRW]; rw [dite_eq_left hx_mem]
            dsimp only [coefW]; rw [h0, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
          have hge2 : lo2 ⟨ΛL'.sum.1.1, hrest_mem⟩ ΛL'.sum.2 ≤ ΛL'.sum.1.2 := by
            by_contra hlt; dsimp only [lo2] at hlt
            exact (hrest_low ⟨ΛL'.sum.1.1, hrest_mem⟩ ΛL'.sum.2).choose_spec ΛL'.sum.1.2 (by omega)
              ΛL' hlen' (Prod.ext (Prod.ext rfl rfl) rfl) hrest_ne
          refine Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨(⟨x.1.1, hx_mem⟩, ⟨ΛL'.sum.1.1, hrest_mem⟩),
            (Set.Finite.mem_toFinset _).mpr hdd, Finset.mem_biUnion.mpr ⟨(x.2, ΛL'.sum.2),
            Finset.HasAntidiagonal.mem_antidiagonal.mpr hmm, Finset.mem_biUnion.mpr ⟨x.1.2,
            Finset.mem_Icc.mpr ⟨hge1, by dsimp only; omega⟩, Finset.mem_image.mpr ⟨ΛL',
            (Set.Finite.mem_toFinset _).mpr ⟨hlen', Prod.ext (Prod.ext rfl (by dsimp only; omega)) rfl, hrest_ne⟩,
            by cases x with | mk x1 x2 => cases x1; rfl⟩⟩⟩⟩)
      change _ = ∑ᶠ ΛL, Rterm ΛL
      rw [finsum_eq_sum_of_support_subset Rterm hsuppR]
      have hd1 : Set.PairwiseDisjoint (sD : Set (Wdeg × Wdeg)) (fun dd =>
          (Finset.HasAntidiagonal.antidiagonal m).biUnion fun mm =>
            (Finset.Icc (lo1 dd.1 mm.1) (k - lo2 dd.2 mm.2)).biUnion fun k₁ =>
              (hrest_fin dd.2 mm.2 (k - k₁)).toFinset.image fun ΛL' => ((dd.1.val, k₁), mm.1) :: ΛL') := by
        intro d1 _ d2 _ hne
        change Disjoint _ _; rw [Finset.disjoint_left]; intro ΛL h1 h2
        simp only [Finset.mem_biUnion, Finset.mem_image] at h1 h2
        obtain ⟨_, _, _, _, _, _, rfl⟩ := h1; obtain ⟨_, _, _, _, _, _, h⟩ := h2
        have hd1eq : d2.1 = d1.1 := Subtype.ext (congrArg (fun p : (Λ × ℤ) × (K →₀ ℕ) => p.1.1) (List.cons.inj h).1)
        have hsum1 := (Set.Finite.mem_toFinset _).mp ‹d1 ∈ sD›
        have hsum2 := (Set.Finite.mem_toFinset _).mp ‹d2 ∈ sD›
        have hd2eq : d2.2 = d1.2 := Subtype.ext (by
          have h1' : d1.1.val + d1.2.val = d.val := congrArg Subtype.val hsum1
          have h2' : d2.1.val + d2.2.val = d.val := congrArg Subtype.val hsum2
          rw [Subtype.ext_iff.mp hd1eq] at h2'; exact add_left_cancel (h2'.trans h1'.symm))
        exact hne (Prod.ext hd1eq.symm hd2eq.symm)
      have hd2 : ∀ dd ∈ sD, Set.PairwiseDisjoint (Finset.HasAntidiagonal.antidiagonal m : Set ((K →₀ ℕ) × (K →₀ ℕ)))
          (fun mm => (Finset.Icc (lo1 dd.1 mm.1) (k - lo2 dd.2 mm.2)).biUnion fun k₁ =>
            (hrest_fin dd.2 mm.2 (k - k₁)).toFinset.image fun ΛL' => ((dd.1.val, k₁), mm.1) :: ΛL') := by
        intro dd _ m1 hm1 m2 hm2 hne
        change Disjoint _ _; rw [Finset.disjoint_left]; intro ΛL h1 h2
        simp only [Finset.mem_biUnion, Finset.mem_image] at h1 h2
        obtain ⟨_, _, _, _, rfl⟩ := h1; obtain ⟨_, _, _, _, h⟩ := h2
        have hm1eq : m2.1 = m1.1 := congrArg Prod.snd (List.cons.inj h).1
        have hm2eq : m2.2 = m1.2 := by
          have s1 := Finset.HasAntidiagonal.mem_antidiagonal.mp hm1; have s2 := Finset.HasAntidiagonal.mem_antidiagonal.mp hm2
          rw [hm1eq] at s2; exact add_left_cancel (s2.trans s1.symm)
        exact hne (Prod.ext hm1eq.symm hm2eq.symm)
      have hd3 : ∀ dd ∈ sD, ∀ mm ∈ Finset.HasAntidiagonal.antidiagonal m,
          Set.PairwiseDisjoint (Finset.Icc (lo1 dd.1 mm.1) (k - lo2 dd.2 mm.2) : Set ℤ)
            (fun k₁ => (hrest_fin dd.2 mm.2 (k - k₁)).toFinset.image fun ΛL' => ((dd.1.val, k₁), mm.1) :: ΛL') := by
        intro dd _ mm _ k1 _ k2 _ hne
        change Disjoint _ _; rw [Finset.disjoint_left]; intro ΛL h1 h2
        simp only [Finset.mem_image] at h1 h2
        obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, h⟩ := h2
        exact hne (congrArg (fun p : (Λ × ℤ) × (K →₀ ℕ) => p.1.2) (List.cons.inj h).1).symm
      dsimp only [Sbig]
      rw [Finset.sum_biUnion hd1]
      refine Finset.sum_congr rfl fun dd hdd => ?_
      rw [Finset.sum_biUnion (hd2 dd hdd)]
      refine Finset.sum_congr rfl fun mm hmm => ?_
      have hsq2 : OddSquarefree p mm.2 := by
        rw [hsq_iff]; intro a' ha'; have hle := (hsq_iff m).mp hsq a' ha'
        rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hmm, Finsupp.add_apply] at hle; omega
      rw [Finset.sum_biUnion (hd3 dd hdd mm hmm), Finset.mul_sum]
      refine Finset.sum_congr rfl fun k₁ _ => ?_
      rw [hrest_eq dd.2 mm.2 (k - k₁) hsq2]
      rw [finsum_eq_sum_of_support_subset _ (s := (hrest_fin dd.2 mm.2 (k - k₁)).toFinset) (fun ΛL' hΛ' => by
        rw [Function.mem_support] at hΛ'
        have hcond : ΛL'.length = rest.length ∧ ΛL'.sum = ((dd.2.val, k - k₁), mm.2) := by
          by_contra hc; exact hΛ' (ite_eq_right hc)
        refine (Set.Finite.mem_toFinset _).mpr ⟨hcond.1, hcond.2, fun r hr h0 => hΛ' ?_⟩
        rw [ite_eq_left hcond, List.prod_eq_zero (List.mem_map.mpr ⟨r, hr, h0⟩), mul_zero])]
      rw [Finset.sum_image (fun _ _ _ _ h => (List.cons.inj h).2), Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ΛL' hΛ' => ?_
      obtain ⟨hlen', hsum', _⟩ := (Set.Finite.mem_toFinset _).mp hΛ'
      have hcond1 : ΛL'.length = rest.length ∧ ΛL'.sum = ((dd.2.val, k - k₁), mm.2) := ⟨hlen', hsum'⟩
      have hcond2 : (((dd.1.val, k₁), mm.1) :: ΛL').length = (f :: rest).length ∧
          (((dd.1.val, k₁), mm.1) :: ΛL').sum = ((d.val, k), m) := by
        refine ⟨by simp [hlen'], ?_⟩
        rw [List.sum_cons, hsum']
        refine Prod.ext (Prod.ext ?_ (show k₁ + (k - k₁) = k by omega)) (Finset.HasAntidiagonal.mem_antidiagonal.mp hmm)
        exact congrArg Subtype.val ((Set.Finite.mem_toFinset _).mp hdd)
      dsimp only [Rterm]
      rw [ite_eq_left hcond1, ite_eq_left hcond2]
      simp only [List.zip_cons_cons, List.map_cons, List.prod_cons]
      have hflat : bulkKoszulSign degK
          ((List.flatMap (fun x : (Λ × ℤ) × (K →₀ ℕ) => x.2.toMultiset.sort (· ≤ ·)) (((dd.1.val, k₁), mm.1) :: ΛL')).get) =
          bulkKoszulSign degK
            (((mm.1.toMultiset.sort (· ≤ ·)) ++
              List.flatMap (fun x : (Λ × ℤ) × (K →₀ ℕ) => x.2.toMultiset.sort (· ≤ ·)) ΛL').get) := rfl
      rw [hflat, bulkKoszulSign_append_get, bulkKoszulSign_sort_get, one_mul, hcross_flatMap, hsum']
      have helem_f : elemRW f ((dd.1.val, k₁), mm.1) = coefW f dd.1 mm.1 k₁ 0 := by
        dsimp only [elemRW]; rw [dite_eq_left dd.1.2]
      rw [helem_f, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]; ring
  exact hprod_list fs hfs

/-- Chain rule for the divisor quantum-product matrix `MD(τ)` under loop bulk substitution `σ`:
if `σ` maps the coordinate series `τ_slice_RW` of `τ_slice` to `τ_target_RW` of `τ_target`,
then `MD_slice.map σ + ∑ a, J_div a * (M_slice a).map σ = MD_target`. -/
theorem divisorStarMatrix_subst_chain
    (Y : SmoothProjectiveComplexVariety)
    {Λ K : Type} [AddCommGroup Λ] [Fintype K] [LinearOrder K]
    (Wdeg : AddSubmonoid Λ) (eW : Wdeg →+ ℝ)
    (hpos : ∀ d : Wdeg, d ≠ 0 → 0 < eW d) (hfin_eW : ∀ c : ℝ, {d : Wdeg | eW d < c}.Finite)
    (p : K → ZMod 2) (degK : K → ℤ) (hp : ∀ i, Odd (degK i) ↔ p i = 1)
    (ex : effectiveNumericalCurveClasses Y.structureMap → Λ × ℤ)
    (hexMem : ∀ dd, (ex dd).1 ∈ Wdeg)
    (ch : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    {N : ℕ} (b : Module.Basis (Fin N) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (deg : Fin N → ℕ)
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (wt : (Λ × ℤ) →+ ℂ) (curveWt : Wdeg →+ ℂ)
    (hcurveWt : ∀ (d : Wdeg) (k : ℤ), wt (d.val, k) = curveWt d)
    (ξ : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (u : K → 𝒮(p, eW, LaurentSeries ℂ))
    (hu : ∀ i, ((u i).coeff 0).coeff 0 = 0)
    (hpar_u : ∀ i d m, ((u i).coeff d).coeff m ≠ 0 → (oddDegree p m : ZMod 2) = p i)
    (σ : 𝒮(p, eW, A∞) →+* 𝒮(p, eW, A∞))
    (hσ : ∀ f, IsLoopBulkSubstitution p eW u f (σ f))
    (D_L : K → 𝒮(p, eW, A∞) →ₗ[A∞] 𝒮(p, eW, A∞))
    (hDL : ∀ (a : K) (x : 𝒮(p, eW, A∞)) (d : Wdeg),
      (D_L a x).coeff d =
        if p a = 1 then
          SuperMvPowerSeries.twist p (AlgHom.id A∞ A∞)
            (SuperMvPowerSeries.pderiv p (AlgHom.id A∞ A∞) a (x.coeff d))
        else SuperMvPowerSeries.pderiv p (AlgHom.id A∞ A∞) a (x.coeff d))
    (W : K → 𝒮(p, eW, A∞))
    (hW_coeff : ∀ i d m, ((W i).coeff d).coeff m =
      HahnSeries.mapRingHom (LaurentPolynomial.C : ℂ →+* LaurentPolynomial ℂ)
        (((u i).coeff d).coeff m))
    (τ_slice τ_target : (Λ × ℤ) → (K →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (hτ_slice_supp : ∀ l m, l.1 ∉ Wdeg → τ_slice l m = 0)
    (hτ_target_supp : ∀ l m, l.1 ∉ Wdeg → τ_target l m = 0)
    (hfin_M_slice : ∀ (a : K) (l : Λ × ℤ) (m : K →₀ ℕ),
      {s : effectiveNumericalCurveClasses Y.structureMap × ((Λ × ℤ) × (K →₀ ℕ)) ×
          List ((Λ × ℤ) × (K →₀ ℕ)) |
        (ex s.1, 0) + s.2.1 + s.2.2.sum = (l, m) ∧
        τ_slice s.2.1.1 (s.2.1.2 + Finsupp.single a 1) ≠ 0 ∧
        ∀ y ∈ s.2.2, τ_slice y.1 y.2 ≠ 0}.Finite)
    (hlow_M_slice : ∀ (a : K) (o α : Fin N) (d : Wdeg) (m : K →₀ ℕ),
      ∃ low : ℤ, ∀ k < low,
        ∀ (dd : effectiveNumericalCurveClasses Y.structureMap)
          (φ : (Λ × ℤ) × (K →₀ ℕ)) (Λ₁ : List ((Λ × ℤ) × (K →₀ ℕ)))
          (P₁ : Fin N →₀ ℕ) (i₀ : Fin N),
          (ex dd, 0) + φ + Λ₁.sum = ((d.val, k), m) →
          (P₁.toMultiset.sort (· ≤ ·)).length = Λ₁.length →
          τ_slice φ.1 (φ.2 + Finsupp.single a 1) ≠ 0 →
          (∀ y ∈ Λ₁, τ_slice y.1 y.2 ≠ 0) →
          b.repr (bulkProdOrd Y b (fun r => decide (deg r % 2 = 1)) B cor
            (b i₀) (decide (deg i₀ % 2 = 1)) (b α) dd P₁) o ≠ 0 → False)
    (hfin_MD_slice : ∀ (l : Λ × ℤ) (m : K →₀ ℕ),
      {s : effectiveNumericalCurveClasses Y.structureMap × ((Λ × ℤ) × (K →₀ ℕ)) ×
          List ((Λ × ℤ) × (K →₀ ℕ)) |
        (ex s.1, 0) + s.2.1 + s.2.2.sum = (l, m) ∧
        divisorLetterFamily wt ξ τ_slice s.2.1.1 s.2.1.2 ≠ 0 ∧
        ∀ y ∈ s.2.2, τ_slice y.1 y.2 ≠ 0}.Finite)
    (hlow_MD_slice : ∀ (o α : Fin N) (d : Wdeg) (m : K →₀ ℕ),
      ∃ low : ℤ, ∀ k < low,
        ∀ (dd : effectiveNumericalCurveClasses Y.structureMap)
          (φ : (Λ × ℤ) × (K →₀ ℕ)) (Λ₁ : List ((Λ × ℤ) × (K →₀ ℕ)))
          (P₁ : Fin N →₀ ℕ) (i₀ : Fin N),
          (ex dd, 0) + φ + Λ₁.sum = ((d.val, k), m) →
          (P₁.toMultiset.sort (· ≤ ·)).length = Λ₁.length →
          divisorLetterFamily wt ξ τ_slice φ.1 φ.2 ≠ 0 →
          (∀ y ∈ Λ₁, τ_slice y.1 y.2 ≠ 0) →
          b.repr (bulkProdOrd Y b (fun r => decide (deg r % 2 = 1)) B cor
            (b i₀) (decide (deg i₀ % 2 = 1)) (b α) dd P₁) o ≠ 0 → False)
    (hfin_MD_target : ∀ (l : Λ × ℤ) (m : K →₀ ℕ),
      {s : effectiveNumericalCurveClasses Y.structureMap × ((Λ × ℤ) × (K →₀ ℕ)) ×
          List ((Λ × ℤ) × (K →₀ ℕ)) |
        (ex s.1, 0) + s.2.1 + s.2.2.sum = (l, m) ∧
        divisorLetterFamily wt ξ τ_target s.2.1.1 s.2.1.2 ≠ 0 ∧
        ∀ y ∈ s.2.2, τ_target y.1 y.2 ≠ 0}.Finite)
    (τ_slice_RW τ_target_RW : Fin N → 𝒮(p, eW, A∞))
    (hτ_slice_RW : ∀ t d m k z,
      ((((τ_slice_RW t).coeff d).coeff m).coeff k).coeff z =
        if z = 0 ∧ OddSquarefree p m then b.repr (τ_slice (d.val, k) m) t else 0)
    (hτ_target_RW : ∀ t d m k z,
      ((((τ_target_RW t).coeff d).coeff m).coeff k).coeff z =
        if z = 0 ∧ OddSquarefree p m then b.repr (τ_target (d.val, k) m) t else 0)
    (hσ_τ : ∀ t : Fin N, σ (τ_slice_RW t) = τ_target_RW t)
    (M_slice : K → Matrix (Fin N) (Fin N) (𝒮(p, eW, A∞)))
    (hM_slice : ∀ (a : K) (o α : Fin N) (d : Wdeg) (m : K →₀ ℕ) (k z : ℤ),
      ((((M_slice a o α).coeff d).coeff m).coeff k).coeff z =
        if z = 0 ∧ OddSquarefree p m then
          ((-1 : ℂ) ^ (TauCeti.oddDegree p m * deg o)) *
            ∑ᶠ s : effectiveNumericalCurveClasses Y.structureMap × ((Λ × ℤ) × (K →₀ ℕ)) ×
                List ((Λ × ℤ) × (K →₀ ℕ)) × (Fin N →₀ ℕ) × Fin N,
              if (ex s.1, 0) + s.2.1 + s.2.2.1.sum = ((d.val, k), m) ∧
                  (s.2.2.2.1.toMultiset.sort (· ≤ ·)).length = s.2.2.1.length then
                ch s.1 *
                ((bulkKoszulSign degK (((s.2.1 :: s.2.2.1).flatMap fun x => x.2.toMultiset.sort (· ≤ ·)).get) : ℤ) : ℂ) *
                ((s.2.2.1.zip (s.2.2.2.1.toMultiset.sort (· ≤ ·))).map
                  fun r => b.repr (τ_slice r.1.1 r.1.2) r.2).prod *
                (((fourierLeftBulkCoefficient degK a s.2.1.2 : ℤ) : ℂ) *
                  b.repr (τ_slice s.2.1.1 (s.2.1.2 + Finsupp.single a 1)) s.2.2.2.2) *
                b.repr (bulkProdOrd Y b (fun r => decide (deg r % 2 = 1)) B cor
                  (b s.2.2.2.2) (decide (deg s.2.2.2.2 % 2 = 1)) (b α) s.1 s.2.2.2.1) o
              else 0
        else 0)
    (MD_slice MD_target : Matrix (Fin N) (Fin N) (𝒮(p, eW, A∞)))
    (hMD_slice : ∀ (o α : Fin N) (d : Wdeg) (m : K →₀ ℕ) (k z : ℤ),
      ((((MD_slice o α).coeff d).coeff m).coeff k).coeff z =
        if z = 0 ∧ OddSquarefree p m then
          ((-1 : ℂ) ^ (TauCeti.oddDegree p m * deg o)) *
            ∑ᶠ s : effectiveNumericalCurveClasses Y.structureMap × ((Λ × ℤ) × (K →₀ ℕ)) ×
                List ((Λ × ℤ) × (K →₀ ℕ)) × (Fin N →₀ ℕ) × Fin N,
              if (ex s.1, 0) + s.2.1 + s.2.2.1.sum = ((d.val, k), m) ∧
                  (s.2.2.2.1.toMultiset.sort (· ≤ ·)).length = s.2.2.1.length then
                ch s.1 *
                ((bulkKoszulSign degK (((s.2.1 :: s.2.2.1).flatMap fun x => x.2.toMultiset.sort (· ≤ ·)).get) : ℤ) : ℂ) *
                ((s.2.2.1.zip (s.2.2.2.1.toMultiset.sort (· ≤ ·))).map
                  fun r => b.repr (τ_slice r.1.1 r.1.2) r.2).prod *
                b.repr (divisorLetterFamily wt ξ τ_slice s.2.1.1 s.2.1.2) s.2.2.2.2 *
                b.repr (bulkProdOrd Y b (fun r => decide (deg r % 2 = 1)) B cor
                  (b s.2.2.2.2) (decide (deg s.2.2.2.2 % 2 = 1)) (b α) s.1 s.2.2.2.1) o
              else 0
        else 0)
    (hMD_target : ∀ (o α : Fin N) (d : Wdeg) (m : K →₀ ℕ) (k z : ℤ),
      ((((MD_target o α).coeff d).coeff m).coeff k).coeff z =
        if z = 0 ∧ OddSquarefree p m then
          ((-1 : ℂ) ^ (TauCeti.oddDegree p m * deg o)) *
            ∑ᶠ s : effectiveNumericalCurveClasses Y.structureMap × ((Λ × ℤ) × (K →₀ ℕ)) ×
                List ((Λ × ℤ) × (K →₀ ℕ)) × (Fin N →₀ ℕ) × Fin N,
              if (ex s.1, 0) + s.2.1 + s.2.2.1.sum = ((d.val, k), m) ∧
                  (s.2.2.2.1.toMultiset.sort (· ≤ ·)).length = s.2.2.1.length then
                ch s.1 *
                ((bulkKoszulSign degK (((s.2.1 :: s.2.2.1).flatMap fun x => x.2.toMultiset.sort (· ≤ ·)).get) : ℤ) : ℂ) *
                ((s.2.2.1.zip (s.2.2.2.1.toMultiset.sort (· ≤ ·))).map
                  fun r => b.repr (τ_target r.1.1 r.1.2) r.2).prod *
                b.repr (divisorLetterFamily wt ξ τ_target s.2.1.1 s.2.1.2) s.2.2.2.2 *
                b.repr (bulkProdOrd Y b (fun r => decide (deg r % 2 = 1)) B cor
                  (b s.2.2.2.2) (decide (deg s.2.2.2.2 % 2 = 1)) (b α) s.1 s.2.2.2.1) o
              else 0
        else 0) :
    let RW := 𝒮(p, eW, A∞)
    let coeffEmb : ℂ →+* A∞ :=
      (HahnSeries.C : LaurentPolynomial ℂ →+* A∞).comp (LaurentPolynomial.C : ℂ →+* LaurentPolynomial ℂ)
    let DcurveWt := eulerWeightOp p eW coeffEmb (curveWt.comp (AddMonoidHom.fst _ (K →₀ ℕ)))
    let J_div (a : K) : Matrix (Fin N) (Fin N) RW :=
      Matrix.diagonal fun o =>
        (if p a = 1 ∧ (deg o : ZMod 2) = 1 then (-1 : ℤˣ) else 1) • DcurveWt (W a)
    MD_slice.map σ + ∑ a : K, J_div a * (M_slice a).map σ = MD_target := by
  intro RW coeffEmb DcurveWt J_div
  let C := effectiveNumericalCurveClasses Y.structureMap
  let coefW (x : RW) d m k z := (((x.coeff d).coeff m).coeff k).coeff z
  let sgn (m : K →₀ ℕ) (q : ℕ) : ℂ := (-1 : ℂ) ^ (TauCeti.oddDegree p m * q)
  obtain ⟨D_L', hDL'_apply, hDL'_coeff, -, -, -⟩ :=
    exists_novikovLeftDeriv (A := A∞) p eW hpos hfin_eW
  have hDL_eq : ∀ a x, D_L a x = D_L' a x := fun a x =>
    NovikovSeries.ext fun d => (hDL a x d).trans (hDL'_apply a x d).symm
  obtain ⟨hV'_coeff, hDW'_par, hσ_smul, hσ_tw_raw, hσ_chain_raw⟩ :=
    divisorBlowup_loopCurveWeight_chain p eW hpos hfin_eW curveWt u hu hpar_u σ hσ
  have hW_eq : ∀ i, W i = (novikovSuper_coeff_map p eW
      (HahnSeries.mapRingHom (LaurentPolynomial.C : ℂ →+* LaurentPolynomial ℂ))).choose (u i) :=
    fun i => NovikovSeries.ext fun d => SuperMvPowerSeries.ext (funext fun m =>
      (hW_coeff i d m).trans (hV'_coeff i d m).symm)
  have hDW_par : ∀ a d m, (((DcurveWt (W a)).coeff d).coeff m) ≠ 0 → (oddDegree p m : ZMod 2) = p a := by
    intro a d m hne; rw [hW_eq a] at hne; exact hDW'_par a d m hne
  have hσ_chain : ∀ g : RW, DcurveWt (σ g) = σ (DcurveWt g) + ∑ a : K, DcurveWt (W a) * σ (D_L a g) := by
    intro g
    refine (hσ_chain_raw g).trans ?_
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hW_eq a]
    congr 2
    exact NovikovSeries.ext fun d => (hDL a g d).symm
  have hsq_iff : ∀ u' : K →₀ ℕ, OddSquarefree p u' ↔ ∀ i, Odd (degK i) → u' i ≤ 1 := fun u' => by
    rw [TauCeti.oddSquarefree_iff]
    exact forall_congr' fun i => ⟨fun h hi => h ((hp i).mp hi), fun h hi => h ((hp i).mpr hi)⟩
  have hkoszul_eq : ∀ u' v' : K →₀ ℕ, koszulExponent p u' v' = bulkCrossExp degK u' v' := fun u' v' => by
    rw [koszulExponent_apply, bulkCrossExp_def]
    refine Finsupp.sum_congr fun i _ => ?_
    rw [Finsupp.mul_sum]
    refine Finsupp.sum_congr fun j _ => ?_
    by_cases h1 : j < i ∧ p i = 1 ∧ p j = 1
    · have h2 : Odd (degK i) ∧ Odd (degK j) ∧ j < i := ⟨(hp i).mpr h1.2.1, (hp j).mpr h1.2.2, h1.1⟩
      rw [ite_eq_left h1, ite_eq_left h2, mul_comm]
    · have h2 : ¬ (Odd (degK i) ∧ Odd (degK j) ∧ j < i) := fun h =>
        h1 ⟨h.2.2, (hp i).mp h.1, (hp j).mp h.2.1⟩
      rw [ite_eq_right h1, ite_eq_right h2, mul_zero]
  let twN : RW →+* RW :=
    { toFun := fun x =>
        { coeff := fun d => SuperMvPowerSeries.twist p (AlgHom.id A∞ A∞) (x.coeff d)
          finite_lt := fun c => (x.finite_lt c).subset fun d hd =>
            ⟨fun h0 => hd.1 (by rw [h0, map_zero]), hd.2⟩ }
      map_one' := NovikovSeries.ext fun d => by
        show SuperMvPowerSeries.twist p (AlgHom.id A∞ A∞) ((1 : RW).coeff d) = (1 : RW).coeff d
        rw [NovikovSeries.coeff_one]; split_ifs <;> simp
      map_mul' := fun x y => NovikovSeries.ext fun d => by
        let sD := (finite_add_eq_of_energy hpos hfin_eW d).toFinset
        show SuperMvPowerSeries.twist p (AlgHom.id A∞ A∞) ((x * y).coeff d) = _
        rw [NovikovSeries.coeff_mul_eq_sum (s := sD)
            (fun q hq => (Set.Finite.mem_toFinset _).mp hq)
            (fun u' v' huv _ _ => (Set.Finite.mem_toFinset _).mpr huv),
          NovikovSeries.coeff_mul_eq_sum (s := sD)
            (fun q hq => (Set.Finite.mem_toFinset _).mp hq)
            (fun u' v' huv _ _ => (Set.Finite.mem_toFinset _).mpr huv),
          map_sum]
        refine Finset.sum_congr rfl fun q _ => map_mul _ _ _
      map_zero' := NovikovSeries.ext fun d => by
        show SuperMvPowerSeries.twist p (AlgHom.id A∞ A∞) (0 : SuperMvPowerSeries p (AlgHom.id A∞ A∞)) = 0
        exact map_zero _
      map_add' := fun x y => NovikovSeries.ext fun d => by
        show SuperMvPowerSeries.twist p (AlgHom.id A∞ A∞) ((x + y).coeff d) = _
        rw [NovikovSeries.coeff_add, map_add]; rfl }
  let twRow (q : ℕ) : RW →+* RW := if (q : ZMod 2) = 1 then twN else RingHom.id RW
  have htwRow_coef : ∀ (q : ℕ) (x : RW) d m k z,
      coefW (twRow q x) d m k z = sgn m q * coefW x d m k z := by
    intro q x d m k z
    dsimp only [twRow, coefW, sgn]
    by_cases hq : (q : ZMod 2) = 1
    · rw [ite_eq_left hq]
      change (((SuperMvPowerSeries.twist p (AlgHom.id A∞ A∞) (x.coeff d)).coeff m).coeff k).coeff z = _
      rw [SuperMvPowerSeries.coeff_twist, AlgHom.id_apply]
      have hodd_q : Odd q := ZMod.natCast_eq_one_iff_odd.mp hq
      have hpow : (-1 : ℂ) ^ (oddDegree p m * q) = ((((-1 : ℤˣ) ^ oddDegree p m : ℤˣ) : ℤ) : ℂ) := by
        rw [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, Int.cast_pow, Int.cast_neg,
          Int.cast_one, mul_comm, pow_mul, hodd_q.neg_one_pow]
      rw [hpow]
      rcases Int.units_eq_one_or ((-1 : ℤˣ) ^ oddDegree p m) with hu | hu <;>
        simp [hu, Units.neg_smul]
    · rw [ite_eq_right hq, RingHom.id_apply]
      have hev_q : Even q := Nat.not_odd_iff_even.mp fun ho => hq (ZMod.natCast_eq_one_iff_odd.mpr ho)
      rw [mul_comm (oddDegree p m), pow_mul, hev_q.neg_one_pow, one_pow, one_mul]
  have hσ_twRow : ∀ (q : ℕ) (x : RW), σ (twRow q x) = twRow q (σ x) := by
    intro q x
    dsimp only [twRow]
    by_cases hq : (q : ZMod 2) = 1
    · rw [ite_eq_left hq]; exact hσ_tw_raw x
    · rw [ite_eq_right hq, RingHom.id_apply, RingHom.id_apply]
  have htw_DW : ∀ (o : Fin N) (a : K),
      twRow (deg o) (DcurveWt (W a)) =
        (if p a = 1 ∧ (deg o : ZMod 2) = 1 then (-1 : ℤˣ) else 1) • DcurveWt (W a) := by
    intro o a
    refine NovikovSeries.ext fun d => SuperMvPowerSeries.ext (funext fun m => ?_)
    rw [novikovSuper_coeff_units_smul]
    by_cases h0 : ((DcurveWt (W a)).coeff d).coeff m = 0
    · have hL0 : ((twRow (deg o) (DcurveWt (W a))).coeff d).coeff m = 0 := by
        refine HahnSeries.ext (funext fun k => ?_)
        apply LaurentPolynomial.ext; intro z
        change coefW (twRow (deg o) (DcurveWt (W a))) d m k z = 0
        rw [htwRow_coef]
        have hc0 : coefW (DcurveWt (W a)) d m k z = 0 := by
          dsimp only [coefW]; rw [h0, HahnSeries.coeff_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
        rw [hc0, mul_zero]
      rw [hL0, h0, smul_zero]
    · have hpm := hDW_par a d m h0
      refine HahnSeries.ext (funext fun k => ?_)
      apply LaurentPolynomial.ext; intro z
      change coefW (twRow (deg o) (DcurveWt (W a))) d m k z = _
      rw [htwRow_coef]
      have hR : (((((if p a = 1 ∧ (deg o : ZMod 2) = 1 then (-1 : ℤˣ) else 1) •
          ((DcurveWt (W a)).coeff d).coeff m)).coeff k).coeff z) =
          ((((if p a = 1 ∧ (deg o : ZMod 2) = 1 then (-1 : ℤˣ) else 1 : ℤˣ) : ℤ) : ℂ)) *
          coefW (DcurveWt (W a)) d m k z := by
        rcases Int.units_eq_one_or (if p a = 1 ∧ (deg o : ZMod 2) = 1 then (-1 : ℤˣ) else 1) with hu | hu <;>
          simp [hu, Units.neg_smul, coefW, Finsupp.neg_apply]
      rw [hR]
      congr 1
      dsimp only [sgn]
      by_cases ho : (deg o : ZMod 2) = 1
      · have hodd_o : Odd (deg o) := ZMod.natCast_eq_one_iff_odd.mp ho
        rw [mul_comm, pow_mul, hodd_o.neg_one_pow]
        by_cases ha : p a = 1
        · rw [ite_eq_left ⟨ha, ho⟩, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
          have hodd_m : Odd (oddDegree p m) := ZMod.natCast_eq_one_iff_odd.mp (hpm.trans ha)
          exact hodd_m.neg_one_pow
        · rw [ite_eq_right (fun h => ha h.1), Units.val_one, Int.cast_one]
          have hev_m : Even (oddDegree p m) := Nat.not_odd_iff_even.mp fun ho' =>
            ha (hpm.symm.trans (ZMod.natCast_eq_one_iff_odd.mpr ho'))
          exact hev_m.neg_one_pow
      · rw [ite_eq_right (fun h => ho h.2), Units.val_one, Int.cast_one]
        have hev_o : Even (deg o) := Nat.not_odd_iff_even.mp fun ho' =>
          ho (ZMod.natCast_eq_one_iff_odd.mpr ho')
        rw [mul_comm, pow_mul, hev_o.neg_one_pow, one_pow]
  let e_dd (dd : C) : RW :=
    NovikovSeries.single ⟨(ex dd).1, hexMem dd⟩
      (SuperMvPowerSeries.C p (AlgHom.id A∞ A∞) (HahnSeries.single (ex dd).2 1))
  have hσ_edd : ∀ dd : C, σ (e_dd dd) = e_dd dd := by
    intro dd
    have h1 : e_dd dd = HahnSeries.single (ex dd).2 (1 : LaurentPolynomial ℂ) •
        NovikovSeries.single ⟨(ex dd).1, hexMem dd⟩ (1 : SuperMvPowerSeries p (AlgHom.id A∞ A∞)) := by
      refine NovikovSeries.ext fun d => SuperMvPowerSeries.ext (funext fun m => ?_)
      rw [NovikovSeries.coeff_smul, SuperMvPowerSeries.coeff_smul]
      by_cases hd : d = ⟨(ex dd).1, hexMem dd⟩
      · subst hd
        rw [NovikovSeries.coeff_single_same, NovikovSeries.coeff_single_same,
          SuperMvPowerSeries.coeff_C, SuperMvPowerSeries.coeff_one]
        split_ifs <;> simp
      · rw [NovikovSeries.coeff_single_of_ne hd, NovikovSeries.coeff_single_of_ne hd,
          SuperMvPowerSeries.coeff_zero, smul_zero]
    rw [h1, hσ_smul]
    congr 1
    have hrow := (loopBulkSubstitution_iff_rowSum p eW hpos hfin_eW u hu
      (NovikovSeries.single ⟨(ex dd).1, hexMem dd⟩ (1 : SuperMvPowerSeries p (AlgHom.id A∞ A∞)))
      (σ (NovikovSeries.single ⟨(ex dd).1, hexMem dd⟩ 1))).mp (hσ _)
    refine NovikovSeries.ext fun d => SuperMvPowerSeries.ext (funext fun m => ?_)
    rw [hrow d m]
    have h0 : ∀ t : Wdeg × (K →₀ ℕ), t ≠ (⟨(ex dd).1, hexMem dd⟩, 0) →
        HahnSeries.mapRingHom (LaurentPolynomial.C : ℂ →+* LaurentPolynomial ℂ)
          (((NovikovSeries.single t.1 (1 : SuperMvPowerSeries p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ))) *
            (List.map (fun i => u i ^ t.2 i) t.2.support.sort).prod).coeff d).coeff m) *
          ((((NovikovSeries.single ⟨(ex dd).1, hexMem dd⟩ (1 : SuperMvPowerSeries p (AlgHom.id A∞ A∞)) : RW).coeff t.1)).coeff t.2) = 0 := by
      intro t ht
      by_cases hd : t.1 = ⟨(ex dd).1, hexMem dd⟩
      · have hm : t.2 ≠ 0 := fun h0 => ht (Prod.ext hd h0)
        rw [hd, NovikovSeries.coeff_single_same, SuperMvPowerSeries.coeff_one, ite_eq_right hm, mul_zero]
      · rw [NovikovSeries.coeff_single_of_ne hd, SuperMvPowerSeries.coeff_zero, mul_zero]
    by_cases hmem : (⟨(ex dd).1, hexMem dd⟩, (0 : K →₀ ℕ)) ∈
        (novikovSuper_monomials_finite (par := p) (energy := eW) hpos hfin_eW u hu d m).toFinset
    · rw [Finset.sum_eq_single_of_mem (⟨(ex dd).1, hexMem dd⟩, (0 : K →₀ ℕ)) hmem (fun t _ ht => h0 t ht)]
      rw [NovikovSeries.coeff_single_same, SuperMvPowerSeries.coeff_one, ite_eq_left rfl, mul_one,
        Finsupp.support_zero, Finset.sort_empty, List.map_nil, List.prod_nil, mul_one]
      by_cases hd : d = ⟨(ex dd).1, hexMem dd⟩
      · subst hd
        rw [NovikovSeries.coeff_single_same, NovikovSeries.coeff_single_same,
          SuperMvPowerSeries.coeff_one, SuperMvPowerSeries.coeff_one]
        split_ifs <;> simp
      · rw [NovikovSeries.coeff_single_of_ne hd, NovikovSeries.coeff_single_of_ne hd,
          SuperMvPowerSeries.coeff_zero, SuperMvPowerSeries.coeff_zero, map_zero]
    · rw [Finset.sum_eq_zero (fun t ht => h0 t (fun heq => hmem (heq ▸ ht)))]
      have hnot : (((NovikovSeries.single (⟨(ex dd).1, hexMem dd⟩ : Wdeg)
            (1 : SuperMvPowerSeries p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ))) *
          (List.map (fun i => u i ^ (0 : K →₀ ℕ) i) (0 : K →₀ ℕ).support.sort).prod).coeff d).coeff m) = 0 := by
        by_contra hne
        exact hmem ((Set.Finite.mem_toFinset _).mpr hne)
      rw [Finsupp.support_zero, Finset.sort_empty, List.map_nil, List.prod_nil, mul_one] at hnot
      by_cases hd : d = ⟨(ex dd).1, hexMem dd⟩
      · subst hd
        rw [NovikovSeries.coeff_single_same, SuperMvPowerSeries.coeff_one] at hnot
        by_cases hm : m = 0
        · rw [ite_eq_left hm] at hnot; exact absurd hnot one_ne_zero
        · rw [NovikovSeries.coeff_single_same, SuperMvPowerSeries.coeff_one, ite_eq_right hm]
      · rw [NovikovSeries.coeff_single_of_ne hd, SuperMvPowerSeries.coeff_zero]
  have he_dd_comm : ∀ (dd : C) (x : RW), x * e_dd dd = e_dd dd * x := by
    intro dd x
    refine NovikovSeries.ext fun d => SuperMvPowerSeries.ext (funext fun m => ?_)
    let sD := (finite_add_eq_of_energy hpos hfin_eW d).toFinset
    have hmulL : ((x * e_dd dd).coeff d).coeff m =
        ∑ q ∈ sD, ((x.coeff q.1 * (e_dd dd).coeff q.2)).coeff m := by
      rw [NovikovSeries.coeff_mul_eq_sum (s := sD)
        (fun q hq => (Set.Finite.mem_toFinset _).mp hq)
        (fun u' v' huv _ _ => (Set.Finite.mem_toFinset _).mpr huv), superCoeff_sum]
    have hmulR : ((e_dd dd * x).coeff d).coeff m =
        ∑ q ∈ sD, (((e_dd dd).coeff q.1 * x.coeff q.2)).coeff m := by
      rw [NovikovSeries.coeff_mul_eq_sum (s := sD)
        (fun q hq => (Set.Finite.mem_toFinset _).mp hq)
        (fun u' v' huv _ _ => (Set.Finite.mem_toFinset _).mpr huv), superCoeff_sum]
    rw [hmulL, hmulR]
    have hswap : ∑ q ∈ sD, (((e_dd dd).coeff q.1 * x.coeff q.2)).coeff m =
        ∑ q ∈ sD, (((e_dd dd).coeff q.2 * x.coeff q.1)).coeff m := by
      refine Finset.sum_bij (fun q _ => (q.2, q.1)) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro q hq
        exact (Set.Finite.mem_toFinset _).mpr (show q.2 + q.1 = d by rw [add_comm]; exact (Set.Finite.mem_toFinset _).mp hq)
      · intro q₁ _ q₂ _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
      · intro q hq
        exact ⟨(q.2, q.1), (Set.Finite.mem_toFinset _).mpr
          (show q.2 + q.1 = d by rw [add_comm]; exact (Set.Finite.mem_toFinset _).mp hq), rfl⟩
    rw [hswap]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases hq2 : q.2 = ⟨(ex dd).1, hexMem dd⟩
    · dsimp only [e_dd]
      rw [hq2, NovikovSeries.coeff_single_same]
      by_cases hsq : OddSquarefree p m
      · rw [SuperMvPowerSeries.coeff_mul _ _ hsq, SuperMvPowerSeries.coeff_mul _ _ hsq]
        simp only [show ∀ n : ℕ, (AlgHom.id A∞ A∞) ^ n = AlgHom.id A∞ A∞ from fun n => one_pow n, AlgHom.id_apply]
        rw [Finset.sum_eq_single_of_mem (m, 0) (Finset.HasAntidiagonal.mem_antidiagonal.mpr (add_zero m)) (fun mm hmm hne => by
          have hm2 : mm.2 ≠ 0 := fun h0 => hne (Prod.ext (by
            have h1 := Finset.HasAntidiagonal.mem_antidiagonal.mp hmm; rw [h0, add_zero] at h1; exact h1) h0)
          rw [SuperMvPowerSeries.coeff_C, ite_eq_right hm2, mul_zero, smul_zero])]
        rw [Finset.sum_eq_single_of_mem (0, m) (Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add m)) (fun mm hmm hne => by
          have hm1 : mm.1 ≠ 0 := fun h0 => hne (Prod.ext h0 (by
            have h1 := Finset.HasAntidiagonal.mem_antidiagonal.mp hmm; rw [h0, zero_add] at h1; exact h1))
          rw [SuperMvPowerSeries.coeff_C, ite_eq_right hm1, zero_mul, smul_zero])]
        have hk0L : koszulExponent p m 0 = 0 := by rw [koszulExponent_apply]; simp
        have hk0R : koszulExponent p 0 m = 0 := by rw [koszulExponent_apply]; simp
        rw [hk0L, hk0R, pow_zero, one_smul, one_smul, SuperMvPowerSeries.coeff_C, ite_eq_left rfl, mul_comm]
      · rw [SuperMvPowerSeries.coeff_eq_zero_of_not_oddSquarefree _ hsq,
          SuperMvPowerSeries.coeff_eq_zero_of_not_oddSquarefree _ hsq]
    · dsimp only [e_dd]
      rw [NovikovSeries.coeff_single_of_ne hq2, mul_zero, zero_mul]
  have hsmul_C_coefW : ∀ (c : ℂ) (x : RW) d m k z,
      coefW ((HahnSeries.single (0 : ℤ) (LaurentPolynomial.C c)) • x) d m k z =
        c * coefW x d m k z := by
    intro c x d m k z
    dsimp only [coefW]
    rw [NovikovSeries.coeff_smul, SuperMvPowerSeries.coeff_smul]
    change (((HahnSeries.single (0 : ℤ) (LaurentPolynomial.C c) *
      ((x.coeff d).coeff m)).coeff k).coeff z) = _
    rw [HahnSeries.coeff_single_zero_mul]
    exact LaurentPolynomial.coeff_C_mul c _ z
  have hDcurve_coefW : ∀ (x : RW) d m k z,
      coefW (DcurveWt x) d m k z = curveWt d * coefW x d m k z := by
    intro x d m k z
    dsimp only [coefW, DcurveWt]
    rw [eulerWeightOp_coeff]
    change (((HahnSeries.C (LaurentPolynomial.C (curveWt d)) * ((x.coeff d).coeff m)).coeff k).coeff z) = _
    rw [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul, LaurentPolynomial.coeff_C_mul]
  have hmul_z0 : ∀ (x y : RW),
      (∀ d m k z, z ≠ 0 → coefW x d m k z = 0) →
      (∀ d m k z, z ≠ 0 → coefW y d m k z = 0) →
      ∀ d m k z, z ≠ 0 → coefW (x * y) d m k z = 0 := by
    intro x y hx hy d m k z hz
    dsimp only [coefW]
    let sD := (finite_add_eq_of_energy hpos hfin_eW d).toFinset
    rw [NovikovSeries.coeff_mul_eq_sum (s := sD)
      (fun q hq => (Set.Finite.mem_toFinset _).mp hq)
      (fun u' v' huv _ _ => (Set.Finite.mem_toFinset _).mpr huv),
      superCoeff_sum, HahnSeries.coeff_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun q _ => ?_
    by_cases hsq : OddSquarefree p m
    · rw [SuperMvPowerSeries.coeff_mul _ _ hsq, HahnSeries.coeff_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
      simp only [show ∀ n : ℕ, (AlgHom.id A∞ A∞) ^ n = AlgHom.id A∞ A∞ from fun n => one_pow n, AlgHom.id_apply]
      refine Finset.sum_eq_zero fun mm _ => ?_
      have hterm0 : ((((x.coeff q.1).coeff mm.1 * (y.coeff q.2).coeff mm.2).coeff k)).coeff z = 0 := by
        rw [HahnSeries.coeff_mul, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
        refine Finset.sum_eq_zero fun kk _ => ?_
        rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum]
        refine Finset.sum_eq_zero fun ab _ => ?_
        rw [Finsupp.sum]
        refine Finset.sum_eq_zero fun bc _ => ?_
        by_cases hsum : ab + bc = z
        · rw [ite_eq_left hsum]
          by_cases hab0 : ab = 0
          · have hbc0 : bc ≠ 0 := by omega
            have h0 := hy q.2 mm.2 kk.2 bc hbc0
            dsimp only [coefW] at h0; rw [h0, mul_zero]
          · have h0 := hx q.1 mm.1 kk.1 ab hab0
            dsimp only [coefW] at h0; rw [h0, zero_mul]
        · rw [ite_eq_right hsum]
      rcases Int.units_eq_one_or ((-1 : ℤˣ) ^ koszulExponent p mm.1 mm.2) with hu | hu
      · rw [hu, one_smul]; exact hterm0
      · rw [hu, Units.neg_smul, one_smul, HahnSeries.coeff_neg, AddMonoidAlgebra.coeff_neg,
          Finsupp.neg_apply, hterm0, neg_zero]
    · rw [SuperMvPowerSeries.coeff_eq_zero_of_not_oddSquarefree _ hsq, HahnSeries.coeff_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  have hDL_coefW : ∀ (a : K) (x : RW) d m k z,
      coefW (D_L a x) d m k z =
        ((fourierLeftBulkCoefficient degK a m : ℤ) : ℂ) * coefW x d (m + Finsupp.single a 1) k z := by
    intro a x d m k z
    dsimp only [coefW]
    rw [hDL_eq a x, hDL'_coeff a degK hp x d m]
    have hcast : ((fourierLeftBulkCoefficient degK a m : ℤ) : A∞) =
        HahnSeries.single (0 : ℤ) (LaurentPolynomial.C ((fourierLeftBulkCoefficient degK a m : ℤ) : ℂ)) := by
      rw [← map_intCast (HahnSeries.C : LaurentPolynomial ℂ →+* A∞),
        ← map_intCast (LaurentPolynomial.C : ℂ →+* LaurentPolynomial ℂ)]
      rfl
    rw [hcast, HahnSeries.coeff_single_zero_mul, LaurentPolynomial.coeff_C_mul]
  have hW_z0 : ∀ (a : K) d m k z, z ≠ 0 → coefW (W a) d m k z = 0 := by
    intro a d m k z hz
    dsimp only [coefW]
    rw [hW_coeff a d m, HahnSeries.coeff_mapRingHom, LaurentPolynomial.C_apply, ite_eq_right hz]
  have hJ_z0 : ∀ (a : K) (o : Fin N) d m k z, z ≠ 0 → coefW (J_div a o o) d m k z = 0 := by
    intro a o d m k z hz
    have h1 : J_div a o o = twRow (deg o) (DcurveWt (W a)) := by
      dsimp only [J_div]; rw [Matrix.diagonal_apply_eq, htw_DW]
    rw [h1, htwRow_coef, hDcurve_coefW, hW_z0 a d m k z hz, mul_zero, mul_zero]
  have hσ_z0 : ∀ (f : RW),
      (∀ d m k z, z ≠ 0 → coefW f d m k z = 0) →
      ∀ d m k z, z ≠ 0 → coefW (σ f) d m k z = 0 := by
    intro f hf d m k z hz
    have hrow := (loopBulkSubstitution_iff_rowSum p eW hpos hfin_eW u hu f (σ f)).mp (hσ f) d m
    dsimp only [coefW]
    rw [hrow, HahnSeries.coeff_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun t _ => ?_
    rw [HahnSeries.coeff_mul, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun kk _ => ?_
    rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum]
    refine Finset.sum_eq_zero fun ab _ => ?_
    rw [Finsupp.sum]
    refine Finset.sum_eq_zero fun bc _ => ?_
    by_cases hsum : ab + bc = z
    · rw [ite_eq_left hsum]
      by_cases hab0 : ab = 0
      · have hbc0 : bc ≠ 0 := by omega
        have h0 := hf t.1 t.2 kk.2 bc hbc0
        dsimp only [coefW] at h0; rw [h0, mul_zero]
      · rw [HahnSeries.coeff_mapRingHom, LaurentPolynomial.C_apply, ite_eq_right hab0, zero_mul]
    · rw [ite_eq_right hsum]
  let ξ_RW (t : Fin N) : RW :=
    (HahnSeries.single (0 : ℤ) (LaurentPolynomial.C (b.repr ξ t))) • (1 : RW)
  have hσ_ξ : ∀ t : Fin N, σ (ξ_RW t) = ξ_RW t := fun t => by
    dsimp only [ξ_RW]; rw [hσ_smul, map_one]
  have hξ_RW_coefW : ∀ t d m k z,
      coefW (ξ_RW t) d m k z =
        if z = 0 ∧ d = 0 ∧ m = 0 ∧ k = 0 then b.repr ξ t else 0 := by
    intro t d m k z
    dsimp only [ξ_RW]
    rw [hsmul_C_coefW]
    dsimp only [coefW]
    rw [NovikovSeries.coeff_one]
    by_cases hd : d = 0
    · rw [ite_eq_left hd, SuperMvPowerSeries.coeff_one]
      by_cases hm : m = 0
      · rw [ite_eq_left hm, HahnSeries.coeff_one]
        by_cases hk : k = 0
        · rw [ite_eq_left hk]
          change b.repr ξ t * (1 : LaurentPolynomial ℂ).coeff z = _
          rw [← map_one (LaurentPolynomial.C : ℂ →+* LaurentPolynomial ℂ), LaurentPolynomial.C_apply]
          by_cases hz : z = 0
          · rw [ite_eq_left hz, ite_eq_left ⟨hz, hd, hm, hk⟩, mul_one]
          · rw [ite_eq_right hz, ite_eq_right (fun h => hz h.1), mul_zero]
        · rw [ite_eq_right hk, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, mul_zero,
            ite_eq_right (fun h => hk h.2.2.2)]
      · rw [ite_eq_right hm, HahnSeries.coeff_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply,
          mul_zero, ite_eq_right (fun h => hm h.2.2.1)]
    · rw [ite_eq_right hd, SuperMvPowerSeries.coeff_zero, HahnSeries.coeff_zero,
        AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, mul_zero, ite_eq_right (fun h => hd h.2.1)]
  let div_RW (τ_RW : Fin N → RW) (t : Fin N) : RW := DcurveWt (τ_RW t) + ξ_RW t
  have hdiv_RW_coefW : ∀ (τ : (Λ × ℤ) → (K →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
      (τ_RW : Fin N → RW),
      (∀ t d m k z, coefW (τ_RW t) d m k z =
        if z = 0 ∧ OddSquarefree p m then b.repr (τ (d.val, k) m) t else 0) →
      ∀ t d m k z,
        coefW (div_RW τ_RW t) d m k z =
          if z = 0 ∧ OddSquarefree p m then b.repr (divisorLetterFamily wt ξ τ (d.val, k) m) t else 0 := by
    intro τ τ_RW hτ_RW t d m k z
    have hadd : coefW (div_RW τ_RW t) d m k z = coefW (DcurveWt (τ_RW t)) d m k z + coefW (ξ_RW t) d m k z := by
      dsimp only [div_RW, coefW]
      rw [NovikovSeries.coeff_add, SuperMvPowerSeries.coeff_add, HahnSeries.coeff_add,
        AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    rw [hadd, hDcurve_coefW, hτ_RW, hξ_RW_coefW]
    by_cases hzm : z = 0 ∧ OddSquarefree p m
    · rw [ite_eq_left hzm, ite_eq_left hzm, divisorLetterFamily_def, map_add, Finsupp.add_apply,
        map_smul, Finsupp.smul_apply, smul_eq_mul, hcurveWt d k]
      congr 1
      have h0iff : (z = 0 ∧ d = 0 ∧ m = 0 ∧ k = 0) ↔ (((d.val, k), m) : (Λ × ℤ) × (K →₀ ℕ)) = 0 := by
        constructor
        · rintro ⟨-, rfl, rfl, rfl⟩; rfl
        · intro h0
          refine ⟨hzm.1, Subtype.ext (congrArg (fun x : (Λ × ℤ) × (K →₀ ℕ) => x.1.1) h0),
            congrArg Prod.snd h0, congrArg (fun x : (Λ × ℤ) × (K →₀ ℕ) => x.1.2) h0⟩
      by_cases h0 : (((d.val, k), m) : (Λ × ℤ) × (K →₀ ℕ)) = 0
      · rw [ite_eq_left (h0iff.mpr h0), ite_eq_left h0]
      · rw [ite_eq_right (fun h => h0 (h0iff.mp h)), ite_eq_right h0, map_zero, Finsupp.zero_apply]
    · rw [ite_eq_right hzm, ite_eq_right hzm, mul_zero, zero_add]
      exact ite_eq_right fun h => hzm ⟨h.1, by rw [h.2.2.1, hsq_iff]; intro _ _; simp⟩
  let elemRW (f : RW) (x : (Λ × ℤ) × (K →₀ ℕ)) : ℂ :=
    if h : x.1.1 ∈ Wdeg then coefW f ⟨x.1.1, h⟩ x.2 x.1.2 0 else 0
  have hprod_list : ∀ (fs : List RW),
      (∀ f ∈ fs, ∀ d m k z, z ≠ 0 → coefW f d m k z = 0) →
      (∀ d m k z, z ≠ 0 → coefW fs.prod d m k z = 0) ∧
      (∀ (d : Wdeg) (m : K →₀ ℕ), ∃ lo : ℤ, ∀ k < lo, ∀ ΛL : List ((Λ × ℤ) × (K →₀ ℕ)),
        ΛL.length = fs.length → ΛL.sum = ((d.val, k), m) →
        (∀ r ∈ ΛL.zip fs, elemRW r.2 r.1 ≠ 0) → False) ∧
      (∀ (d : Wdeg) (m : K →₀ ℕ) (k : ℤ), {ΛL : List ((Λ × ℤ) × (K →₀ ℕ)) |
        ΛL.length = fs.length ∧ ΛL.sum = ((d.val, k), m) ∧
        ∀ r ∈ ΛL.zip fs, elemRW r.2 r.1 ≠ 0}.Finite) ∧
      (∀ d m k, OddSquarefree p m →
        coefW fs.prod d m k 0 =
          ∑ᶠ ΛL : List ((Λ × ℤ) × (K →₀ ℕ)),
            if ΛL.length = fs.length ∧ ΛL.sum = ((d.val, k), m) then
              ((bulkKoszulSign degK ((ΛL.flatMap fun x => x.2.toMultiset.sort (· ≤ ·)).get) : ℤ) : ℂ) *
                ((ΛL.zip fs).map fun r => elemRW r.2 r.1).prod
            else 0) :=
    fun fs hfs => divisorStarMatrix_listProd_coeff Wdeg eW hpos hfin_eW p degK hp fs hfs
  have hHahn_low : ∀ x : A∞, ∃ lo : ℤ, ∀ k₁ < lo, x.coeff k₁ = 0 := by
    intro x
    by_cases hs : x.support.Nonempty
    · refine ⟨(HahnSeries.isWF_support x).min hs, fun k₁ hk₁ => ?_⟩
      by_contra hne
      exact (not_lt_of_ge ((HahnSeries.isWF_support x).min_le hs ((HahnSeries.mem_support x k₁).mpr hne))) hk₁
    · refine ⟨0, fun k₁ _ => ?_⟩
      by_contra hne
      have hmem : k₁ ∈ x.support := (HahnSeries.mem_support x k₁).mpr hne
      rw [Set.not_nonempty_iff_eq_empty.mp hs] at hmem
      exact Set.notMem_empty k₁ hmem
  have hedd_mul_coefW : ∀ (dd : C) (x : RW),
      (∀ d m k z, z ≠ 0 → coefW x d m k z = 0) →
      (∀ d m k z, z ≠ 0 → coefW (e_dd dd * x) d m k z = 0) ∧
      (∀ d m k,
        coefW (e_dd dd * x) d m k 0 =
          if h : d.val - (ex dd).1 ∈ Wdeg then coefW x ⟨d.val - (ex dd).1, h⟩ m (k - (ex dd).2) 0 else 0) := by
    intro dd x hx_z0
    have hedd_z0 : ∀ d m k z, z ≠ 0 → coefW (e_dd dd) d m k z = 0 := by
      intro d m k z hz
      dsimp only [coefW, e_dd]
      by_cases hd : d = ⟨(ex dd).1, hexMem dd⟩
      · subst hd; rw [NovikovSeries.coeff_single_same, SuperMvPowerSeries.coeff_C]
        by_cases hm : m = 0
        · subst hm; rw [ite_eq_left rfl, HahnSeries.coeff_single]
          by_cases hk : k = (ex dd).2
          · rw [ite_eq_left hk, ← map_one (LaurentPolynomial.C : ℂ →+* LaurentPolynomial ℂ),
              LaurentPolynomial.C_apply, ite_eq_right hz]
          · rw [ite_eq_right hk, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
        · rw [ite_eq_right hm, HahnSeries.coeff_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      · rw [NovikovSeries.coeff_single_of_ne hd, SuperMvPowerSeries.coeff_zero,
          HahnSeries.coeff_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    refine ⟨hmul_z0 (e_dd dd) x hedd_z0 hx_z0, fun d m k => ?_⟩
    dsimp only [coefW]
    let sD := (finite_add_eq_of_energy hpos hfin_eW d).toFinset
    rw [NovikovSeries.coeff_mul_eq_sum (s := sD)
      (fun q hq => (Set.Finite.mem_toFinset _).mp hq)
      (fun u' v' huv _ _ => (Set.Finite.mem_toFinset _).mpr huv),
      superCoeff_sum, HahnSeries.coeff_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    by_cases hsub : d.val - (ex dd).1 ∈ Wdeg
    · rw [dite_eq_left hsub]
      let d₂ : Wdeg := ⟨d.val - (ex dd).1, hsub⟩
      have hd_eq : (⟨(ex dd).1, hexMem dd⟩ : Wdeg) + d₂ = d := Subtype.ext (add_sub_cancel _ _)
      rw [Finset.sum_eq_single_of_mem (⟨(ex dd).1, hexMem dd⟩, d₂)
        ((Set.Finite.mem_toFinset _).mpr hd_eq) (fun q hq hne => by
          have hq1 : q.1 ≠ ⟨(ex dd).1, hexMem dd⟩ := fun h1 => hne (Prod.ext h1 (Subtype.ext (by
            have hs : q.1.val + q.2.val = d.val := congrArg Subtype.val ((Set.Finite.mem_toFinset _).mp hq)
            rw [h1] at hs; exact eq_sub_of_add_eq' hs)))
          dsimp only [e_dd]
          rw [NovikovSeries.coeff_single_of_ne hq1, zero_mul, SuperMvPowerSeries.coeff_zero,
            HahnSeries.coeff_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply])]
      dsimp only [e_dd]; rw [NovikovSeries.coeff_single_same]
      by_cases hsq : OddSquarefree p m
      · rw [SuperMvPowerSeries.coeff_mul _ _ hsq]
        simp only [show ∀ n : ℕ, (AlgHom.id A∞ A∞) ^ n = AlgHom.id A∞ A∞ from fun n => one_pow n, AlgHom.id_apply]
        rw [Finset.sum_eq_single_of_mem (0, m) (Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add m))
          (fun mm hmm hne => by
            have hm1 : mm.1 ≠ 0 := fun h0 => hne (Prod.ext h0 (by
              have h1 := Finset.HasAntidiagonal.mem_antidiagonal.mp hmm; rw [h0, zero_add] at h1; exact h1))
            rw [SuperMvPowerSeries.coeff_C, ite_eq_right hm1, zero_mul, smul_zero])]
        have hk0 : koszulExponent p 0 m = 0 := by rw [koszulExponent_apply]; simp
        rw [hk0, pow_zero, one_smul, SuperMvPowerSeries.coeff_C, ite_eq_left rfl]
        have hsingle : (HahnSeries.single (ex dd).2 (1 : LaurentPolynomial ℂ) * ((x.coeff d₂).coeff m)).coeff k =
            ((x.coeff d₂).coeff m).coeff (k - (ex dd).2) := by
          have hk' : k = (k - (ex dd).2) + (ex dd).2 := (sub_add_cancel _ _).symm
          conv_lhs => rw [hk']
          rw [HahnSeries.coeff_single_mul_add, one_mul]
        rw [hsingle]
      · rw [SuperMvPowerSeries.coeff_eq_zero_of_not_oddSquarefree _ hsq, HahnSeries.coeff_zero,
          AddMonoidAlgebra.coeff_zero, (x.coeff d₂).coeff_eq_zero_of_not_oddSquarefree hsq,
          HahnSeries.coeff_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    · rw [dite_eq_right hsub]
      refine Finset.sum_eq_zero fun q hq => ?_
      have hq1 : q.1 ≠ ⟨(ex dd).1, hexMem dd⟩ := fun h1 => hsub (by
        have hs : q.1.val + q.2.val = d.val := congrArg Subtype.val ((Set.Finite.mem_toFinset _).mp hq)
        rw [h1] at hs; exact (eq_sub_of_add_eq' hs) ▸ q.2.2)
      dsimp only [e_dd]
      rw [NovikovSeries.coeff_single_of_ne hq1, zero_mul, SuperMvPowerSeries.coeff_zero,
        HahnSeries.coeff_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  have hHahn_mul_congr : ∀ (x y₁ y₂ : A∞) (lo k₀ : ℤ),
      (∀ k₁ < lo, x.coeff k₁ = 0) →
      (∀ k₂ ≤ k₀ - lo, y₁.coeff k₂ = y₂.coeff k₂) →
      (x * y₁).coeff k₀ = (x * y₂).coeff k₀ := by
    intro x y₁ y₂ lo k₀ hx hy
    have hsub : (x * (y₁ - y₂)).coeff k₀ = 0 := by
      rw [HahnSeries.coeff_mul]
      refine Finset.sum_eq_zero fun ab hab => ?_
      have h12 : ab.1 + ab.2 = k₀ := (Finset.mem_antidiagonal.mp hab).2.2
      by_cases hlt : ab.1 < lo
      · rw [hx ab.1 hlt, zero_mul]
      · rw [HahnSeries.coeff_sub, hy ab.2 (by omega), sub_self, mul_zero]
    rw [mul_sub, HahnSeries.coeff_sub, sub_eq_zero] at hsub
    exact hsub
  -- General unified builder `termRW_gen` for ANY first-slot family `f_RW : Fin N → RW`!
  let termRW_gen (f_RW τ_RW : Fin N → RW) (o α : Fin N) (q : C × (Fin N →₀ ℕ) × Fin N) : RW :=
    (HahnSeries.single (0 : ℤ) (LaurentPolynomial.C
      (ch q.1 * b.repr (bulkProdOrd Y b (fun r => decide (deg r % 2 = 1)) B cor
        (b q.2.2) (decide (deg q.2.2 % 2 = 1)) (b α) q.1 q.2.1) o))) •
      twRow (deg o) (e_dd q.1 * (f_RW q.2.2 * ((q.2.1.toMultiset.sort (· ≤ ·)).map τ_RW).prod))
  have htermRW_gen_z0 : ∀ (f_RW τ_RW : Fin N → RW),
      (∀ t d m k z, z ≠ 0 → coefW (f_RW t) d m k z = 0) →
      (∀ t d m k z, z ≠ 0 → coefW (τ_RW t) d m k z = 0) →
      ∀ (o α : Fin N) (q : C × (Fin N →₀ ℕ) × Fin N) d m k z, z ≠ 0 →
        coefW (termRW_gen f_RW τ_RW o α q) d m k z = 0 := by
    intro f_RW τ_RW hf_z0 hτ_z0 o α q d m k z hz
    dsimp only [termRW_gen]
    rw [hsmul_C_coefW, htwRow_coef]
    have hfs_z0 : ∀ g ∈ f_RW q.2.2 :: (q.2.1.toMultiset.sort (· ≤ ·)).map τ_RW,
        ∀ d' m' k' z', z' ≠ 0 → coefW g d' m' k' z' = 0 := by
      intro g hg d' m' k' z' hz'
      rcases List.mem_cons.mp hg with rfl | hg'
      · exact hf_z0 q.2.2 d' m' k' z' hz'
      · obtain ⟨t, _, rfl⟩ := List.mem_map.mp hg'; exact hτ_z0 t d' m' k' z' hz'
    have h0 := (hedd_mul_coefW q.1 _ (hprod_list _ hfs_z0).1).1 d m k z hz
    rw [List.prod_cons] at h0; rw [h0, mul_zero, mul_zero]
  have htermRW_gen_sum_eq : ∀ (f_val : (Λ × ℤ) → (K →₀ ℕ) → Fin N → ℂ)
      (f_ok : (Λ × ℤ) → (K →₀ ℕ) → Prop)
      (τ : (Λ × ℤ) → (K →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
      (f_RW τ_RW : Fin N → RW),
      (∀ l m t, ¬ f_ok l m → f_val l m t = 0) →
      (∀ l m, l.1 ∉ Wdeg → ∀ t, f_val l m t = 0) →
      (∀ l m, l.1 ∉ Wdeg → τ l m = 0) →
      (∀ t d m k z, z ≠ 0 → coefW (f_RW t) d m k z = 0) →
      (∀ t d m k, OddSquarefree p m → coefW (f_RW t) d m k 0 = f_val (d.val, k) m t) →
      (∀ t d m k z, coefW (τ_RW t) d m k z =
        if z = 0 ∧ OddSquarefree p m then b.repr (τ (d.val, k) m) t else 0) →
      ∀ (o α : Fin N) (d : Wdeg) (m : K →₀ ℕ) (k : ℤ) (_ : OddSquarefree p m)
        (hfin_τ : {s : C × ((Λ × ℤ) × (K →₀ ℕ)) × List ((Λ × ℤ) × (K →₀ ℕ)) |
          (ex s.1, 0) + s.2.1 + s.2.2.sum = ((d.val, k), m) ∧
          f_ok s.2.1.1 s.2.1.2 ∧
          ∀ y ∈ s.2.2, τ y.1 y.2 ≠ 0}.Finite)
        (S : Finset (C × (Fin N →₀ ℕ) × Fin N))
        (hS_cover : ∀ (dd : C) (φ : (Λ × ℤ) × (K →₀ ℕ)) (Λ₁ : List ((Λ × ℤ) × (K →₀ ℕ)))
            (P₁ : Fin N →₀ ℕ) (i₀ : Fin N),
          (ex dd, 0) + φ + Λ₁.sum = ((d.val, k), m) →
          (P₁.toMultiset.sort (· ≤ ·)).length = Λ₁.length →
          f_ok φ.1 φ.2 →
          (∀ y ∈ Λ₁, τ y.1 y.2 ≠ 0) →
          b.repr (bulkProdOrd Y b (fun r => decide (deg r % 2 = 1)) B cor
            (b i₀) (decide (deg i₀ % 2 = 1)) (b α) dd P₁) o ≠ 0 → (dd, P₁, i₀) ∈ S),
        coefW (∑ q ∈ S, termRW_gen f_RW τ_RW o α q) d m k 0 =
          sgn m (deg o) *
            ∑ᶠ s : C × ((Λ × ℤ) × (K →₀ ℕ)) × List ((Λ × ℤ) × (K →₀ ℕ)) × (Fin N →₀ ℕ) × Fin N,
              if (ex s.1, 0) + s.2.1 + s.2.2.1.sum = ((d.val, k), m) ∧
                  (s.2.2.2.1.toMultiset.sort (· ≤ ·)).length = s.2.2.1.length then
                ch s.1 *
                ((bulkKoszulSign degK (((s.2.1 :: s.2.2.1).flatMap fun x => x.2.toMultiset.sort (· ≤ ·)).get) : ℤ) : ℂ) *
                ((s.2.2.1.zip (s.2.2.2.1.toMultiset.sort (· ≤ ·))).map
                  fun r => b.repr (τ r.1.1 r.1.2) r.2).prod *
                f_val s.2.1.1 s.2.1.2 s.2.2.2.2 *
                b.repr (bulkProdOrd Y b (fun r => decide (deg r % 2 = 1)) B cor
                  (b s.2.2.2.2) (decide (deg s.2.2.2.2 % 2 = 1)) (b α) s.1 s.2.2.2.1) o
              else 0 := by
    intro f_val f_ok τ f_RW τ_RW hf_ok hf_supp hτ_supp hf_z0 hf_eq hτ_RW o α d m k hsq hfin_τ S hS_cover
    have hτ_z0 : ∀ t d' m' k' z', z' ≠ 0 → coefW (τ_RW t) d' m' k' z' = 0 := fun t d' m' k' z' hz' => by
      rw [hτ_RW, ite_eq_right (fun h => hz' h.1)]
    have hsingle_q : ∀ q : C × (Fin N →₀ ℕ) × Fin N,
        coefW (termRW_gen f_RW τ_RW o α q) d m k 0 =
          sgn m (deg o) *
            ∑ᶠ p' : ((Λ × ℤ) × (K →₀ ℕ)) × List ((Λ × ℤ) × (K →₀ ℕ)),
              if (ex q.1, 0) + p'.1 + p'.2.sum = ((d.val, k), m) ∧
                  (q.2.1.toMultiset.sort (· ≤ ·)).length = p'.2.length then
                ch q.1 *
                ((bulkKoszulSign degK (((p'.1 :: p'.2).flatMap fun x => x.2.toMultiset.sort (· ≤ ·)).get) : ℤ) : ℂ) *
                ((p'.2.zip (q.2.1.toMultiset.sort (· ≤ ·))).map
                  fun r => b.repr (τ r.1.1 r.1.2) r.2).prod *
                f_val p'.1.1 p'.1.2 q.2.2 *
                b.repr (bulkProdOrd Y b (fun r => decide (deg r % 2 = 1)) B cor
                  (b q.2.2) (decide (deg q.2.2 % 2 = 1)) (b α) q.1 q.2.1) o
              else 0 := by
      intro q
      let L := q.2.1.toMultiset.sort (· ≤ ·)
      let fs : List RW := f_RW q.2.2 :: L.map τ_RW
      have hfs_z0 : ∀ g ∈ fs, ∀ d' m' k' z', z' ≠ 0 → coefW g d' m' k' z' = 0 := by
        intro g hg d' m' k' z' hz'
        rcases List.mem_cons.mp hg with rfl | hg'
        · exact hf_z0 q.2.2 d' m' k' z' hz'
        · obtain ⟨t, _, rfl⟩ := List.mem_map.mp hg'; exact hτ_z0 t d' m' k' z' hz'
      obtain ⟨hprod_z0, -, -, hprod_eq⟩ := hprod_list fs hfs_z0
      dsimp only [termRW_gen]
      rw [hsmul_C_coefW, htwRow_coef, ← List.prod_cons, (hedd_mul_coefW q.1 fs.prod hprod_z0).2]
      have hmem_W : ∀ (p' : ((Λ × ℤ) × (K →₀ ℕ)) × List ((Λ × ℤ) × (K →₀ ℕ))),
          (ex q.1, 0) + p'.1 + p'.2.sum = ((d.val, k), m) →
          p'.1.1.1 ∈ Wdeg → (∀ y ∈ p'.2, y.1.1 ∈ Wdeg) → d.val - (ex q.1).1 ∈ Wdeg := by
        intro p' hsum h1 h2
        have hsum2 : p'.2.sum.1.1 ∈ Wdeg := by
          have haux : ∀ L' : List ((Λ × ℤ) × (K →₀ ℕ)), (∀ y ∈ L', y.1.1 ∈ Wdeg) → L'.sum.1.1 ∈ Wdeg := by
            intro L'; induction L' with
            | nil => intro _; exact Wdeg.zero_mem
            | cons y ys ihy =>
              intro hL; simp only [List.sum_cons, Prod.fst_add]
              exact Wdeg.add_mem (hL y (List.mem_cons_self ..)) (ihy fun z hz => hL z (List.mem_cons_of_mem y hz))
          exact haux p'.2 h2
        have hadd : (ex q.1).1 + (p'.1.1.1 + p'.2.sum.1.1) = d.val := by
          have h := congrArg (fun x : (Λ × ℤ) × (K →₀ ℕ) => x.1.1) hsum; simpa [add_assoc] using h
        rw [show d.val - (ex q.1).1 = p'.1.1.1 + p'.2.sum.1.1 from (eq_sub_of_add_eq' hadd).symm]
        exact Wdeg.add_mem h1 hsum2
      by_cases hsub : d.val - (ex q.1).1 ∈ Wdeg
      · rw [dite_eq_left hsub, hprod_eq ⟨d.val - (ex q.1).1, hsub⟩ m (k - (ex q.1).2) hsq, mul_left_comm]
        congr 1; rw [← smul_eq_mul, smul_finsum]
        let cQ : ℂ := ch q.1 * b.repr (bulkProdOrd Y b (fun r => decide (deg r % 2 = 1)) B cor
          (b q.2.2) (decide (deg q.2.2 % 2 = 1)) (b α) q.1 q.2.1) o
        have hre : (∑ᶠ ΛL : List ((Λ × ℤ) × (K →₀ ℕ)),
            cQ • (if ΛL.length = fs.length ∧ ΛL.sum = ((d.val - (ex q.1).1, k - (ex q.1).2), m) then
              ((bulkKoszulSign degK ((ΛL.flatMap fun x => x.2.toMultiset.sort (· ≤ ·)).get) : ℤ) : ℂ) *
                ((ΛL.zip fs).map fun r => elemRW r.2 r.1).prod
            else 0)) =
            ∑ᶠ p' : ((Λ × ℤ) × (K →₀ ℕ)) × List ((Λ × ℤ) × (K →₀ ℕ)),
              cQ • (if (p'.1 :: p'.2).length = fs.length ∧
                  (p'.1 :: p'.2).sum = ((d.val - (ex q.1).1, k - (ex q.1).2), m) then
                ((bulkKoszulSign degK (((p'.1 :: p'.2).flatMap fun x => x.2.toMultiset.sort (· ≤ ·)).get) : ℤ) : ℂ) *
                  (((p'.1 :: p'.2).zip fs).map fun r => elemRW r.2 r.1).prod
              else 0) := by
          refine finsum_eq_finsum_comp_of_support
            (fun p' : ((Λ × ℤ) × (K →₀ ℕ)) × List ((Λ × ℤ) × (K →₀ ℕ)) => p'.1 :: p'.2)
            (fun _ _ h => Prod.ext (List.cons.inj h).1 (List.cons.inj h).2) _ ?_
          intro ΛL hΛ
          cases ΛL with
          | nil =>
            exfalso; apply hΛ
            have hne : (0 : ℕ) ≠ fs.length := by simp [fs]
            rw [ite_eq_right (fun h => hne h.1), smul_zero]
          | cons x xs => exact ⟨(x, xs), rfl⟩
        rw [hre]
        refine finsum_congr fun p' => ?_
        have hcond_iff : ((p'.1 :: p'.2).length = fs.length ∧
            (p'.1 :: p'.2).sum = ((d.val - (ex q.1).1, k - (ex q.1).2), m)) ↔
            ((ex q.1, 0) + p'.1 + p'.2.sum = ((d.val, k), m) ∧ L.length = p'.2.length) := by
          simp only [List.length_cons, List.sum_cons, fs, List.length_map]
          constructor
          · rintro ⟨hlen, hsum⟩
            refine ⟨Prod.ext (Prod.ext ?_ ?_) ?_, by omega⟩
            · have h1 := congrArg (fun x : (Λ × ℤ) × (K →₀ ℕ) => x.1.1) hsum
              change p'.1.1.1 + p'.2.sum.1.1 = d.val - (ex q.1).1 at h1
              change (ex q.1).1 + p'.1.1.1 + p'.2.sum.1.1 = d.val
              rw [add_assoc, h1, add_sub_cancel]
            · have h2 := congrArg (fun x : (Λ × ℤ) × (K →₀ ℕ) => x.1.2) hsum
              change p'.1.1.2 + p'.2.sum.1.2 = k - (ex q.1).2 at h2
              change (ex q.1).2 + p'.1.1.2 + p'.2.sum.1.2 = k; omega
            · have h3 := congrArg Prod.snd hsum
              change 0 + p'.1.2 + p'.2.sum.2 = m; rw [zero_add]; exact h3
          · rintro ⟨hsum, hlen⟩
            refine ⟨by omega, Prod.ext (Prod.ext ?_ ?_) ?_⟩
            · have h1 := congrArg (fun x : (Λ × ℤ) × (K →₀ ℕ) => x.1.1) hsum
              change p'.1.1.1 + p'.2.sum.1.1 = d.val - (ex q.1).1
              exact eq_sub_of_add_eq' (by simpa [add_assoc] using h1)
            · have h2 := congrArg (fun x : (Λ × ℤ) × (K →₀ ℕ) => x.1.2) hsum
              change (ex q.1).2 + p'.1.1.2 + p'.2.sum.1.2 = k at h2
              change p'.1.1.2 + p'.2.sum.1.2 = k - (ex q.1).2; omega
            · have h3 := congrArg Prod.snd hsum
              change p'.1.2 + p'.2.sum.2 = m; simpa using h3
        by_cases hc : (ex q.1, 0) + p'.1 + p'.2.sum = ((d.val, k), m) ∧ L.length = p'.2.length
        · rw [ite_eq_left (hcond_iff.mpr hc), ite_eq_left hc, smul_eq_mul]
          have hm_sum : p'.1.2 + p'.2.sum.2 = m := by have h3 := congrArg Prod.snd hc.1; simpa using h3
          have hsq1 : OddSquarefree p p'.1.2 := by
            rw [hsq_iff]; intro i hi; have hle := (hsq_iff m).mp hsq i hi
            rw [← hm_sum, Finsupp.add_apply] at hle; omega
          have hsq_mem : ∀ y ∈ p'.2, OddSquarefree p y.2 := by
            intro y hy
            have hle_sum : ∀ (ys : List ((Λ × ℤ) × (K →₀ ℕ))) (i : K), y ∈ ys → y.2 i ≤ ys.sum.2 i := by
              intro ys i; induction ys with
              | nil => intro h; simp at h
              | cons z zs ihz =>
                intro h; simp only [List.sum_cons, Prod.snd_add, Finsupp.add_apply]
                rcases List.mem_cons.mp h with rfl | h'
                · omega
                · have := ihz h'; omega
            rw [hsq_iff]; intro i hi; have hle := (hsq_iff m).mp hsq i hi
            have hle2 := hle_sum p'.2 i hy; rw [← hm_sum, Finsupp.add_apply] at hle; omega
          have he1 : elemRW (f_RW q.2.2) p'.1 = f_val p'.1.1 p'.1.2 q.2.2 := by
            dsimp only [elemRW]
            by_cases h1W : p'.1.1.1 ∈ Wdeg
            · rw [dite_eq_left h1W, hf_eq q.2.2 ⟨p'.1.1.1, h1W⟩ p'.1.2 p'.1.1.2 hsq1]
            · rw [dite_eq_right h1W, hf_supp p'.1.1 p'.1.2 h1W q.2.2]
          have he2 : ((p'.2.zip (L.map τ_RW)).map fun r => elemRW r.2 r.1).prod =
              ((p'.2.zip L).map fun r => b.repr (τ r.1.1 r.1.2) r.2).prod := by
            have hzip : ∀ (ys : List ((Λ × ℤ) × (K →₀ ℕ))) (Ls : List (Fin N)),
                (ys.zip (Ls.map τ_RW)).map (fun r => elemRW r.2 r.1) =
                (ys.zip Ls).map (fun r => elemRW (τ_RW r.2) r.1) := by
              intro ys; induction ys with
              | nil => intro _; simp
              | cons y ys ihy =>
                intro Ls; cases Ls with | nil => simp | cons t ts => simp [ihy ts]
            rw [hzip p'.2 L]; congr 1
            refine List.map_congr_left fun r hr => ?_
            have hr1 : r.1 ∈ p'.2 := (List.of_mem_zip hr).1
            dsimp only [elemRW]
            by_cases hrW : r.1.1.1 ∈ Wdeg
            · rw [dite_eq_left hrW, hτ_RW, ite_eq_left ⟨rfl, hsq_mem r.1 hr1⟩]
            · rw [dite_eq_right hrW, hτ_supp r.1.1 _ hrW, map_zero, Finsupp.zero_apply]
          simp only [fs, List.zip_cons_cons, List.map_cons, List.prod_cons]
          rw [he1, he2]; dsimp only [cQ, L]; ring
        · rw [ite_eq_right (fun h => hc (hcond_iff.mp h)), ite_eq_right hc, smul_zero]
      · rw [dite_eq_right hsub, mul_zero, mul_zero]; symm
        rw [show sgn m (deg o) * _ = 0 from by
          rw [finsum_eq_zero_of_forall_eq_zero fun p' => ?_, mul_zero]
          by_cases hc : (ex q.1, 0) + p'.1 + p'.2.sum = ((d.val, k), m) ∧
              (q.2.1.toMultiset.sort (· ≤ ·)).length = p'.2.length
          · rw [ite_eq_left hc]
            by_cases h1W : p'.1.1.1 ∈ Wdeg
            · by_cases h2W : ∀ y ∈ p'.2, y.1.1 ∈ Wdeg
              · exact absurd (hmem_W p' hc.1 h1W h2W) hsub
              · push Not at h2W; obtain ⟨y, hy, hyW⟩ := h2W
                obtain ⟨i, hi, rfl⟩ := List.get_of_mem hy
                have hlen_lt : i.val < (p'.2.zip (q.2.1.toMultiset.sort (· ≤ ·))).length := by
                  rw [List.length_zip, hc.2, min_self]; exact i.isLt
                have hmem_z : (p'.2.get i, (q.2.1.toMultiset.sort (· ≤ ·)).get ⟨i.val, by omega⟩) ∈
                    p'.2.zip (q.2.1.toMultiset.sort (· ≤ ·)) := by
                  rw [List.mem_iff_get]; exact ⟨⟨i.val, hlen_lt⟩, by simp⟩
                have hz0 : b.repr (τ (p'.2.get i).1 (p'.2.get i).2)
                    ((q.2.1.toMultiset.sort (· ≤ ·)).get ⟨i.val, by omega⟩) = 0 := by
                  rw [hτ_supp _ _ hyW, map_zero, Finsupp.zero_apply]
                rw [List.prod_eq_zero (List.mem_map.mpr ⟨_, hmem_z, hz0⟩), mul_zero, zero_mul, zero_mul]
            · rw [hf_supp p'.1.1 p'.1.2 h1W q.2.2, mul_zero, zero_mul]
          · rw [ite_eq_right hc]]
    have hsum_coefW : coefW (∑ q ∈ S, termRW_gen f_RW τ_RW o α q) d m k 0 =
        ∑ q ∈ S, coefW (termRW_gen f_RW τ_RW o α q) d m k 0 := by
      dsimp only [coefW]
      rw [NovikovSeries.coeff_sum, superCoeff_sum, HahnSeries.coeff_sum]
      simp only [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    rw [hsum_coefW]; simp_rw [hsingle_q]; rw [← Finset.mul_sum]; congr 1
    let Ffull (s : C × ((Λ × ℤ) × (K →₀ ℕ)) × List ((Λ × ℤ) × (K →₀ ℕ)) × (Fin N →₀ ℕ) × Fin N) : ℂ :=
      if (ex s.1, 0) + s.2.1 + s.2.2.1.sum = ((d.val, k), m) ∧
          (s.2.2.2.1.toMultiset.sort (· ≤ ·)).length = s.2.2.1.length then
        ch s.1 *
        ((bulkKoszulSign degK (((s.2.1 :: s.2.2.1).flatMap fun x => x.2.toMultiset.sort (· ≤ ·)).get) : ℤ) : ℂ) *
        ((s.2.2.1.zip (s.2.2.2.1.toMultiset.sort (· ≤ ·))).map
          fun r => b.repr (τ r.1.1 r.1.2) r.2).prod *
        f_val s.2.1.1 s.2.1.2 s.2.2.2.2 *
        b.repr (bulkProdOrd Y b (fun r => decide (deg r % 2 = 1)) B cor
          (b s.2.2.2.2) (decide (deg s.2.2.2.2 % 2 = 1)) (b α) s.1 s.2.2.2.1) o
      else 0
    let Sfull : Finset (C × ((Λ × ℤ) × (K →₀ ℕ)) × List ((Λ × ℤ) × (K →₀ ℕ)) × (Fin N →₀ ℕ) × Fin N) :=
      S.biUnion fun q => (hfin_τ.toFinset.filter fun u => u.1 = q.1).image fun u =>
        (q.1, u.2.1, u.2.2, q.2.1, q.2.2)
    have hsupp_full : Function.support Ffull ⊆ (Sfull : Set _) := by
      intro s hs; rw [Function.mem_support] at hs
      have hc : (ex s.1, 0) + s.2.1 + s.2.2.1.sum = ((d.val, k), m) ∧
          (s.2.2.2.1.toMultiset.sort (· ≤ ·)).length = s.2.2.1.length := by
        by_contra hc; exact hs (ite_eq_right hc)
      have h1ok : f_ok s.2.1.1 s.2.1.2 := by
        by_contra hnok; apply hs; dsimp only [Ffull]
        rw [ite_eq_left hc, hf_ok _ _ _ hnok, mul_zero, zero_mul]
      have h2ne : ∀ y ∈ s.2.2.1, τ y.1 y.2 ≠ 0 := by
        intro y hy h0; apply hs; dsimp only [Ffull]; rw [ite_eq_left hc]
        obtain ⟨i, hi, rfl⟩ := List.get_of_mem hy
        have hlen_lt : i.val < (s.2.2.1.zip (s.2.2.2.1.toMultiset.sort (· ≤ ·))).length := by
          rw [List.length_zip, hc.2, min_self]; exact i.isLt
        have hmem_z : (s.2.2.1.get i, (s.2.2.2.1.toMultiset.sort (· ≤ ·)).get ⟨i.val, by omega⟩) ∈
            s.2.2.1.zip (s.2.2.2.1.toMultiset.sort (· ≤ ·)) := by
          rw [List.mem_iff_get]; exact ⟨⟨i.val, hlen_lt⟩, by simp⟩
        have hz0 : b.repr (τ (s.2.2.1.get i).1 (s.2.2.1.get i).2)
            ((s.2.2.2.1.toMultiset.sort (· ≤ ·)).get ⟨i.val, by omega⟩) = 0 := by
          rw [h0, map_zero, Finsupp.zero_apply]
        rw [List.prod_eq_zero (List.mem_map.mpr ⟨_, hmem_z, hz0⟩), mul_zero, zero_mul, zero_mul]
      have hbne : b.repr (bulkProdOrd Y b (fun r => decide (deg r % 2 = 1)) B cor
          (b s.2.2.2.2) (decide (deg s.2.2.2.2 % 2 = 1)) (b α) s.1 s.2.2.2.1) o ≠ 0 := fun h0 => hs (by
        dsimp only [Ffull]; rw [ite_eq_left hc, h0, mul_zero])
      have hqS : (s.1, s.2.2.2.1, s.2.2.2.2) ∈ S := hS_cover s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2 hc.1 hc.2 h1ok h2ne hbne
      refine Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨(s.1, s.2.2.2.1, s.2.2.2.2), hqS,
        Finset.mem_image.mpr ⟨(s.1, s.2.1, s.2.2.1), Finset.mem_filter.mpr
          ⟨(Set.Finite.mem_toFinset _).mpr ⟨hc.1, h1ok, h2ne⟩, rfl⟩, rfl⟩⟩)
    change _ = ∑ᶠ s, Ffull s
    rw [finsum_eq_sum_of_support_subset Ffull hsupp_full]
    have hdisjS : Set.PairwiseDisjoint (S : Set (C × (Fin N →₀ ℕ) × Fin N)) (fun q =>
        (hfin_τ.toFinset.filter fun u => u.1 = q.1).image fun u => (q.1, u.2.1, u.2.2, q.2.1, q.2.2)) := by
      intro q1 _ q2 _ hne
      change Disjoint _ _; rw [Finset.disjoint_left]; intro s h1 h2
      simp only [Finset.mem_image] at h1 h2
      obtain ⟨_, _, rfl⟩ := h1; obtain ⟨_, _, h⟩ := h2
      exact hne (Prod.ext (congrArg Prod.fst h).symm
        (Prod.ext (congrArg (fun x => x.2.2.2.1) h).symm (congrArg (fun x => x.2.2.2.2) h).symm))
    dsimp only [Sfull]
    rw [Finset.sum_biUnion hdisjS]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_image (fun u1 hu1 u2 hu2 h => Prod.ext
      ((Finset.mem_filter.mp hu1).2.trans (Finset.mem_filter.mp hu2).2.symm)
      (Prod.ext (congrArg (fun x => x.2.1) h) (congrArg (fun x => x.2.2.1) h)))]
    let Pset : Finset (((Λ × ℤ) × (K →₀ ℕ)) × List ((Λ × ℤ) × (K →₀ ℕ))) :=
      (hfin_τ.toFinset.filter fun u => u.1 = q.1).image fun u => (u.2.1, u.2.2)
    have hsupp_q : Function.support (fun p' : ((Λ × ℤ) × (K →₀ ℕ)) × List ((Λ × ℤ) × (K →₀ ℕ)) =>
        Ffull (q.1, p'.1, p'.2, q.2.1, q.2.2)) ⊆ (Pset : Set _) := by
      intro p' hp'; rw [Function.mem_support] at hp'
      have hc : (ex q.1, 0) + p'.1 + p'.2.sum = ((d.val, k), m) ∧
          (q.2.1.toMultiset.sort (· ≤ ·)).length = p'.2.length := by
        by_contra hc; exact hp' (ite_eq_right hc)
      have h1ok : f_ok p'.1.1 p'.1.2 := by
        by_contra hnok; apply hp'; dsimp only [Ffull]
        rw [ite_eq_left hc, hf_ok _ _ _ hnok, mul_zero, zero_mul]
      have h2ne : ∀ y ∈ p'.2, τ y.1 y.2 ≠ 0 := by
        intro y hy h0; apply hp'; dsimp only [Ffull]; rw [ite_eq_left hc]
        obtain ⟨i, hi, rfl⟩ := List.get_of_mem hy
        have hlen_lt : i.val < (p'.2.zip (q.2.1.toMultiset.sort (· ≤ ·))).length := by
          rw [List.length_zip, hc.2, min_self]; exact i.isLt
        have hmem_z : (p'.2.get i, (q.2.1.toMultiset.sort (· ≤ ·)).get ⟨i.val, by omega⟩) ∈
            p'.2.zip (q.2.1.toMultiset.sort (· ≤ ·)) := by
          rw [List.mem_iff_get]; exact ⟨⟨i.val, hlen_lt⟩, by simp⟩
        have hz0 : b.repr (τ (p'.2.get i).1 (p'.2.get i).2)
            ((q.2.1.toMultiset.sort (· ≤ ·)).get ⟨i.val, by omega⟩) = 0 := by
          rw [h0, map_zero, Finsupp.zero_apply]
        rw [List.prod_eq_zero (List.mem_map.mpr ⟨_, hmem_z, hz0⟩), mul_zero, zero_mul, zero_mul]
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(q.1, p'.1, p'.2),
        Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr ⟨hc.1, h1ok, h2ne⟩, rfl⟩, rfl⟩)
    change ∑ᶠ p' : ((Λ × ℤ) × (K →₀ ℕ)) × List ((Λ × ℤ) × (K →₀ ℕ)), Ffull (q.1, p'.1, p'.2, q.2.1, q.2.2) = _
    rw [finsum_eq_sum_of_support_subset _ hsupp_q,
      Finset.sum_image (fun u1 hu1 u2 hu2 h => Prod.ext
        ((Finset.mem_filter.mp hu1).2.trans (Finset.mem_filter.mp hu2).2.symm)
        (Prod.ext (congrArg Prod.fst h) (congrArg Prod.snd h)))]
  -- NOW PROVE THE MATRIX IDENTITY ENTRYWISE AND COEFFICIENTWISE!
  ext o α d m k z
  change coefW ((MD_slice.map σ + ∑ a : K, J_div a * (M_slice a).map σ) o α) d m k z =
    coefW (MD_target o α) d m k z
  have hmat_entry : (MD_slice.map σ + ∑ a : K, J_div a * (M_slice a).map σ) o α =
      σ (MD_slice o α) + ∑ a : K, J_div a o o * σ (M_slice a o α) := by
    rw [Matrix.add_apply, Matrix.map_apply, Matrix.sum_apply]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    dsimp only [J_div]
    rw [Matrix.diagonal_mul, Matrix.map_apply, Matrix.diagonal_apply_eq]
  rw [hmat_entry]
  have hdiv_supp : ∀ τ : (Λ × ℤ) → (K →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ,
      (∀ l m, l.1 ∉ Wdeg → τ l m = 0) →
      ∀ l m, l.1 ∉ Wdeg → divisorLetterFamily wt ξ τ l m = 0 := by
    intro τ hτ l m hl
    rw [divisorLetterFamily_def, hτ l m hl, smul_zero, zero_add]
    have hne : (l, m) ≠ 0 := fun h0 => hl (by
      have hl0 : l = 0 := congrArg Prod.fst h0; rw [hl0]; exact Wdeg.zero_mem)
    rw [ite_eq_right hne]
  have hτ_slice_z0 : ∀ t d' m' k' z', z' ≠ 0 → coefW (τ_slice_RW t) d' m' k' z' = 0 :=
    fun t d' m' k' z' hz' => by dsimp only [coefW]; rw [hτ_slice_RW, ite_eq_right (fun h => hz' h.1)]
  have hτ_target_z0 : ∀ t d' m' k' z', z' ≠ 0 → coefW (τ_target_RW t) d' m' k' z' = 0 :=
    fun t d' m' k' z' hz' => by dsimp only [coefW]; rw [hτ_target_RW, ite_eq_right (fun h => hz' h.1)]
  have hdiv_slice_z0 : ∀ t d' m' k' z', z' ≠ 0 → coefW (div_RW τ_slice_RW t) d' m' k' z' = 0 :=
    fun t d' m' k' z' hz' => by
      rw [hdiv_RW_coefW τ_slice τ_slice_RW hτ_slice_RW, ite_eq_right (fun h => hz' h.1)]
  have hdiv_target_z0 : ∀ t d' m' k' z', z' ≠ 0 → coefW (div_RW τ_target_RW t) d' m' k' z' = 0 :=
    fun t d' m' k' z' hz' => by
      rw [hdiv_RW_coefW τ_target τ_target_RW hτ_target_RW, ite_eq_right (fun h => hz' h.1)]
  have hDL_slice_z0 : ∀ a t d' m' k' z', z' ≠ 0 → coefW (D_L a (τ_slice_RW t)) d' m' k' z' = 0 :=
    fun a t d' m' k' z' hz' => by rw [hDL_coefW, hτ_slice_z0 t d' _ k' z' hz', mul_zero]
  have hDL_slice_eq : ∀ a t d' m' k', OddSquarefree p m' →
      coefW (D_L a (τ_slice_RW t)) d' m' k' 0 =
        ((fourierLeftBulkCoefficient degK a m' : ℤ) : ℂ) *
          b.repr (τ_slice (d'.val, k') (m' + Finsupp.single a 1)) t := by
    intro a t d' m' k' _
    rw [hDL_coefW]; dsimp only [coefW]; rw [hτ_slice_RW]
    by_cases hsq_a : OddSquarefree p (m' + Finsupp.single a 1)
    · rw [ite_eq_left ⟨rfl, hsq_a⟩]
    · rw [ite_eq_right (fun h => hsq_a h.2), mul_zero]
      have hex : ∃ i, Odd (degK i) ∧ 1 < m' i + Finsupp.single a 1 i := by
        by_contra hno; apply hsq_a; rw [hsq_iff]; intro i hi; rw [Finsupp.add_apply]
        by_contra hgt; exact hno ⟨i, hi, by omega⟩
      rw [fourierLeftBulkCoefficient_def, ite_eq_left hex, Int.cast_zero, zero_mul]
  by_cases hzm : z = 0 ∧ OddSquarefree p m
  · obtain ⟨rfl, hsq⟩ := hzm
    let sD := (finite_add_eq_of_energy hpos hfin_eW d).toFinset
    let Nset (d₂ : Wdeg) (m₂ : K →₀ ℕ) : Finset (Wdeg × (K →₀ ℕ)) :=
      (novikovSuper_monomials_finite (par := p) (energy := eW) hpos hfin_eW u hu d₂ m₂).toFinset
    let loJ (a : K) (d₁ : Wdeg) (m₁ : K →₀ ℕ) : ℤ :=
      (hHahn_low (((J_div a o o).coeff d₁).coeff m₁)).choose
    let wA (d₂ : Wdeg) (m₂ : K →₀ ℕ) (t : Wdeg × (K →₀ ℕ)) : A∞ :=
      HahnSeries.mapRingHom (LaurentPolynomial.C : ℂ →+* LaurentPolynomial ℂ)
        (((NovikovSeries.single t.1 (1 : SuperMvPowerSeries p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ))) *
          (List.map (fun i => u i ^ t.2 i) t.2.support.sort).prod).coeff d₂).coeff m₂)
    let loW (d₂ : Wdeg) (m₂ : K →₀ ℕ) (t : Wdeg × (K →₀ ℕ)) : ℤ := (hHahn_low (wA d₂ m₂ t)).choose
    let loSD (t : Wdeg × (K →₀ ℕ)) : ℤ := (hlow_MD_slice o α t.1 t.2).choose
    let loSB (a : K) (t : Wdeg × (K →₀ ℕ)) : ℤ := (hlow_M_slice a o α t.1 t.2).choose
    let targetFin : Finset (C × (Fin N →₀ ℕ) × Fin N) :=
      (hfin_MD_target (d.val, k) m).toFinset.biUnion fun s =>
        ((Finset.univ : Finset (Fin N)).finsupp (fun _ => Finset.range (s.2.2.length + 1))).biUnion fun P₁ =>
          Finset.univ.image fun i₀ => (s.1, P₁, i₀)
    let sliceDivFin (d' : Wdeg) (m' : K →₀ ℕ) (k' : ℤ) : Finset (C × (Fin N →₀ ℕ) × Fin N) :=
      (hfin_MD_slice (d'.val, k') m').toFinset.biUnion fun s =>
        ((Finset.univ : Finset (Fin N)).finsupp (fun _ => Finset.range (s.2.2.length + 1))).biUnion fun P₁ =>
          Finset.univ.image fun i₀ => (s.1, P₁, i₀)
    let sliceBulkFin (a : K) (d' : Wdeg) (m' : K →₀ ℕ) (k' : ℤ) : Finset (C × (Fin N →₀ ℕ) × Fin N) :=
      (hfin_M_slice a (d'.val, k') m').toFinset.biUnion fun s =>
        ((Finset.univ : Finset (Fin N)).finsupp (fun _ => Finset.range (s.2.2.length + 1))).biUnion fun P₁ =>
          Finset.univ.image fun i₀ => (s.1, P₁, i₀)
    let S_fin : Finset (C × (Fin N →₀ ℕ) × Fin N) :=
      targetFin ∪
      ((Nset d m).biUnion fun t =>
        (Finset.Icc (loSD t) (k - loW d m t)).biUnion fun k₃ => sliceDivFin t.1 t.2 k₃) ∪
      ((Finset.univ : Finset K).biUnion fun a => sD.biUnion fun dd =>
        (Finset.HasAntidiagonal.antidiagonal m).biUnion fun mm => (Nset dd.2 mm.2).biUnion fun t =>
          (Finset.Icc (loSB a t) (k - loJ a dd.1 mm.1 - loW dd.2 mm.2 t)).biUnion fun k₃ =>
            sliceBulkFin a t.1 t.2 k₃)
    let M_trunc_div_slice : RW := ∑ q ∈ S_fin, termRW_gen (div_RW τ_slice_RW) τ_slice_RW o α q
    let M_trunc_bulk_slice (a : K) : RW := ∑ q ∈ S_fin, termRW_gen (fun t => D_L a (τ_slice_RW t)) τ_slice_RW o α q
    let M_trunc_div_target : RW := ∑ q ∈ S_fin, termRW_gen (div_RW τ_target_RW) τ_target_RW o α q
    -- Step A: Exact algebraic identity in `RW`!
    have halg : σ M_trunc_div_slice + ∑ a : K, J_div a o o * σ (M_trunc_bulk_slice a) = M_trunc_div_target := by
      dsimp only [M_trunc_div_slice, M_trunc_bulk_slice, M_trunc_div_target]
      rw [map_sum]
      simp_rw [map_sum, Finset.mul_sum]
      rw [Finset.sum_comm, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      dsimp only [termRW_gen]
      let cQ : ℂ := ch q.1 * b.repr (bulkProdOrd Y b (fun r => decide (deg r % 2 = 1)) B cor
        (b q.2.2) (decide (deg q.2.2 % 2 = 1)) (b α) q.1 q.2.1) o
      have hmul_smul : ∀ (c : A∞) (x y : RW), x * (c • y) = c • (x * y) := by
        intro c x y
        refine NovikovSeries.ext fun d' => SuperMvPowerSeries.ext (funext fun m' => ?_)
        let sD' := (finite_add_eq_of_energy hpos hfin_eW d').toFinset
        rw [NovikovSeries.coeff_smul, SuperMvPowerSeries.coeff_smul,
          NovikovSeries.coeff_mul_eq_sum (s := sD')
            (fun q hq => (Set.Finite.mem_toFinset _).mp hq)
            (fun u' v' huv _ _ => (Set.Finite.mem_toFinset _).mpr huv),
          NovikovSeries.coeff_mul_eq_sum (s := sD')
            (fun q hq => (Set.Finite.mem_toFinset _).mp hq)
            (fun u' v' huv _ _ => (Set.Finite.mem_toFinset _).mpr huv),
          superCoeff_sum, superCoeff_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        by_cases hsq' : OddSquarefree p m'
        · rw [SuperMvPowerSeries.coeff_mul _ _ hsq', SuperMvPowerSeries.coeff_mul _ _ hsq', Finset.smul_sum]
          simp only [show ∀ n : ℕ, (AlgHom.id A∞ A∞) ^ n = AlgHom.id A∞ A∞ from fun n => one_pow n, AlgHom.id_apply]
          refine Finset.sum_congr rfl fun mm _ => ?_
          rw [NovikovSeries.coeff_smul, SuperMvPowerSeries.coeff_smul, smul_eq_mul, smul_eq_mul]
          rcases Int.units_eq_one_or ((-1 : ℤˣ) ^ koszulExponent p mm.1 mm.2) with hu | hu
          · rw [hu, one_smul, one_smul]; ring
          · rw [hu, Units.neg_smul, one_smul, Units.neg_smul, one_smul]; ring
        · rw [SuperMvPowerSeries.coeff_eq_zero_of_not_oddSquarefree _ hsq',
            SuperMvPowerSeries.coeff_eq_zero_of_not_oddSquarefree _ hsq', smul_zero]
      have hdiv_term : σ ((HahnSeries.single (0 : ℤ) (LaurentPolynomial.C cQ)) •
          twRow (deg o) (e_dd q.1 * (div_RW τ_slice_RW q.2.2 *
            ((q.2.1.toMultiset.sort (· ≤ ·)).map τ_slice_RW).prod))) =
          (HahnSeries.single (0 : ℤ) (LaurentPolynomial.C cQ)) •
            twRow (deg o) (e_dd q.1 * (σ (div_RW τ_slice_RW q.2.2) *
              ((q.2.1.toMultiset.sort (· ≤ ·)).map τ_target_RW).prod)) := by
        rw [hσ_smul, hσ_twRow, RingHom.map_mul σ, RingHom.map_mul σ, hσ_edd,
          map_list_prod, List.map_map, show (σ ∘ τ_slice_RW) = τ_target_RW from funext hσ_τ]
      have hbulk_term : ∀ a : K,
          J_div a o o * σ ((HahnSeries.single (0 : ℤ) (LaurentPolynomial.C cQ)) •
            twRow (deg o) (e_dd q.1 * (D_L a (τ_slice_RW q.2.2) *
              ((q.2.1.toMultiset.sort (· ≤ ·)).map τ_slice_RW).prod))) =
          (HahnSeries.single (0 : ℤ) (LaurentPolynomial.C cQ)) •
            twRow (deg o) (e_dd q.1 * ((DcurveWt (W a) * σ (D_L a (τ_slice_RW q.2.2))) *
              ((q.2.1.toMultiset.sort (· ≤ ·)).map τ_target_RW).prod)) := by
        intro a
        have hJ_tw : J_div a o o = twRow (deg o) (DcurveWt (W a)) := by
          dsimp only [J_div]; rw [Matrix.diagonal_apply_eq, htw_DW]
        rw [hσ_smul, hmul_smul, hJ_tw, hσ_twRow, ← RingHom.map_mul (twRow (deg o)),
          RingHom.map_mul σ, RingHom.map_mul σ, hσ_edd,
          map_list_prod, List.map_map, show (σ ∘ τ_slice_RW) = τ_target_RW from funext hσ_τ]
        congr 2
        calc DcurveWt (W a) * (e_dd q.1 * (σ (D_L a (τ_slice_RW q.2.2)) *
              ((q.2.1.toMultiset.sort (· ≤ ·)).map τ_target_RW).prod))
            = (DcurveWt (W a) * e_dd q.1) * (σ (D_L a (τ_slice_RW q.2.2)) *
              ((q.2.1.toMultiset.sort (· ≤ ·)).map τ_target_RW).prod) := by rw [mul_assoc]
          _ = (e_dd q.1 * DcurveWt (W a)) * (σ (D_L a (τ_slice_RW q.2.2)) *
              ((q.2.1.toMultiset.sort (· ≤ ·)).map τ_target_RW).prod) := by rw [he_dd_comm]
          _ = e_dd q.1 * ((DcurveWt (W a) * σ (D_L a (τ_slice_RW q.2.2))) *
              ((q.2.1.toMultiset.sort (· ≤ ·)).map τ_target_RW).prod) := by simp only [mul_assoc]
      have hsmul_add_RW : ∀ (c : A∞) (x y : RW), c • x + c • y = c • (x + y) := fun c x y =>
        NovikovSeries.ext fun d' => SuperMvPowerSeries.ext (funext fun m' => by
          rw [NovikovSeries.coeff_add, SuperMvPowerSeries.coeff_add,
            NovikovSeries.coeff_smul, SuperMvPowerSeries.coeff_smul,
            NovikovSeries.coeff_smul, SuperMvPowerSeries.coeff_smul,
            NovikovSeries.coeff_smul, SuperMvPowerSeries.coeff_smul,
            NovikovSeries.coeff_add, SuperMvPowerSeries.coeff_add, smul_add])
      rw [hdiv_term, Finset.sum_congr rfl fun a _ => hbulk_term a,
        ← Finset.smul_sum, hsmul_add_RW,
        ← map_sum, ← map_add, ← Finset.mul_sum, ← mul_add,
        ← Finset.sum_mul, ← add_mul]
      congr 4
      dsimp only [div_RW]
      rw [map_add, hσ_ξ, add_right_comm, ← hσ_chain (τ_slice_RW q.2.2), hσ_τ q.2.2]
    -- Step B: Target truncation matches `MD_target` at `(d, m, k, 0)`.
    have htarget_eq : coefW M_trunc_div_target d m k 0 = coefW (MD_target o α) d m k 0 := by
      dsimp only [coefW]; rw [hMD_target, ite_eq_left ⟨rfl, hsq⟩]
      refine htermRW_gen_sum_eq (fun l' m' t => b.repr (divisorLetterFamily wt ξ τ_target l' m') t)
        (fun l' m' => divisorLetterFamily wt ξ τ_target l' m' ≠ 0)
        τ_target (div_RW τ_target_RW) τ_target_RW
        (fun l' m' t h => by push Not at h; rw [h, map_zero, Finsupp.zero_apply])
        (fun l' m' hl t => by rw [hdiv_supp τ_target hτ_target_supp l' m' hl, map_zero, Finsupp.zero_apply])
        hτ_target_supp hdiv_target_z0
        (fun t d' m' k' hsq' => by rw [hdiv_RW_coefW τ_target τ_target_RW hτ_target_RW, ite_eq_left ⟨rfl, hsq'⟩])
        hτ_target_RW o α d m k hsq (hfin_MD_target (d.val, k) m) S_fin ?_
      intro dd φ Λ₁ P₁ i₀ hsum hlen h1ne h2ne _
      refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨(dd, φ, Λ₁),
        (Set.Finite.mem_toFinset _).mpr ⟨hsum, h1ne, h2ne⟩, Finset.mem_biUnion.mpr ⟨P₁, ?_,
          Finset.mem_image.mpr ⟨i₀, Finset.mem_univ _, rfl⟩⟩⟩))
      rw [Finset.mem_finsupp_iff]
      refine ⟨Finset.subset_univ _, fun i _ => Finset.mem_range.mpr ?_⟩
      have hcnt : P₁ i ≤ (P₁.toMultiset.sort (· ≤ ·)).length := by
        rw [Multiset.length_sort, ← Finsupp.count_toMultiset]; exact Multiset.count_le_card i P₁.toMultiset
      dsimp only; omega
    -- Step C1: `σ (MD_slice o α)` matches `σ M_trunc_div_slice` at `(d, m, k, 0)`.
    have hslice_div_eq : coefW (σ (MD_slice o α)) d m k 0 = coefW (σ M_trunc_div_slice) d m k 0 := by
      dsimp only [coefW]; refine congrArg (fun p : LaurentPolynomial ℂ => p.coeff 0) ?_
      have hrow1 := (loopBulkSubstitution_iff_rowSum p eW hpos hfin_eW u hu (MD_slice o α)
        (σ (MD_slice o α))).mp (hσ _) d m
      have hrow2 := (loopBulkSubstitution_iff_rowSum p eW hpos hfin_eW u hu M_trunc_div_slice
        (σ M_trunc_div_slice)).mp (hσ _) d m
      rw [hrow1, hrow2, HahnSeries.coeff_sum, HahnSeries.coeff_sum]
      refine Finset.sum_congr rfl fun t ht => ?_
      refine hHahn_mul_congr (wA d m t) _ _ (loW d m t) k ?_ ?_
      · exact (hHahn_low (wA d m t)).choose_spec
      · intro k₃ hk₃
        apply LaurentPolynomial.ext; intro z'
        change coefW (MD_slice o α) t.1 t.2 k₃ z' = coefW M_trunc_div_slice t.1 t.2 k₃ z'
        by_cases hz' : z' = 0
        · subst hz'
          by_cases hsq_t : OddSquarefree p t.2
          · by_cases hlow_k3 : k₃ < loSD t
            · have hno := (hlow_MD_slice o α t.1 t.2).choose_spec k₃ hlow_k3
              have hL0 : coefW (MD_slice o α) t.1 t.2 k₃ 0 = 0 := by
                dsimp only [coefW]; rw [hMD_slice, ite_eq_left ⟨rfl, hsq_t⟩]
                rw [finsum_eq_zero_of_forall_eq_zero fun s => ?_, mul_zero]
                by_cases hc : (ex s.1, 0) + s.2.1 + s.2.2.1.sum = ((t.1.val, k₃), t.2) ∧
                    (s.2.2.2.1.toMultiset.sort (· ≤ ·)).length = s.2.2.1.length
                · rw [ite_eq_left hc]
                  by_cases h1 : divisorLetterFamily wt ξ τ_slice s.2.1.1 s.2.1.2 = 0
                  · rw [h1, map_zero, Finsupp.zero_apply, mul_zero, zero_mul]
                  · by_cases h2 : ∀ y ∈ s.2.2.1, τ_slice y.1 y.2 ≠ 0
                    · by_cases h3 : b.repr (bulkProdOrd Y b (fun r => decide (deg r % 2 = 1)) B cor
                          (b s.2.2.2.2) (decide (deg s.2.2.2.2 % 2 = 1)) (b α) s.1 s.2.2.2.1) o = 0
                      · rw [h3, mul_zero]
                      · exact absurd (hno s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2 hc.1 hc.2 h1 h2 h3) id
                    · push Not at h2; obtain ⟨y, hy, hy0⟩ := h2
                      obtain ⟨i, hi, rfl⟩ := List.get_of_mem hy
                      have hlen_lt : i.val < (s.2.2.1.zip (s.2.2.2.1.toMultiset.sort (· ≤ ·))).length := by
                        rw [List.length_zip, hc.2, min_self]; exact i.isLt
                      have hmem_z : (s.2.2.1.get i, (s.2.2.2.1.toMultiset.sort (· ≤ ·)).get ⟨i.val, by omega⟩) ∈
                          s.2.2.1.zip (s.2.2.2.1.toMultiset.sort (· ≤ ·)) := by
                        rw [List.mem_iff_get]; exact ⟨⟨i.val, hlen_lt⟩, by simp⟩
                      have hz0 : b.repr (τ_slice (s.2.2.1.get i).1 (s.2.2.1.get i).2)
                          ((s.2.2.2.1.toMultiset.sort (· ≤ ·)).get ⟨i.val, by omega⟩) = 0 := by
                        rw [hy0, map_zero, Finsupp.zero_apply]
                      rw [List.prod_eq_zero (List.mem_map.mpr ⟨_, hmem_z, hz0⟩), mul_zero, zero_mul, zero_mul]
                · rw [ite_eq_right hc]
              have hR0 : coefW M_trunc_div_slice t.1 t.2 k₃ 0 = 0 := by
                rw [htermRW_gen_sum_eq (fun l' m' t' => b.repr (divisorLetterFamily wt ξ τ_slice l' m') t')
                  (fun l' m' => divisorLetterFamily wt ξ τ_slice l' m' ≠ 0)
                  τ_slice (div_RW τ_slice_RW) τ_slice_RW
                  (fun l' m' t' h => by push Not at h; rw [h, map_zero, Finsupp.zero_apply])
                  (fun l' m' hl t' => by rw [hdiv_supp τ_slice hτ_slice_supp l' m' hl, map_zero, Finsupp.zero_apply])
                  hτ_slice_supp hdiv_slice_z0
                  (fun t' d' m' k' hsq' => by rw [hdiv_RW_coefW τ_slice τ_slice_RW hτ_slice_RW, ite_eq_left ⟨rfl, hsq'⟩])
                  hτ_slice_RW o α t.1 t.2 k₃ hsq_t (hfin_MD_slice (t.1.val, k₃) t.2) S_fin
                  (fun dd' φ Λ₁ P₁ i₀ hsum hlen h1ne h2ne hbne =>
                    absurd (hno dd' φ Λ₁ P₁ i₀ hsum hlen h1ne h2ne hbne) id)]
                dsimp only [coefW] at hL0; rw [hMD_slice, ite_eq_left ⟨rfl, hsq_t⟩] at hL0; exact hL0
              rw [hL0, hR0]
            · dsimp only [coefW]; rw [hMD_slice, ite_eq_left ⟨rfl, hsq_t⟩]; symm
              refine htermRW_gen_sum_eq (fun l' m' t' => b.repr (divisorLetterFamily wt ξ τ_slice l' m') t')
                (fun l' m' => divisorLetterFamily wt ξ τ_slice l' m' ≠ 0)
                τ_slice (div_RW τ_slice_RW) τ_slice_RW
                (fun l' m' t' h => by push Not at h; rw [h, map_zero, Finsupp.zero_apply])
                (fun l' m' hl t' => by rw [hdiv_supp τ_slice hτ_slice_supp l' m' hl, map_zero, Finsupp.zero_apply])
                hτ_slice_supp hdiv_slice_z0
                (fun t' d' m' k' hsq' => by rw [hdiv_RW_coefW τ_slice τ_slice_RW hτ_slice_RW, ite_eq_left ⟨rfl, hsq'⟩])
                hτ_slice_RW o α t.1 t.2 k₃ hsq_t (hfin_MD_slice (t.1.val, k₃) t.2) S_fin ?_
              intro dd' φ Λ₁ P₁ i₀ hsum hlen h1ne h2ne _
              refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨t, ht,
                Finset.mem_biUnion.mpr ⟨k₃, Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
                Finset.mem_biUnion.mpr ⟨(dd', φ, Λ₁), (Set.Finite.mem_toFinset _).mpr ⟨hsum, h1ne, h2ne⟩,
                Finset.mem_biUnion.mpr ⟨P₁, ?_, Finset.mem_image.mpr ⟨i₀, Finset.mem_univ _, rfl⟩⟩⟩⟩⟩))
              rw [Finset.mem_finsupp_iff]
              refine ⟨Finset.subset_univ _, fun i _ => Finset.mem_range.mpr ?_⟩
              have hcnt : P₁ i ≤ (P₁.toMultiset.sort (· ≤ ·)).length := by
                rw [Multiset.length_sort, ← Finsupp.count_toMultiset]; exact Multiset.count_le_card i P₁.toMultiset
              dsimp only; omega
          · dsimp only [coefW]
            rw [((MD_slice o α).coeff t.1).coeff_eq_zero_of_not_oddSquarefree hsq_t,
              (M_trunc_div_slice.coeff t.1).coeff_eq_zero_of_not_oddSquarefree hsq_t]
        · dsimp only [coefW]; rw [hMD_slice, ite_eq_right (fun h => hz' h.1)]; symm
          dsimp only [M_trunc_div_slice, coefW]
          rw [NovikovSeries.coeff_sum, superCoeff_sum, HahnSeries.coeff_sum,
            AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
          exact Finset.sum_eq_zero fun q _ =>
            htermRW_gen_z0 (div_RW τ_slice_RW) τ_slice_RW hdiv_slice_z0 hτ_slice_z0 o α q t.1 t.2 k₃ z' hz'
    -- Step C2: `∑ a, J_div a o o * σ (M_slice a o α)` matches `∑ a, J_div a o o * σ (M_trunc_bulk_slice a)`.
    have hslice_bulk_eq : coefW (∑ a : K, J_div a o o * σ (M_slice a o α)) d m k 0 =
        coefW (∑ a : K, J_div a o o * σ (M_trunc_bulk_slice a)) d m k 0 := by
      have hsum_c : ∀ f : K → RW, coefW (∑ a : K, f a) d m k 0 = ∑ a : K, coefW (f a) d m k 0 := by
        intro f; dsimp only [coefW]
        rw [NovikovSeries.coeff_sum, superCoeff_sum, HahnSeries.coeff_sum]
        simp only [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
      rw [hsum_c, hsum_c]
      refine Finset.sum_congr rfl fun a _ => ?_
      dsimp only [coefW]; refine congrArg (fun p : LaurentPolynomial ℂ => p.coeff 0) ?_
      rw [NovikovSeries.coeff_mul_eq_sum (s := sD)
        (fun q hq => (Set.Finite.mem_toFinset _).mp hq)
        (fun u' v' huv _ _ => (Set.Finite.mem_toFinset _).mpr huv),
        NovikovSeries.coeff_mul_eq_sum (s := sD)
        (fun q hq => (Set.Finite.mem_toFinset _).mp hq)
        (fun u' v' huv _ _ => (Set.Finite.mem_toFinset _).mpr huv),
        superCoeff_sum, superCoeff_sum, HahnSeries.coeff_sum, HahnSeries.coeff_sum]
      refine Finset.sum_congr rfl fun dd hdd => ?_
      rw [SuperMvPowerSeries.coeff_mul _ _ hsq, SuperMvPowerSeries.coeff_mul _ _ hsq,
        HahnSeries.coeff_sum, HahnSeries.coeff_sum]
      simp only [show ∀ n : ℕ, (AlgHom.id A∞ A∞) ^ n = AlgHom.id A∞ A∞ from fun n => one_pow n, AlgHom.id_apply]
      refine Finset.sum_congr rfl fun mm hmm => ?_
      have hmul_eq : ((((J_div a o o).coeff dd.1).coeff mm.1) * (((σ (M_slice a o α)).coeff dd.2).coeff mm.2)).coeff k =
          ((((J_div a o o).coeff dd.1).coeff mm.1) * (((σ (M_trunc_bulk_slice a)).coeff dd.2).coeff mm.2)).coeff k := by
        refine hHahn_mul_congr _ _ _ (loJ a dd.1 mm.1) k ?_ ?_
        · exact (hHahn_low (((J_div a o o).coeff dd.1).coeff mm.1)).choose_spec
        · intro k₂ hk₂
          have hrow1 := (loopBulkSubstitution_iff_rowSum p eW hpos hfin_eW u hu (M_slice a o α)
            (σ (M_slice a o α))).mp (hσ _) dd.2 mm.2
          have hrow2 := (loopBulkSubstitution_iff_rowSum p eW hpos hfin_eW u hu (M_trunc_bulk_slice a)
            (σ (M_trunc_bulk_slice a))).mp (hσ _) dd.2 mm.2
          rw [hrow1, hrow2, HahnSeries.coeff_sum, HahnSeries.coeff_sum]
          refine Finset.sum_congr rfl fun t ht => ?_
          refine hHahn_mul_congr (wA dd.2 mm.2 t) _ _ (loW dd.2 mm.2 t) k₂ ?_ ?_
          · exact (hHahn_low (wA dd.2 mm.2 t)).choose_spec
          · intro k₃ hk₃
            apply LaurentPolynomial.ext; intro z'
            change coefW (M_slice a o α) t.1 t.2 k₃ z' = coefW (M_trunc_bulk_slice a) t.1 t.2 k₃ z'
            by_cases hz' : z' = 0
            · subst hz'
              by_cases hsq_t : OddSquarefree p t.2
              · by_cases hlow_k3 : k₃ < loSB a t
                · have hno := (hlow_M_slice a o α t.1 t.2).choose_spec k₃ hlow_k3
                  have hL0 : coefW (M_slice a o α) t.1 t.2 k₃ 0 = 0 := by
                    dsimp only [coefW]; rw [hM_slice, ite_eq_left ⟨rfl, hsq_t⟩]
                    rw [finsum_eq_zero_of_forall_eq_zero fun s => ?_, mul_zero]
                    by_cases hc : (ex s.1, 0) + s.2.1 + s.2.2.1.sum = ((t.1.val, k₃), t.2) ∧
                        (s.2.2.2.1.toMultiset.sort (· ≤ ·)).length = s.2.2.1.length
                    · rw [ite_eq_left hc]
                      by_cases h1 : τ_slice s.2.1.1 (s.2.1.2 + Finsupp.single a 1) = 0
                      · rw [h1, map_zero, Finsupp.zero_apply, mul_zero, mul_zero, zero_mul]
                      · by_cases h2 : ∀ y ∈ s.2.2.1, τ_slice y.1 y.2 ≠ 0
                        · by_cases h3 : b.repr (bulkProdOrd Y b (fun r => decide (deg r % 2 = 1)) B cor
                              (b s.2.2.2.2) (decide (deg s.2.2.2.2 % 2 = 1)) (b α) s.1 s.2.2.2.1) o = 0
                          · rw [h3, mul_zero]
                          · exact absurd (hno s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2 hc.1 hc.2 h1 h2 h3) id
                        · push Not at h2; obtain ⟨y, hy, hy0⟩ := h2
                          obtain ⟨i, hi, rfl⟩ := List.get_of_mem hy
                          have hlen_lt : i.val < (s.2.2.1.zip (s.2.2.2.1.toMultiset.sort (· ≤ ·))).length := by
                            rw [List.length_zip, hc.2, min_self]; exact i.isLt
                          have hmem_z : (s.2.2.1.get i, (s.2.2.2.1.toMultiset.sort (· ≤ ·)).get ⟨i.val, by omega⟩) ∈
                              s.2.2.1.zip (s.2.2.2.1.toMultiset.sort (· ≤ ·)) := by
                            rw [List.mem_iff_get]; exact ⟨⟨i.val, hlen_lt⟩, by simp⟩
                          have hz0 : b.repr (τ_slice (s.2.2.1.get i).1 (s.2.2.1.get i).2)
                              ((s.2.2.2.1.toMultiset.sort (· ≤ ·)).get ⟨i.val, by omega⟩) = 0 := by
                            rw [hy0, map_zero, Finsupp.zero_apply]
                          rw [List.prod_eq_zero (List.mem_map.mpr ⟨_, hmem_z, hz0⟩), mul_zero, zero_mul, zero_mul]
                    · rw [ite_eq_right hc]
                  have hR0 : coefW (M_trunc_bulk_slice a) t.1 t.2 k₃ 0 = 0 := by
                    rw [htermRW_gen_sum_eq (fun l' m' t' =>
                        ((fourierLeftBulkCoefficient degK a m' : ℤ) : ℂ) * b.repr (τ_slice l' (m' + Finsupp.single a 1)) t')
                      (fun l' m' => τ_slice l' (m' + Finsupp.single a 1) ≠ 0)
                      τ_slice (fun t' => D_L a (τ_slice_RW t')) τ_slice_RW
                      (fun l' m' t' h => by push Not at h; rw [h, map_zero, Finsupp.zero_apply, mul_zero])
                      (fun l' m' hl t' => by rw [hτ_slice_supp l' _ hl, map_zero, Finsupp.zero_apply, mul_zero])
                      hτ_slice_supp (hDL_slice_z0 a) (hDL_slice_eq a) hτ_slice_RW
                      o α t.1 t.2 k₃ hsq_t (hfin_M_slice a (t.1.val, k₃) t.2) S_fin
                      (fun dd' φ Λ₁ P₁ i₀ hsum hlen h1ne h2ne hbne =>
                        absurd (hno dd' φ Λ₁ P₁ i₀ hsum hlen h1ne h2ne hbne) id)]
                    dsimp only [coefW] at hL0; rw [hM_slice, ite_eq_left ⟨rfl, hsq_t⟩] at hL0; exact hL0
                  rw [hL0, hR0]
                · dsimp only [coefW]; rw [hM_slice, ite_eq_left ⟨rfl, hsq_t⟩]; symm
                  refine htermRW_gen_sum_eq (fun l' m' t' =>
                      ((fourierLeftBulkCoefficient degK a m' : ℤ) : ℂ) * b.repr (τ_slice l' (m' + Finsupp.single a 1)) t')
                    (fun l' m' => τ_slice l' (m' + Finsupp.single a 1) ≠ 0)
                    τ_slice (fun t' => D_L a (τ_slice_RW t')) τ_slice_RW
                    (fun l' m' t' h => by push Not at h; rw [h, map_zero, Finsupp.zero_apply, mul_zero])
                    (fun l' m' hl t' => by rw [hτ_slice_supp l' _ hl, map_zero, Finsupp.zero_apply, mul_zero])
                    hτ_slice_supp (hDL_slice_z0 a) (hDL_slice_eq a) hτ_slice_RW
                    o α t.1 t.2 k₃ hsq_t (hfin_M_slice a (t.1.val, k₃) t.2) S_fin ?_
                  intro dd' φ Λ₁ P₁ i₀ hsum hlen h1ne h2ne _
                  refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _,
                    Finset.mem_biUnion.mpr ⟨dd, hdd, Finset.mem_biUnion.mpr ⟨mm, hmm,
                    Finset.mem_biUnion.mpr ⟨t, ht, Finset.mem_biUnion.mpr ⟨k₃,
                    Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
                    Finset.mem_biUnion.mpr ⟨(dd', φ, Λ₁), (Set.Finite.mem_toFinset _).mpr ⟨hsum, h1ne, h2ne⟩,
                    Finset.mem_biUnion.mpr ⟨P₁, ?_, Finset.mem_image.mpr ⟨i₀, Finset.mem_univ _, rfl⟩⟩⟩⟩⟩⟩⟩⟩)
                  rw [Finset.mem_finsupp_iff]
                  refine ⟨Finset.subset_univ _, fun i _ => Finset.mem_range.mpr ?_⟩
                  have hcnt : P₁ i ≤ (P₁.toMultiset.sort (· ≤ ·)).length := by
                    rw [Multiset.length_sort, ← Finsupp.count_toMultiset]; exact Multiset.count_le_card i P₁.toMultiset
                  dsimp only; omega
              · dsimp only [coefW]
                rw [((M_slice a o α).coeff t.1).coeff_eq_zero_of_not_oddSquarefree hsq_t,
                  ((M_trunc_bulk_slice a).coeff t.1).coeff_eq_zero_of_not_oddSquarefree hsq_t]
            · dsimp only [coefW]; rw [hM_slice, ite_eq_right (fun h => hz' h.1)]; symm
              dsimp only [M_trunc_bulk_slice, coefW]
              rw [NovikovSeries.coeff_sum, superCoeff_sum, HahnSeries.coeff_sum,
                AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
              exact Finset.sum_eq_zero fun q _ =>
                htermRW_gen_z0 (fun t' => D_L a (τ_slice_RW t')) τ_slice_RW (hDL_slice_z0 a) hτ_slice_z0 o α q t.1 t.2 k₃ z' hz'
      rcases Int.units_eq_one_or ((-1 : ℤˣ) ^ koszulExponent p mm.1 mm.2) with hu | hu
      · rw [hu, one_smul, one_smul]; exact hmul_eq
      · rw [hu, Units.neg_smul, one_smul, Units.neg_smul, one_smul,
          HahnSeries.coeff_neg, HahnSeries.coeff_neg, hmul_eq]
    have hadd_c : ∀ x y : RW, coefW (x + y) d m k 0 = coefW x d m k 0 + coefW y d m k 0 := fun x y => by
      dsimp only [coefW]
      rw [NovikovSeries.coeff_add, SuperMvPowerSeries.coeff_add, HahnSeries.coeff_add,
        AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    rw [hadd_c, hslice_div_eq, hslice_bulk_eq, ← hadd_c, halg, htarget_eq]
  · dsimp only [coefW]; rw [hMD_target, ite_eq_right hzm]
    by_cases hsq : OddSquarefree p m
    · have hz : z ≠ 0 := fun hz0 => hzm ⟨hz0, hsq⟩
      rw [NovikovSeries.coeff_add, SuperMvPowerSeries.coeff_add, HahnSeries.coeff_add,
        AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
      have h1 : coefW (σ (MD_slice o α)) d m k z = 0 :=
        hσ_z0 _ (fun d' m' k' z' hz' => by dsimp only [coefW]; rw [hMD_slice, ite_eq_right (fun h => hz' h.1)]) d m k z hz
      have h2 : coefW (∑ a : K, J_div a o o * σ (M_slice a o α)) d m k z = 0 := by
        dsimp only [coefW]
        rw [NovikovSeries.coeff_sum, superCoeff_sum, HahnSeries.coeff_sum,
          AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
        refine Finset.sum_eq_zero fun a _ => hmul_z0 _ _ (hJ_z0 a o)
          (hσ_z0 _ (fun d' m' k' z' hz' => by dsimp only [coefW]; rw [hM_slice, ite_eq_right (fun h => hz' h.1)])) d m k z hz
      dsimp only [coefW] at h1 h2; rw [h1, h2, add_zero]
    · rw [((σ (MD_slice o α) + ∑ a : K, J_div a o o * σ (M_slice a o α)).coeff d).coeff_eq_zero_of_not_oddSquarefree hsq,
        HahnSeries.coeff_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]

end HodgeAtoms
