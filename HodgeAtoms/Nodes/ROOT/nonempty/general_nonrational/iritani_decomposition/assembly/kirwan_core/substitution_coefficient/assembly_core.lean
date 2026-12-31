module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.substitution_coefficient.finite_approximation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.substitution_coefficient.koszul_word
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.substitution_coefficient.restriction_words
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.substitution_coefficient.slice_series
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.substitution_coefficient.substitution_values
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_series_value.monomial_sum
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.signed_entry
import HodgeAtoms.Nodes.«def».iritani.finite_slice_restriction_coefficient.weight
import HodgeAtoms.Nodes.«def».iritani.loop_bulk_substitution.unique_output
import HodgeAtoms.Nodes.«def».iritani.cone_bulk_truncation_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.koszul_word
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_similarity.translated_euler_matrices.level_lift_eq_zero_of_forall_limπ
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_coefficient.api
import HodgeAtoms.Nodes.«def».iritani.finite_slice_restriction_coefficient.api

/-!
The substitution map of the finite slice, read on coefficients, for general coefficient rings.
-/

public noncomputable section

open scoped BigOperators TensorProduct DirectSum
open TauCeti

set_option quotPrecheck false

namespace HodgeAtoms

open BlowupCoefficientRings

local notation "Idx[" d "]" =>
  (({a : {n : ℕ // 0 < n} // Even (d a)} →₀ ℕ) × Finset {a : {n : ℕ // 0 < n} // Odd (d a)})
local notation "𝒮(" p "," e "," A ")" =>
  NovikovSeries (SuperMvPowerSeries p (AlgHom.id A A)) _ e
local notation "Mon[" d "," τ "," n "]" =>
  ((Finsupp.subtypeDomain (fun j => Even (d j)) (Finsupp.mapDomain τ n),
    Finset.subtype (fun j => Odd (d j)) (Finsupp.mapDomain τ n).support) : Idx[d])
local notation "Scal[" data "," s "]" =>
  degreewiseCompletionCanonicalMap (data).quotData ((s ⊗ₜ[ℂ] 1) ⊗ₜ[ℂ] 1)
local notation "Curve[" data "," β "]" =>
  degreewiseCompletionCanonicalMap (data).quotData
    ((1 ⊗ₜ[ℂ] AddMonoidAlgebra.single β (1 : ℂ)) ⊗ₜ[ℂ] 1)
local notation "Bulk[" data "," d "," a "]" =>
  degreewiseCompletionCanonicalMap (data).quotData
    ((1 ⊗ₜ[ℂ] 1) ⊗ₜ[ℂ] natBulkGenerator ℂ d a)
local notation "Word[" b "," ν "]" =>
  (List.map (fun a => b (Subtype.val a) ^ (Prod.fst ν) a) (Finset.sort (Prod.fst ν).support)).prod *
    (List.map (fun a => b (Subtype.val a)) (Finset.sort (Prod.snd ν))).prod

/-- `expo` is the exponent in the master frame of a bulk monomial. -/
private def expo {J : Type} {d : {n : ℕ // 0 < n} → ℕ} (enum : {n : ℕ // 0 < n} ≃ J) (ν : Idx[d]) :
    J →₀ ℕ :=
  ν.1.sum (fun n k => Finsupp.single (enum n.val) k) + ∑ n ∈ ν.2, Finsupp.single (enum n.val) 1

private theorem odd_iff_cast (z : ℤ) : Odd z ↔ (z : ZMod 2) = 1 := by
  have h := ZMod.intCast_eq_intCast_iff z 1 2
  rw [Int.cast_one] at h
  rw [Int.odd_iff, h, Int.ModEq]
  norm_num

private theorem odd_iff_natCast (k : ℕ) : Odd k ↔ (k : ZMod 2) = 1 := by
  rw [← Int.odd_natCast, odd_iff_cast]
  norm_num

private theorem expo_even {J : Type} {d : {n : ℕ // 0 < n} → ℕ}
    (enum : {n : ℕ // 0 < n} ≃ J) (ν : Idx[d]) (n : {a : {n : ℕ // 0 < n} // Even (d a)}) :
    expo enum ν (enum n.val) = ν.1 n := by
  classical
  have h1 : (ν.1.sum fun a k => (Finsupp.single (enum a.val) k : J →₀ ℕ)) (enum n.val) = ν.1 n := by
    rw [Finsupp.sum_apply, Finsupp.sum_eq_single n]
    · exact Finsupp.single_eq_same
    · intro b _ hb
      exact Finsupp.single_eq_of_ne fun h => hb (Subtype.ext (enum.injective h)).symm
    · intro _
      simp
  have h2 : (∑ a ∈ ν.2, (Finsupp.single (enum a.val) 1 : J →₀ ℕ)) (enum n.val) = 0 := by
    rw [Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun a _ => Finsupp.single_eq_of_ne fun h => ?_
    have h' : n.val = a.val := enum.injective h
    exact (Nat.not_even_iff_odd.mpr a.2) (h' ▸ n.2)
  rw [expo, Finsupp.add_apply, h1, h2, add_zero]

private theorem expo_odd {J : Type} {d : {n : ℕ // 0 < n} → ℕ}
    (enum : {n : ℕ // 0 < n} ≃ J) (ν : Idx[d]) (n : {a : {n : ℕ // 0 < n} // Odd (d a)}) :
    expo enum ν (enum n.val) = if n ∈ ν.2 then 1 else 0 := by
  classical
  have h1 : (ν.1.sum fun a k => (Finsupp.single (enum a.val) k : J →₀ ℕ)) (enum n.val) = 0 := by
    rw [Finsupp.sum_apply, Finsupp.sum]
    refine Finset.sum_eq_zero fun a _ => Finsupp.single_eq_of_ne fun h => ?_
    have h' : n.val = a.val := enum.injective h
    exact (Nat.not_even_iff_odd.mpr n.2) (h' ▸ a.2)
  have h2 : (∑ a ∈ ν.2, (Finsupp.single (enum a.val) 1 : J →₀ ℕ)) (enum n.val) =
      if n ∈ ν.2 then 1 else 0 := by
    rw [Finsupp.finsetSum_apply, ← Finset.sum_ite_eq' ν.2 n fun _ => 1]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h : a = n
    · subst h
      simp
    · rw [ite_eq_right h]
      exact Finsupp.single_eq_of_ne fun h' => h (Subtype.ext (enum.injective h')).symm
  rw [expo, Finsupp.add_apply, h1, h2, zero_add]

private theorem expo_injective {J : Type} {d : {n : ℕ // 0 < n} → ℕ}
    (enum : {n : ℕ // 0 < n} ≃ J) : Function.Injective (expo (d := d) enum) := by
  intro ν ν' h
  refine Prod.ext (Finsupp.ext fun n => ?_) (Finset.ext fun n => ?_)
  · rw [← expo_even enum ν n, ← expo_even enum ν' n, h]
  · have h1 := expo_odd enum ν n
    rw [h, expo_odd enum ν' n] at h1
    by_cases hn : n ∈ ν.2 <;> by_cases hn' : n ∈ ν'.2 <;> simp_all

private theorem exists_expo {J : Type} {d : {n : ℕ // 0 < n} → ℕ}
    (enum : {n : ℕ // 0 < n} ≃ J) (q : J → ZMod 2) (hq : ∀ n, q (enum n) = (d n : ZMod 2))
    (m : J →₀ ℕ) (hm : OddSquarefree q m) : ∃ ν : Idx[d], expo enum ν = m := by
  classical
  refine ⟨(Finsupp.subtypeDomain (fun j => Even (d j)) (Finsupp.equivMapDomain enum.symm m),
    Finset.subtype (fun j => Odd (d j)) (Finsupp.equivMapDomain enum.symm m).support), ?_⟩
  ext a
  obtain ⟨n, rfl⟩ := enum.surjective a
  rcases Nat.even_or_odd (d n) with hn | hn
  · rw [expo_even enum _ ⟨n, hn⟩]
    simp [Finsupp.equivMapDomain_apply]
  · rw [expo_odd enum _ ⟨n, hn⟩]
    have h1 : m (enum n) ≤ 1 := oddSquarefree_iff.mp hm (enum n) (by rw [hq, ← odd_iff_natCast]; exact hn)
    by_cases h0 : m (enum n) = 0
    · simp [Finsupp.equivMapDomain_apply, h0]
    · have h2 : m (enum n) = 1 := by omega
      simp [Finsupp.equivMapDomain_apply, h2]

private theorem mon_eq_zero_iff {K : Type} {d : {a : ℕ // 0 < a} → ℕ}
    (τ : K ↪ {a : ℕ // 0 < a}) (n : K →₀ ℕ) :
    (Mon[d,τ,n] : Idx[d]) = (0, ∅) ↔ n = 0 := by
  classical
  constructor
  · intro h
    ext i
    have hi : Finsupp.mapDomain τ n (τ i) = n i := Finsupp.mapDomain_apply_of_injective τ.injective n i
    rw [Finsupp.zero_apply, ← hi]
    rcases Nat.even_or_odd (d (τ i)) with hd | hd
    · exact DFunLike.congr_fun (congrArg Prod.fst h) (⟨τ i, hd⟩ : {a // Even (d a)})
    · by_contra hne
      have h1 : (⟨τ i, hd⟩ : {a // Odd (d a)}) ∈
          Finset.subtype (fun j => Odd (d j)) (Finsupp.mapDomain τ n).support :=
        Finset.mem_subtype.mpr (Finsupp.mem_support_iff.mpr hne)
      rw [show Finset.subtype (fun j => Odd (d j)) (Finsupp.mapDomain τ n).support = ∅ from
        congrArg Prod.snd h] at h1
      exact Finset.notMem_empty _ h1
  · rintro rfl
    refine Prod.ext ?_ ?_
    · ext a
      simp
    · ext a
      simp

section Coefficients

variable {S M : Type} [CommRing S] [Algebra ℂ S] [AddCommMonoid M]
  {GS : ℤ → Submodule ℂ S} {degM : M →+ ℤ} {wt : M →+ ℝ} {d : {a : ℕ // 0 < a} → ℕ}
  (data : ConeBulkCompletionData ℂ S GS M degM wt d)

open scoped Classical in
private theorem coefficient_scalar (s : S) (β : M) (ν : Idx[d]) :
    coneBulkCoefficient data β ν Scal[data,s] = if β = 0 ∧ ν = (0, ∅) then s else 0 := by
  have h := coneBulkCoefficient_monomial data s 0 (0, ∅) β ν
  have h1 : Curve[data,(0 : M)] = 1 := by
    exact (degreewiseCompletionCanonicalMap data.quotData).toRingHom.map_one
  rw [h1] at h
  simp only [Finsupp.support_zero, Finset.sort_empty, List.map_nil, List.prod_nil, mul_one,
    Prod.mk.injEq] at h
  rw [h]

open scoped Classical in
private theorem coefficient_curve (β' β : M) (ν : Idx[d]) :
    coneBulkCoefficient data β ν Curve[data,β'] = if β = β' ∧ ν = (0, ∅) then 1 else 0 := by
  have h := coneBulkCoefficient_monomial data 1 β' (0, ∅) β ν
  have h1 : Scal[data,(1 : S)] = 1 := by
    exact (degreewiseCompletionCanonicalMap data.quotData).toRingHom.map_one
  rw [h1] at h
  simp only [Finsupp.support_zero, Finset.sort_empty, List.map_nil, List.prod_nil, mul_one,
    one_mul, Prod.mk.injEq] at h
  rw [h]

private theorem coefficient_eq_of_truncation (β : M) (ν : Idx[d])
    (x y : coneBulkCompletedAlgebra data)
    (h : ConeBulkTruncationZero data (coneBulkCoefficientLevel wt β ν) (x - y)) :
    coneBulkCoefficient data β ν x = coneBulkCoefficient data β ν y := by
  rw [← sub_eq_zero, ← map_sub, coneBulkCoefficient_eq_levelLift]
  exact degreewiseCompletionLevelLift_eq_zero_of_forall_limπ data.quotData _
    (coneTensorCoefficient_eq_zero_of_mem data β ν) (x - y)
    fun w => coneBulkTruncationZero_component data _ _ h w

end Coefficients

/-- The linear form `∑ coords i a • X i`. -/
private def linForm {K J A : Type} [Fintype K] [LinearOrder K] [CommRing A] [Algebra ℂ A]
    (p : K → ZMod 2) (coords : K → J →₀ ℂ) (a : J) : SuperMvPowerSeries p (AlgHom.id A A) :=
  ∑ i, algebraMap ℂ A (coords i a) • SuperMvPowerSeries.X p (AlgHom.id A A) i

private theorem restriction_words {K J A : Type} [Fintype K] [LinearOrder K] [LinearOrder J]
    [CommRing A] [Algebra ℂ A] (p : K → ZMod 2) (q : J → ZMod 2) (coords : K → J →₀ ℂ)
    (hq : ∀ i a, coords i a ≠ 0 → q a = p i) (n : K →₀ ℕ) :
    ∃ s : Finset (J →₀ ℕ),
      (∀ m, ((m.support.sort.map fun a => linForm (A := A) p coords a ^ m a).prod).coeff n ≠ 0 →
        m ∈ s) ∧
      (∀ m ∈ s, OddSquarefree q m) ∧
      ∀ g : (J →₀ ℕ) → A, finiteSliceRestrictionCoefficient p coords g n =
        ∑ m ∈ s, ((m.support.sort.map fun a => linForm (A := A) p coords a ^ m a).prod).coeff n *
          g m :=
  finiteSliceRestrictionCoefficient_eq_sum_words (A := A) p q coords hq n

private theorem X_mul_X_sign {K A : Type} [LinearOrder K] [CommRing A] (p : K → ZMod 2) (i k : K)
    (a b : ℤ) (ha : (a : ZMod 2) = p i) (hb : (b : ZMod 2) = p k) :
    SuperMvPowerSeries.X p (AlgHom.id A A) i * SuperMvPowerSeries.X p (AlgHom.id A A) k =
      (if Odd a ∧ Odd b then (-1 : ℤ) else 1) •
        (SuperMvPowerSeries.X p (AlgHom.id A A) k * SuperMvPowerSeries.X p (AlgHom.id A A) i) := by
  rw [SuperMvPowerSeries.X_mul_X]
  simp only [odd_iff_cast, ha, hb]
  have h2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases h2 (p i) with h1 | h1 <;> rcases h2 (p k) with h2 | h2 <;>
    simp [h1, h2]

/-- The linear forms commute up to the Koszul sign. -/
private theorem linForm_mul {K J A : Type} [Fintype K] [LinearOrder K] [CommRing A] [Algebra ℂ A]
    (p : K → ZMod 2) (w : J → ℤ) (coords : K → J →₀ ℂ)
    (hq : ∀ i a, coords i a ≠ 0 → (w a : ZMod 2) = p i) (a b : J) :
    linForm (A := A) p coords a * linForm p coords b =
      (if Odd (w a) ∧ Odd (w b) then (-1 : ℤ) else 1) •
        (linForm (A := A) p coords b * linForm p coords a) := by
  rw [linForm, linForm, Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h1 : coords i a = 0
  · simp [h1]
  by_cases h2 : coords k b = 0
  · simp [h2]
  rw [smul_mul_smul_comm, smul_mul_smul_comm, X_mul_X_sign p i k _ _ (hq i a h1) (hq k b h2),
    smul_comm, mul_comm (algebraMap ℂ A (coords i a))]

/-- Constant Novikov series. -/
private def constHom {M Q : Type} [AddCommMonoid M] [Ring Q] (e : M →+ ℝ) :
    Q →+* NovikovSeries Q M e where
  toFun q := NovikovSeries.single 0 q
  map_one' := by rw [NovikovSeries.one_def]
  map_mul' a b := by rw [NovikovSeries.single_mul_single, add_zero]
  map_zero' := NovikovSeries.single_zero 0
  map_add' a b := NovikovSeries.single_add 0 a b

private theorem constHom_apply {M Q : Type} [AddCommMonoid M] [Ring Q] (e : M →+ ℝ) (q : Q) :
    constHom e q = NovikovSeries.single 0 q := (rfl)

private theorem map_word {B B' : Type} [Ring B] [Ring B'] {d : {a : ℕ // 0 < a} → ℕ} (f : B →+* B')
    (b : {a : ℕ // 0 < a} → B) (ν : Idx[d]) :
    f Word[b,ν] = Word[(fun a => f (b a)),ν] := by
  rw [map_mul, map_list_prod, map_list_prod, List.map_map, List.map_map]
  congr 2
  refine List.map_congr_left fun a _ => ?_
  exact map_pow f _ _

section Series

variable {S M K J A : Type} [CommRing S] [Algebra ℂ S] [AddCommMonoid M]
  [Fintype K] [LinearOrder K] [LinearOrder J] [CommRing A] [Algebra ℂ A]
  {d : {a : ℕ // 0 < a} → ℕ}

/-- The coefficients of a finite sum of monomials. -/
private theorem finiteSum_coeff (p : K → ZMod 2) (e : M →+ ℝ) (s : (M × Idx[d]) →₀ S) (j : S →+* A)
    (V : {a : ℕ // 0 < a} → SuperMvPowerSeries p (AlgHom.id A A)) (β : M) (n : K →₀ ℕ)
    (T : Finset Idx[d]) (hT : ∀ ν, ν ∉ T → (Word[V,ν]).coeff n = 0) :
    (((s.sum fun t c => constHom e (SuperMvPowerSeries.C p (AlgHom.id A A) (j c)) *
        NovikovSeries.single t.1 1 * Word[(fun a => constHom e (V a)),t.2] :
          𝒮(p,e,A))).coeff β).coeff n =
      ∑ ν ∈ T, j (s (β, ν)) * (Word[V,ν]).coeff n := by
  classical
  let g : M × Idx[d] → A := fun t => if t.1 = β then j (s t) * (Word[V,t.2]).coeff n else 0
  let emb : Idx[d] ↪ M × Idx[d] := ⟨fun ν => (β, ν), fun _ _ h => (Prod.ext_iff.mp h).2⟩
  have hterm : ∀ t : M × Idx[d], ((constHom e (SuperMvPowerSeries.C p (AlgHom.id A A) (j (s t))) *
      NovikovSeries.single t.1 1 * Word[(fun a => constHom e (V a)),t.2] :
        𝒮(p,e,A)).coeff β).coeff n = g t := by
    intro t
    rw [← map_word (constHom e) V t.2, constHom_apply, constHom_apply,
      NovikovSeries.single_mul_single, NovikovSeries.single_mul_single, zero_add, add_zero, mul_one,
      NovikovSeries.coeff_single, Pi.single_apply]
    by_cases h : t.1 = β
    · rw [ite_eq_left h.symm, SuperMvPowerSeries.coeff_C_mul]
      exact (ite_eq_left h).symm
    · rw [ite_eq_right (Ne.symm h), SuperMvPowerSeries.coeff_zero]
      exact (ite_eq_right h).symm
  have hsum : ∀ (I : Finset (M × Idx[d])) (f : M × Idx[d] → SuperMvPowerSeries p (AlgHom.id A A)),
      (∑ t ∈ I, f t).coeff n = ∑ t ∈ I, (f t).coeff n := by
    intro I f
    induction I using Finset.induction_on with
    | empty => simp
    | insert a I ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha,
        SuperMvPowerSeries.coeff_add, ih]
  rw [Finsupp.sum, NovikovSeries.coeff_sum, hsum]
  calc _ = ∑ t ∈ s.support, g t := Finset.sum_congr rfl fun t _ => hterm t
    _ = ∑ t ∈ s.support ∪ T.map emb, g t := by
      refine Finset.sum_subset Finset.subset_union_left fun t _ ht => ?_
      simp only [g, Finsupp.notMem_support_iff.mp ht, map_zero, zero_mul, ite_self]
    _ = ∑ t ∈ T.map emb, g t := by
      refine (Finset.sum_subset Finset.subset_union_right fun t _ ht => ?_).symm
      by_cases h : t.1 = β
      · have : t.2 ∉ T := fun h' => ht (Finset.mem_map.mpr ⟨t.2, h', Prod.ext h.symm rfl⟩)
        simp only [g, hT _ this, mul_zero, ite_self]
      · exact ite_eq_right h
    _ = _ := by
      rw [Finset.sum_map]
      exact Finset.sum_congr rfl fun ν _ => ite_eq_left rfl

/-- A finite sum of monomials with the right coefficients has the coefficients of the restricted
series. -/
private theorem finiteSum_coeff_eq_restriction (p : K → ZMod 2) (e : M →+ ℝ)
    (s : (M × Idx[d]) →₀ S) (j : S →+* A) (enum : {a : ℕ // 0 < a} ≃ J) (w : J → ℤ)
    (hw : ∀ n, (w (enum n) : ZMod 2) = (d n : ZMod 2)) (coords : K → J →₀ ℂ)
    (hcoords : ∀ i a, coords i a ≠ 0 → (w a : ZMod 2) = p i) (c : (J →₀ ℕ) → A) (β : M) (n : K →₀ ℕ)
    (s' : Finset (J →₀ ℕ))
    (h1 : ∀ m, ((m.support.sort.map fun a => linForm (A := A) p coords a ^ m a).prod).coeff n ≠ 0 →
      m ∈ s')
    (h2 : ∀ m ∈ s', OddSquarefree (fun a => (w a : ZMod 2)) m)
    (h3 : finiteSliceRestrictionCoefficient p coords c n =
      ∑ m ∈ s', ((m.support.sort.map fun a => linForm (A := A) p coords a ^ m a).prod).coeff n * c m)
    (hs : ∀ ν : Idx[d], expo enum ν ∈ s' → j (s (β, ν)) =
      bulkKoszulSign w (ν.2.sort.map fun n => enum n.val).get • c (expo enum ν)) :
    (((s.sum fun t c => constHom e (SuperMvPowerSeries.C p (AlgHom.id A A) (j c)) *
        NovikovSeries.single t.1 1 * Word[(fun a => constHom e (linForm p coords (enum a))),t.2] :
          𝒮(p,e,A))).coeff β).coeff n = finiteSliceRestrictionCoefficient p coords c n := by
  classical
  have hodd : ∀ n, Odd (w (enum n)) ↔ Odd (d n) := fun n => by
    rw [odd_iff_cast, odd_iff_natCast, hw]
  have hword : ∀ ν : Idx[d], Word[(fun a => linForm (A := A) p coords (enum a)),ν] =
      bulkKoszulSign w (ν.2.sort.map fun n => enum n.val).get •
        ((expo enum ν).support.sort.map fun a => linForm (A := A) p coords a ^ expo enum ν a).prod :=
    fun ν => bulkWord_eq_koszulSign_smul_sorted enum w hodd (linForm (A := A) p coords)
      (linForm_mul p w coords hcoords) ν (expo enum ν) rfl
  have hinj : Set.InjOn (expo (d := d) enum) (expo enum ⁻¹' s') := (expo_injective enum).injOn
  rw [finiteSum_coeff p e s j (fun a => linForm p coords (enum a)) β n (s'.preimage (expo enum) hinj)
    fun ν hν => ?_, h3, ← Finset.sum_preimage (expo (d := d) enum) s' hinj _ fun m hm hr => ?_]
  · refine Finset.sum_congr rfl fun ν hν => ?_
    rw [hs ν (Finset.mem_preimage.mp hν), hword ν, SuperMvPowerSeries.coeff_smul, smul_mul_smul_comm,
      QRR.bulkKoszulSign_mul_self, one_smul, mul_comm]
  · exact absurd (exists_expo enum _ hw m (h2 m hm)) hr
  · rw [hword ν, SuperMvPowerSeries.coeff_smul]
    by_contra h
    exact hν (Finset.mem_preimage.mpr (h1 _ fun h0 => h (by rw [h0, smul_zero])))

variable {GS : ℤ → Submodule ℂ S} {degM : M →+ ℤ} {wt : M →+ ℝ}
  (data : ConeBulkCompletionData ℂ S GS M degM wt d) (p : K → ZMod 2) (e : M →+ ℝ)
  (τ : K ↪ {a : ℕ // 0 < a}) (j : S →ₐ[ℂ] A) (ρ : coneBulkCompletedAlgebra data →+* 𝒮(p,e,A))
  (hρ : ∀ y β n, OddSquarefree p n →
    ((ρ y).coeff β).coeff n = j (coneBulkCoefficient data β Mon[d,τ,n] y))

include hρ

private theorem slice_scalar (s : S) :
    ρ Scal[data,s] = constHom e (SuperMvPowerSeries.C p (AlgHom.id A A) (j s)) := by
  classical
  refine NovikovSeries.ext fun β => SuperMvPowerSeries.ext_of_oddSquarefree fun n hn => ?_
  rw [hρ _ _ _ hn, coefficient_scalar, constHom_apply, NovikovSeries.coeff_single, Pi.single_apply]
  simp only [mon_eq_zero_iff]
  by_cases h1 : β = 0 <;> by_cases h2 : n = 0 <;> simp [h1, h2, SuperMvPowerSeries.coeff_C]

private theorem slice_curve (β' : M) :
    ρ Curve[data,β'] = NovikovSeries.single β' 1 := by
  classical
  refine NovikovSeries.ext fun β => SuperMvPowerSeries.ext_of_oddSquarefree fun n hn => ?_
  rw [hρ _ _ _ hn, coefficient_curve, NovikovSeries.coeff_single, Pi.single_apply]
  simp only [mon_eq_zero_iff]
  by_cases h1 : β = β' <;> by_cases h2 : n = 0 <;> simp [h1, h2, SuperMvPowerSeries.coeff_one]

private theorem slice_smul (c : ℂ) (y : coneBulkCompletedAlgebra data) :
    ρ (c • y) = constHom e (SuperMvPowerSeries.C p (AlgHom.id A A) (algebraMap ℂ A c)) * ρ y := by
  refine NovikovSeries.ext fun β => SuperMvPowerSeries.ext_of_oddSquarefree fun n hn => ?_
  rw [hρ _ _ _ hn, constHom_apply, NovikovSeries.coeff_single_zero_mul,
    SuperMvPowerSeries.coeff_C_mul, hρ _ _ _ hn, map_smul, map_smul, Algebra.smul_def]

end Series

/-- The substitution map `σ` read on coefficients, for a general scalar ring `S`. -/
theorem coneBulkSubstitution_restriction_coefficient_core
    {S M : Type} [CommRing S] [Algebra ℂ S] [AddCommMonoid M]
    {GS : ℤ → Submodule ℂ S} {degM degMτ : M →+ ℤ} {wt wtτ : M →+ ℝ} {d dτ : {a : ℕ // 0 < a} → ℕ}
    (data : ConeBulkCompletionData ℂ S GS M degM wt d)
    (dataτ : ConeBulkCompletionData ℂ S GS M degMτ wtτ dτ)
    (e : M →+ ℝ) (hpos : ∀ β, β ≠ 0 → 0 < e β) (hfin : ∀ c : ℝ, {β | e β < c}.Finite)
    {K J : Type} [Fintype K] [LinearOrder K] [LinearOrder J] (p : K → ZMod 2)
    (τ : K ↪ {a : ℕ // 0 < a}) (hτ : StrictMono τ) (hp : ∀ i, p i = (dτ (τ i) : ZMod 2))
    (enum : {a : ℕ // 0 < a} ≃ J) (w : J → ℤ) (hw : ∀ n, (w (enum n) : ZMod 2) = (d n : ZMod 2))
    (coords : K → J →₀ ℂ) (hcoords : ∀ i a, coords i a ≠ 0 → (w a : ZMod 2) = p i)
    (j : S →ₐ[ℂ] LaurentSeries (LaurentPolynomial ℂ))
    (u : K → 𝒮(p,e,LaurentSeries ℂ)) (hu : ∀ i, ((u i).coeff 0).coeff 0 = 0)
    (hpar : ∀ i d m, ((u i).coeff d).coeff m ≠ 0 → (oddDegree p m : ZMod 2) = p i)
    (v : K → coneBulkCompletedAlgebra dataτ)
    (σ : coneBulkCompletedAlgebra data →ₐ[ℂ] coneBulkCompletedAlgebra dataτ)
    (hv : ∀ i β n, OddSquarefree p n → j (coneBulkCoefficient dataτ β Mon[dτ,τ,n] (v i)) =
      HahnSeries.mapRingHom LaurentPolynomial.C (((u i).coeff β).coeff n))
    (hσs : ∀ s, σ Scal[data,s] = Scal[dataτ,s])
    (hσQ : ∀ β, σ Curve[data,β] = Curve[dataτ,β])
    (hσb : ∀ a, σ Bulk[data,d,a] = ∑ i, coords i (enum a) • v i)
    (htr : ∀ n, ∃ m, ∀ x, ConeBulkTruncationZero data m x → ConeBulkTruncationZero dataτ n (σ x))
    (x : coneBulkCompletedAlgebra data) (F G : 𝒮(p,e,LaurentSeries (LaurentPolynomial ℂ)))
    (c : M → (J →₀ ℕ) → LaurentSeries (LaurentPolynomial ℂ))
    (hc : ∀ β ν, j (coneBulkCoefficient data β ν x) =
      bulkKoszulSign w (ν.2.sort.map fun n => enum n.val).get •
        c β (ν.1.sum (fun n k => Finsupp.single (enum n.val) k) +
          ∑ n ∈ ν.2, Finsupp.single (enum n.val) 1))
    (hF : ∀ β n, (F.coeff β).coeff n = finiteSliceRestrictionCoefficient p coords (c β) n)
    (hG : IsLoopBulkSubstitution p e u F G) (β : M) (n : K →₀ ℕ) (hn : OddSquarefree p n) :
    j (coneBulkCoefficient dataτ β Mon[dτ,τ,n] (σ x)) = (G.coeff β).coeff n := by
  classical
  have hmod : ∀ (g : (J →₀ ℕ) → LaurentSeries (LaurentPolynomial ℂ)) (n' : K →₀ ℕ),
      finiteSliceRestrictionCoefficient p coords g n' =
        @finiteSliceRestrictionCoefficient K J (LaurentSeries (LaurentPolynomial ℂ)) _ _ _ _
          Algebra.toModule p coords g n' := by
    intro g n'
    congr 1
    refine Module.ext' _ _ fun r x => ?_
    refine HahnSeries.ext (funext fun k => ?_)
    change r • x.coeff k = (algebraMap ℂ (LaurentSeries (LaurentPolynomial ℂ)) r * x).coeff k
    rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C,
      HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul, Algebra.smul_def]
  obtain ⟨ρ, hρ⟩ := coneBulkSliceSeries_exists dataτ e hpos hfin p τ hτ hp
    (j : S →+* LaurentSeries (LaurentPolynomial ℂ))
  obtain ⟨θ, hθ, hθc, hθd, hθX, hθfin⟩ := loopBulkSubstitution_ringHom_values p e hpos hfin u hu hpar
  have hGθ : G = θ F := IsLoopBulkSubstitution_unique_output p e u F G (θ F) hG (hθ F)
  obtain ⟨T, hT⟩ := hθfin β n
  have hwords : ∀ n' : K →₀ ℕ, ∃ s' : Finset (J →₀ ℕ),
      (∀ m, ((m.support.sort.map fun a => linForm (A := LaurentSeries (LaurentPolynomial ℂ))
        p coords a ^ m a).prod).coeff n' ≠ 0 → m ∈ s') ∧
      (∀ m ∈ s', OddSquarefree (fun a => (w a : ZMod 2)) m) ∧
      ∀ g : (J →₀ ℕ) → LaurentSeries (LaurentPolynomial ℂ),
        @finiteSliceRestrictionCoefficient K J (LaurentSeries (LaurentPolynomial ℂ)) _ _ _ _
          Algebra.toModule p coords g n' =
          ∑ m ∈ s', ((m.support.sort.map fun a => linForm (A := LaurentSeries (LaurentPolynomial ℂ))
            p coords a ^ m a).prod).coeff n' * g m :=
    fun n' => restriction_words p (fun a => (w a : ZMod 2)) coords hcoords n'
  choose s' hs1 hs2 hs3 using hwords
  let T0 : (K →₀ ℕ) → Finset Idx[d] := fun n' =>
    (s' n').preimage (expo enum) (expo_injective enum).injOn
  let N' : ℕ := T.sup fun t => (T0 t.2).sup fun ν => coneBulkCoefficientLevel wt t.1 ν
  obtain ⟨m, hm⟩ := htr (coneBulkCoefficientLevel wtτ β Mon[dτ,τ,n])
  obtain ⟨s, hsx, hsc⟩ := coneBulk_exists_finite_approximation data x m N'
  have h1 := coefficient_eq_of_truncation dataτ β Mon[dτ,τ,n] (σ x) _
    (by rw [← map_sub]; exact hm _ hsx)
  have hbulk : ∀ a, ρ (σ Bulk[data,d,a]) = θ (constHom e (linForm p coords (enum a))) := by
    intro a
    rw [hσb, map_sum, linForm, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [slice_smul dataτ p e τ j ρ hρ, SuperMvPowerSeries.smul_eq_C_mul, map_mul, map_mul,
      constHom_apply, hθc]
    congr 1
    refine NovikovSeries.ext fun β => SuperMvPowerSeries.ext_of_oddSquarefree fun n hn => ?_
    rw [constHom_apply, hθX, ← hv i β n hn]
    exact hρ _ _ _ hn
  have h2 : ρ (σ (s.sum fun t c =>
      Scal[data,c] * Curve[data,t.1] * Word[(fun a => Bulk[data,d,a]),t.2])) =
      θ (s.sum fun t c => constHom e (SuperMvPowerSeries.C p _ (j c)) *
        NovikovSeries.single t.1 1 *
          Word[(fun a => constHom e (linForm p coords (enum a))),t.2]) := by
    rw [Finsupp.sum, Finsupp.sum, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [map_mul σ, map_mul σ, map_mul ρ, map_mul ρ, map_mul θ, map_mul θ, hσs, hσQ,
      slice_scalar dataτ p e τ j ρ hρ, slice_curve dataτ p e τ j ρ hρ, hθd, constHom_apply, hθc]
    congr 1
    refine Eq.trans ?_ (map_word θ (fun a => constHom e (linForm p coords (enum a))) t.2).symm
    refine ((map_word (ρ.comp (σ : coneBulkCompletedAlgebra data →+* coneBulkCompletedAlgebra dataτ))
      (fun a => Bulk[data,d,a]) t.2)).trans ?_
    simp only [RingHom.comp_apply, RingHom.coe_coe, hbulk]
  rw [h1]
  refine (hρ _ _ _ hn).symm.trans ?_
  rw [h2, hGθ]
  refine hT _ _ fun t ht => ?_
  rw [hF, hmod]
  refine finiteSum_coeff_eq_restriction p e s (j : S →+* LaurentSeries (LaurentPolynomial ℂ)) enum w
    hw coords hcoords (c t.1) t.1 t.2 (s' t.2) (hs1 t.2) (hs2 t.2) (hs3 t.2 (c t.1)) fun ν hν => ?_
  rw [hsc t.1 ν ?_]
  · exact hc t.1 ν
  · have hν' : ν ∈ T0 t.2 := Finset.mem_preimage.mpr hν
    exact (Finset.le_sup (f := fun ν => coneBulkCoefficientLevel wt t.1 ν) hν').trans
      (Finset.le_sup (f := fun t : M × (K →₀ ℕ) => (T0 t.2).sup fun ν =>
        coneBulkCoefficientLevel wt t.1 ν) ht)

/-- Restriction to the slice commutes with linear maps and sees only the exponents without repeated
odd variables. -/
private theorem restriction_map {K J A A' : Type} [Fintype K] [LinearOrder K] [LinearOrder J]
    [AddCommGroup A] [Module ℂ A] [AddCommGroup A'] [Module ℂ A'] (p : K → ZMod 2) (q : J → ZMod 2)
    (coords : K → J →₀ ℂ) (hq : ∀ i a, coords i a ≠ 0 → q a = p i) (φ : A →ₗ[ℂ] A')
    (f : (J →₀ ℕ) → A) (f' : (J →₀ ℕ) → A') (h : ∀ m, OddSquarefree q m → φ (f m) = f' m)
    (n : K →₀ ℕ) :
    φ (finiteSliceRestrictionCoefficient p coords f n) =
      finiteSliceRestrictionCoefficient p coords f' n := by
  classical
  obtain ⟨s, h1, h2, -⟩ := finiteSliceRestrictionCoefficient_eq_sum_words (A := ℂ) p q coords hq n
  rw [finiteSliceRestrictionCoefficient_def, finiteSliceRestrictionCoefficient_def, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_smul]
  by_cases hm : OddSquarefree q m
  · rw [h m hm]
  · have h0 : ((m.support.sort.map fun j => (∑ α, (coords α j) •
        SuperMvPowerSeries.X p (AlgHom.id ℂ ℂ) α) ^ m j).prod).coeff n = 0 := by
      by_contra hne
      exact hm (h2 m (h1 m hne))
    rw [h0, zero_smul, zero_smul]

/-- The coefficient of `X ^ k` and `T ^ z`. -/
private def loopCoeff (k z : ℤ) : LaurentSeries (LaurentPolynomial ℂ) →ₗ[ℂ] ℂ where
  toFun a := (a.coeff k).coeff z
  map_add' a b := by rw [HahnSeries.coeff_add]; rfl
  map_smul' r a := by rw [HahnSeries.coeff_smul]; rfl

private theorem loopCoeff_apply (k z : ℤ) (a : LaurentSeries (LaurentPolynomial ℂ)) :
    loopCoeff k z a = (a.coeff k).coeff z := (rfl)

/-- The substitution map `σ` as a series identity from numerical coefficient data. -/
theorem coneBulkSubstitution_restriction_series
    {S M : Type} [CommRing S] [Algebra ℂ S] [AddCommMonoid M]
    {GS : ℤ → Submodule ℂ S} {degM degMτ : M →+ ℤ} {wt wtτ : M →+ ℝ} {d dτ : {a : ℕ // 0 < a} → ℕ}
    (data : ConeBulkCompletionData ℂ S GS M degM wt d)
    (dataτ : ConeBulkCompletionData ℂ S GS M degMτ wtτ dτ)
    (e : M →+ ℝ) (hpos : ∀ β, β ≠ 0 → 0 < e β) (hfin : ∀ c : ℝ, {β | e β < c}.Finite)
    {K J : Type} [Fintype K] [LinearOrder K] [LinearOrder J] (p : K → ZMod 2)
    (τ : K ↪ {a : ℕ // 0 < a}) (hτ : StrictMono τ) (hp : ∀ i, p i = (dτ (τ i) : ZMod 2))
    (enum : {a : ℕ // 0 < a} ≃ J) (w : J → ℤ) (hw : ∀ n, (w (enum n) : ZMod 2) = (d n : ZMod 2))
    (coords : K → J →₀ ℂ) (hcoords : ∀ i a, coords i a ≠ 0 → (w a : ZMod 2) = p i)
    (cf : ℕ → ℤ → S → ℂ) (j : S →ₐ[ℂ] LaurentSeries (LaurentPolynomial ℂ))
    (hj : ∀ s k (z : ℤ), ((j s).coeff k).coeff z = if 0 ≤ z then cf z.toNat k s else 0)
    (u : K → 𝒮(p,e,LaurentSeries ℂ)) (hu : ∀ i, ((u i).coeff 0).coeff 0 = 0)
    (hpar : ∀ i d m, ((u i).coeff d).coeff m ≠ 0 → (oddDegree p m : ZMod 2) = p i)
    (v : K → coneBulkCompletedAlgebra dataτ)
    (σ : coneBulkCompletedAlgebra data →ₐ[ℂ] coneBulkCompletedAlgebra dataτ)
    (hv : ∀ i β n z k, OddSquarefree p n → cf z k (coneBulkCoefficient dataτ β Mon[dτ,τ,n] (v i)) =
      if z = 0 then (((u i).coeff β).coeff n).coeff k else 0)
    (hσs : ∀ s, σ Scal[data,s] = Scal[dataτ,s])
    (hσQ : ∀ β, σ Curve[data,β] = Curve[dataτ,β])
    (hσb : ∀ a, σ Bulk[data,d,a] = ∑ i, coords i (enum a) • v i)
    (htr : ∀ n, ∃ m, ∀ x, ConeBulkTruncationZero data m x → ConeBulkTruncationZero dataτ n (σ x))
    (x : coneBulkCompletedAlgebra data) (F G : 𝒮(p,e,LaurentSeries (LaurentPolynomial ℂ)))
    (c : M → (J →₀ ℕ) → ℤ → ℕ → ℂ)
    (hc : ∀ β (ν : Idx[d]) z k, cf z k (coneBulkCoefficient data β ν x) =
      bulkKoszulSign w (ν.2.sort.map fun n => enum n.val).get •
        c β (ν.1.sum (fun n k => Finsupp.single (enum n.val) k) +
          ∑ n ∈ ν.2, Finsupp.single (enum n.val) 1) k z)
    (hF : ∀ β n k z, (((F.coeff β).coeff n).coeff k).coeff z =
      if 0 ≤ z then finiteSliceRestrictionCoefficient p coords (fun m => c β m k z.toNat) n else 0)
    (hG : IsLoopBulkSubstitution p e u F G)
    (ρ : coneBulkCompletedAlgebra dataτ →+* 𝒮(p,e,LaurentSeries (LaurentPolynomial ℂ)))
    (hρ : ∀ y β n, OddSquarefree p n →
      ((ρ y).coeff β).coeff n = j (coneBulkCoefficient dataτ β Mon[dτ,τ,n] y)) :
    ρ (σ x) = G := by
  refine NovikovSeries.ext fun β => SuperMvPowerSeries.ext_of_oddSquarefree fun n hn => ?_
  rw [hρ _ _ _ hn]
  classical
  let sgn : Idx[d] → ℤ := fun ν => bulkKoszulSign w (ν.2.sort.map fun n => enum n.val).get
  have hsgn : ∀ ν, sgn ν * sgn ν = 1 := fun ν => QRR.bulkKoszulSign_mul_self w _
  let c' : M → (J →₀ ℕ) → LaurentSeries (LaurentPolynomial ℂ) := fun β m =>
    if h : ∃ ν : Idx[d], expo enum ν = m then
      sgn h.choose • j (coneBulkCoefficient data β h.choose x) else 0
  have hc' : ∀ β (ν : Idx[d]), c' β (expo enum ν) = sgn ν • j (coneBulkCoefficient data β ν x) := by
    intro β ν
    have h : ∃ ν' : Idx[d], expo enum ν' = expo enum ν := ⟨ν, rfl⟩
    have h' : h.choose = ν := expo_injective enum h.choose_spec
    exact (dif_pos h).trans (by rw [h'])
  have hφ : ∀ β m k (z : ℤ), OddSquarefree (fun a => (w a : ZMod 2)) m →
      loopCoeff k z (c' β m) = if 0 ≤ z then c β m k z.toNat else 0 := by
    intro β m k z hm
    obtain ⟨ν, rfl⟩ := exists_expo enum _ hw m hm
    rw [hc', map_zsmul, loopCoeff_apply, hj]
    by_cases hz : 0 ≤ z
    · rw [ite_eq_left hz, ite_eq_left hz, hc β ν z.toNat k]
      exact (smul_smul (sgn ν) (sgn ν) _).trans (by rw [hsgn, one_smul]; rfl)
    · rw [ite_eq_right hz, ite_eq_right hz, smul_zero]
  have hF' : ∀ β n, (F.coeff β).coeff n = finiteSliceRestrictionCoefficient p coords (c' β) n := by
    intro β n
    refine HahnSeries.ext (funext fun k => LaurentPolynomial.ext fun z => ?_)
    rw [hF β n k z, ← loopCoeff_apply]
    refine Eq.trans ?_ (restriction_map p (fun a => (w a : ZMod 2)) coords hcoords (loopCoeff k z)
      (c' β) (fun m => if 0 ≤ z then c β m k z.toNat else 0) (fun m hm => hφ β m k z hm) n).symm
    by_cases hz : 0 ≤ z
    · simp only [ite_eq_left hz]
    · simp only [ite_eq_right hz]
      exact ((restriction_map p (fun a => (w a : ZMod 2)) coords hcoords (0 : ℂ →ₗ[ℂ] ℂ)
        (fun _ => 0) (fun _ => 0) (fun _ _ => rfl) n).symm.trans rfl).symm
  exact coneBulkSubstitution_restriction_coefficient_core data dataτ e hpos hfin p τ hτ hp
    enum w hw coords hcoords j u hu hpar v σ (fun i β n hn => by
      refine HahnSeries.ext (funext fun k => LaurentPolynomial.ext fun z => ?_)
      rw [hj, HahnSeries.coeff_mapRingHom, LaurentPolynomial.C_apply]
      by_cases hz : 0 ≤ z
      · rw [ite_eq_left hz, hv i β n _ k hn]
        have : z.toNat = 0 ↔ z = 0 := by omega
        simp only [this]
      · have hz' : z ≠ 0 := by omega
        rw [ite_eq_right hz, ite_eq_right hz']) hσs hσQ hσb htr x F G c' (fun β ν => by
      refine Eq.trans ?_ (congrArg (fun y => sgn ν • y) (hc' β ν)).symm
      exact ((smul_smul (sgn ν) (sgn ν) _).trans (by rw [hsgn, one_smul])).symm) hF' hG β n hn

/-- The substitution map `σ` read on numerical coefficients. -/
theorem coneBulkSubstitution_restriction_coefficient_values
    {S M : Type} [CommRing S] [Algebra ℂ S] [AddCommMonoid M]
    {GS : ℤ → Submodule ℂ S} {degM degMτ : M →+ ℤ} {wt wtτ : M →+ ℝ} {d dτ : {a : ℕ // 0 < a} → ℕ}
    (data : ConeBulkCompletionData ℂ S GS M degM wt d)
    (dataτ : ConeBulkCompletionData ℂ S GS M degMτ wtτ dτ)
    (e : M →+ ℝ) (hpos : ∀ β, β ≠ 0 → 0 < e β) (hfin : ∀ c : ℝ, {β | e β < c}.Finite)
    {K J : Type} [Fintype K] [LinearOrder K] [LinearOrder J] (p : K → ZMod 2)
    (τ : K ↪ {a : ℕ // 0 < a}) (hτ : StrictMono τ) (hp : ∀ i, p i = (dτ (τ i) : ZMod 2))
    (enum : {a : ℕ // 0 < a} ≃ J) (w : J → ℤ) (hw : ∀ n, (w (enum n) : ZMod 2) = (d n : ZMod 2))
    (coords : K → J →₀ ℂ) (hcoords : ∀ i a, coords i a ≠ 0 → (w a : ZMod 2) = p i)
    (cf : ℕ → ℤ → S → ℂ) (j : S →ₐ[ℂ] LaurentSeries (LaurentPolynomial ℂ))
    (hj : ∀ s k (z : ℤ), ((j s).coeff k).coeff z = if 0 ≤ z then cf z.toNat k s else 0)
    (u : K → 𝒮(p,e,LaurentSeries ℂ)) (hu : ∀ i, ((u i).coeff 0).coeff 0 = 0)
    (hpar : ∀ i d m, ((u i).coeff d).coeff m ≠ 0 → (oddDegree p m : ZMod 2) = p i)
    (v : K → coneBulkCompletedAlgebra dataτ)
    (σ : coneBulkCompletedAlgebra data →ₐ[ℂ] coneBulkCompletedAlgebra dataτ)
    (hv : ∀ i β n z k, OddSquarefree p n → cf z k (coneBulkCoefficient dataτ β Mon[dτ,τ,n] (v i)) =
      if z = 0 then (((u i).coeff β).coeff n).coeff k else 0)
    (hσs : ∀ s, σ Scal[data,s] = Scal[dataτ,s])
    (hσQ : ∀ β, σ Curve[data,β] = Curve[dataτ,β])
    (hσb : ∀ a, σ Bulk[data,d,a] = ∑ i, coords i (enum a) • v i)
    (htr : ∀ n, ∃ m, ∀ x, ConeBulkTruncationZero data m x → ConeBulkTruncationZero dataτ n (σ x))
    (x : coneBulkCompletedAlgebra data) (F G : 𝒮(p,e,LaurentSeries (LaurentPolynomial ℂ)))
    (c : M → (J →₀ ℕ) → ℤ → ℕ → ℂ)
    (hc : ∀ β (ν : Idx[d]) z k, cf z k (coneBulkCoefficient data β ν x) =
      bulkKoszulSign w (ν.2.sort.map fun n => enum n.val).get •
        c β (ν.1.sum (fun n k => Finsupp.single (enum n.val) k) +
          ∑ n ∈ ν.2, Finsupp.single (enum n.val) 1) k z)
    (hF : ∀ β n k z, (((F.coeff β).coeff n).coeff k).coeff z =
      if 0 ≤ z then finiteSliceRestrictionCoefficient p coords (fun m => c β m k z.toNat) n else 0)
    (hG : IsLoopBulkSubstitution p e u F G) (β : M) (n : K →₀ ℕ) (z : ℕ) (k : ℤ)
    (hn : OddSquarefree p n) :
    cf z k (coneBulkCoefficient dataτ β Mon[dτ,τ,n] (σ x)) =
      (((G.coeff β).coeff n).coeff k).coeff (z : ℤ) := by
  obtain ⟨ρ, hρ⟩ := coneBulkSliceSeries_exists dataτ e hpos hfin p τ hτ hp
    (j : S →+* LaurentSeries (LaurentPolynomial ℂ))
  have he := coneBulkSubstitution_restriction_series data dataτ e hpos hfin p τ hτ hp
    enum w hw coords hcoords cf j hj u hu hpar v σ hv hσs hσQ hσb htr x F G c hc hF hG ρ hρ
  have hmain : j (coneBulkCoefficient dataτ β Mon[dτ,τ,n] (σ x)) = (G.coeff β).coeff n := by
    rw [← he]
    exact (hρ _ β n hn).symm
  have h := congrArg (fun a : LaurentSeries (LaurentPolynomial ℂ) => (a.coeff k).coeff (z : ℤ)) hmain
  refine Eq.trans ?_ h
  exact ((hj _ k z).trans (by rw [ite_eq_left (Int.natCast_nonneg z), Int.toNat_natCast])).symm

/-- Restriction along parity-preserving linear forms retains the parity of the odd support. -/
theorem kirwanRestriction_parity
    {K J : Type} [Fintype K] [LinearOrder K] [LinearOrder J]
    {d : {a : ℕ // 0 < a} → ℕ} (p : K → ZMod 2)
    (enum : {a : ℕ // 0 < a} ≃ J) (q : J → ZMod 2)
    (hq : ∀ n, q (enum n) = (d n : ZMod 2))
    (coords : K → J →₀ ℂ) (hcoords : ∀ i a, coords i a ≠ 0 → q a = p i)
    (f : (J →₀ ℕ) → ℂ) (b : ZMod 2)
    (hf : ∀ ν : Idx[d], f (ν.1.sum (fun n k => Finsupp.single (enum n.val) k) +
          ∑ n ∈ ν.2, Finsupp.single (enum n.val) 1) ≠ 0 → (ν.2.card : ZMod 2) = b)
    (n : K →₀ ℕ) (hn : finiteSliceRestrictionCoefficient p coords f n ≠ 0) :
    (oddDegree p n : ZMod 2) = b := by
  classical
  let g := fun m => if OddSquarefree q m then f m else 0
  obtain ⟨s, -, hs, he⟩ :=
    finiteSliceRestrictionCoefficient_eq_sum_words (A := ℂ) p q coords hcoords n
  have hg : finiteSliceRestrictionCoefficient p coords g n ≠ 0 := by
    rw [he g]
    rw [he f] at hn
    refine ne_of_eq_of_ne (Finset.sum_congr rfl ?_) hn
    intro m hm
    simp only [g, ite_eq_left (hs m hm)]
  have hw {I : Type} (r : I → ZMod 2) (m : I →₀ ℕ) :
      m.sum (fun i k => (k : ℤ) * (if r i = 1 then 1 else 0)) = (oddDegree r m : ℤ) := by
    simp [oddDegree_apply, Finsupp.sum, mul_ite]
  obtain ⟨m, hm, hmn⟩ := finiteSliceRestrictionCoefficient_exists_term_weight
    (LinearMap.id : ℂ →ₗ[ℂ] ℂ) p coords g n
    (fun a => if q a = 1 then 1 else 0) (fun i => if p i = 1 then 1 else 0)
    (fun i a ha => by rw [hcoords i a ha]) hg
  rw [hw q, hw p] at hmn
  change g m ≠ 0 at hm
  have hsq : OddSquarefree q m := by
    by_contra h
    exact hm (ite_eq_right h)
  rw [show g m = f m from ite_eq_left hsq] at hm
  obtain ⟨ν, rfl⟩ := exists_expo enum q hq m hsq
  have hev (a : {a // Even (d a)}) : q (enum a.val) ≠ 1 := by
    rw [hq, ne_eq, ← odd_iff_natCast]
    exact Nat.not_odd_iff_even.mpr a.property
  have hod (a : {a // Odd (d a)}) : q (enum a.val) = 1 :=
    (hq _).trans ((odd_iff_natCast _).mp a.property)
  rw [← Int.ofNat_inj.mp hmn, ← hf ν hm]
  simp only [expo, Finsupp.sum, map_add, map_sum]
  simp [oddDegree_apply, hev, hod]

/-- Every monomial supported on the selected variables comes from a squarefree slice exponent. -/
theorem kirwanSliceMon_preimage {K : Type} [Fintype K] [LinearOrder K]
    {d : {a : ℕ // 0 < a} → ℕ} (p : K → ZMod 2)
    (τ : K ↪ {a : ℕ // 0 < a}) (hp : ∀ i, p i = (d (τ i) : ZMod 2))
    (ν : Idx[d]) (he : ∀ a ∈ ν.1.support, a.val ∈ Finset.univ.map τ)
    (ho : ∀ a ∈ ν.2, a.val ∈ Finset.univ.map τ) :
    ∃ n : K →₀ ℕ, OddSquarefree p n ∧ Mon[d,τ,n] = ν ∧ oddDegree p n = ν.2.card := by
  classical
  let m := expo (Equiv.refl _) ν
  have hme (a : {a // Even (d a)}) : m a.val = ν.1 a := expo_even (Equiv.refl _) ν a
  have hmo (a : {a // Odd (d a)}) : m a.val = if a ∈ ν.2 then 1 else 0 :=
    expo_odd (Equiv.refl _) ν a
  let n := Finsupp.comapDomain τ m τ.injective.injOn
  have hmn : Finsupp.mapDomain τ n = m := by
    ext j
    by_cases hj : j ∈ Set.range τ
    · obtain ⟨i, rfl⟩ := hj
      rw [Finsupp.mapDomain_apply_of_injective τ.injective]
      rfl
    rw [Finsupp.mapDomain_of_notMem_range _ _ hj]
    have hj' : j ∉ Finset.univ.map τ := by
      intro h
      obtain ⟨i, _, hi⟩ := Finset.mem_map.mp h
      exact hj ⟨i, hi⟩
    rcases Nat.even_or_odd (d j) with h | h
    · rw [hme ⟨j,h⟩]
      exact (Finsupp.notMem_support_iff.mp (fun hh => hj' (he _ hh))).symm
    · rw [hmo ⟨j,h⟩, ite_eq_right (fun hh => hj' (ho _ hh))]
  refine ⟨n, oddSquarefree_iff.mpr ?_, ?_, ?_⟩
  · intro i hi
    rw [hp, ← odd_iff_natCast] at hi
    change m (τ i) ≤ 1
    rw [hmo ⟨τ i,hi⟩]
    split <;> decide
  · rw [hmn]
    refine Prod.ext (Finsupp.ext fun a => hme a) ?_
    change m.support.subtype _ = ν.2
    ext a
    rw [Finset.mem_subtype, Finsupp.mem_support_iff, hmo]
    simp
  · let q := fun a => (d a : ZMod 2)
    have heq : oddDegree p n = oddDegree q m := by
      rw [← hmn, oddDegree_apply, oddDegree_apply, Finsupp.sum_mapDomain_index
        (fun a => by simp) (fun a x y => by split <;> simp)]
      simp only [q, hp]
    rw [heq]
    have hev (a : {a // Even (d a)}) : q a.val ≠ 1 :=
      fun h => (Nat.not_odd_iff_even.mpr a.property) ((odd_iff_natCast _).mpr h)
    have hod (a : {a // Odd (d a)}) : q a.val = 1 := (odd_iff_natCast _).mp a.property
    simp only [m, expo, Finsupp.sum, map_add, map_sum, Equiv.refl_apply]
    simp [oddDegree_apply, hev, hod]

/-- Reading a signed entry after substitution amounts to applying the constant row sign
to the image of the unsigned bulk element. -/
theorem kirwanSignedSubstitution
    {S M : Type} [CommRing S] [Algebra ℂ S] [AddCommMonoid M]
    {GS : ℤ → Submodule ℂ S} {degM degMτ : M →+ ℤ} {wt wtτ : M →+ ℝ} {d dτ : {a : ℕ // 0 < a} → ℕ}
    (data : ConeBulkCompletionData ℂ S GS M degM wt d)
    (dataτ : ConeBulkCompletionData ℂ S GS M degMτ wtτ dτ)
    (e : M →+ ℝ) (hpos : ∀ β, β ≠ 0 → 0 < e β) (hfin : ∀ c : ℝ, {β | e β < c}.Finite)
    {K J : Type} [Fintype K] [LinearOrder K] [LinearOrder J] (p : K → ZMod 2)
    (τ : K ↪ {a : ℕ // 0 < a}) (hτ : StrictMono τ) (hp : ∀ i, p i = (dτ (τ i) : ZMod 2))
    (enum : {a : ℕ // 0 < a} ≃ J) (w : J → ℤ) (hw : ∀ n, (w (enum n) : ZMod 2) = (d n : ZMod 2))
    (coords : K → J →₀ ℂ) (hcoords : ∀ i a, coords i a ≠ 0 → (w a : ZMod 2) = p i)
    (cf : ℕ → ℤ → S → ℂ) (j : S →ₐ[ℂ] LaurentSeries (LaurentPolynomial ℂ))
    (hj : ∀ s k (z : ℤ), ((j s).coeff k).coeff z = if 0 ≤ z then cf z.toNat k s else 0)
    (u : K → 𝒮(p,e,LaurentSeries ℂ)) (hu : ∀ i, ((u i).coeff 0).coeff 0 = 0)
    (hpar : ∀ i d m, ((u i).coeff d).coeff m ≠ 0 → (oddDegree p m : ZMod 2) = p i)
    (v : K → coneBulkCompletedAlgebra dataτ)
    (σ : coneBulkCompletedAlgebra data →ₐ[ℂ] coneBulkCompletedAlgebra dataτ)
    (hv : ∀ i β n z k, OddSquarefree p n → cf z k (coneBulkCoefficient dataτ β Mon[dτ,τ,n] (v i)) =
      if z = 0 then (((u i).coeff β).coeff n).coeff k else 0)
    (hσs : ∀ s, σ Scal[data,s] = Scal[dataτ,s])
    (hσQ : ∀ β, σ Curve[data,β] = Curve[dataτ,β])
    (hσb : ∀ a, σ Bulk[data,d,a] = ∑ i, coords i (enum a) • v i)
    (htr : ∀ n, ∃ m, ∀ x, ConeBulkTruncationZero data m x → ConeBulkTruncationZero dataτ n (σ x))
    (x : coneBulkCompletedAlgebra data) (F : 𝒮(p,e,LaurentSeries (LaurentPolynomial ℂ)))
    (c : M → (J →₀ ℕ) → ℤ → ℕ → ℂ)
    (hc : ∀ β (ν : Idx[d]) z k, cf z k (coneBulkCoefficient data β ν x) =
      bulkKoszulSign w (ν.2.sort.map fun n => enum n.val).get •
        c β (ν.1.sum (fun n k => Finsupp.single (enum n.val) k) +
          ∑ n ∈ ν.2, Finsupp.single (enum n.val) 1) k z)
    (b : ZMod 2) (r : ℕ)
    (hx : ∀ β (ν : Idx[d]) z k, cf z k (coneBulkCoefficient data β ν x) ≠ 0 →
      (ν.2.card : ZMod 2) = b)
    (hF : ∀ β n k z, (((F.coeff β).coeff n).coeff k).coeff z =
      if 0 ≤ z then (-1 : ℂ) ^ (oddDegree p n * r) *
        finiteSliceRestrictionCoefficient p coords (fun m => c β m k z.toNat) n else 0)
    (θ : 𝒮(p,e,LaurentSeries (LaurentPolynomial ℂ)) →+* 𝒮(p,e,LaurentSeries (LaurentPolynomial ℂ)))
    (hθ : ∀ y, IsLoopBulkSubstitution p e u y (θ y))
    (ρ : coneBulkCompletedAlgebra dataτ →+* 𝒮(p,e,LaurentSeries (LaurentPolynomial ℂ)))
    (hρ : ∀ y β n, OddSquarefree p n →
      ((ρ y).coeff β).coeff n = j (coneBulkCoefficient dataτ β Mon[dτ,τ,n] y)) :
    θ F = (-1) ^ (b.val * (r : ZMod 2).val) * ρ (σ x) := by
  have hpF : ∀ β n k z, (((F.coeff β).coeff n).coeff k).coeff z ≠ 0 →
      (oddDegree p n : ZMod 2) = b := by
    intro β n k z h
    rw [hF] at h
    split at h
    · refine kirwanRestriction_parity p enum (fun a => (w a : ZMod 2)) hw coords hcoords
        (fun m => c β m k z.toNat) b ?_ n (right_ne_zero_of_mul h)
      intro ν hν
      apply hx β ν z.toNat k
      rw [hc]
      intro hzero
      apply hν
      have he := congrArg (fun t : ℂ => bulkKoszulSign w
        (ν.2.sort.map fun n => enum n.val).get • t) hzero
      simpa only [smul_smul, QRR.bulkKoszulSign_mul_self, one_smul, smul_zero] using he
    · exact False.elim (h rfl)
  let G := (-1) ^ (b.val * (r : ZMod 2).val) * F
  have hG := (signedLoopEntry_iff p e b r F G hpF).mp rfl
  have hsign {A : Type} [Ring A] (t : ℕ) : (-1 : A) ^ t * (-1) ^ t = 1 := by
    rw [← pow_add]
    exact Even.neg_one_pow ⟨t, rfl⟩
  have hraw := coneBulkSubstitution_restriction_series data dataτ e hpos hfin p τ hτ hp
    enum w hw coords hcoords cf j hj u hu hpar v σ hv hσs hσQ hσb htr x G (θ G) c hc
    (by
      intro β n k z
      rw [hG, hF]
      split
      · rw [← mul_assoc, hsign, one_mul]
      · rw [mul_zero]) (hθ G) ρ hρ
  rw [hraw]
  dsimp only [G]
  rw [map_mul, map_pow, map_neg, map_one, ← mul_assoc, hsign, one_mul]

end HodgeAtoms
