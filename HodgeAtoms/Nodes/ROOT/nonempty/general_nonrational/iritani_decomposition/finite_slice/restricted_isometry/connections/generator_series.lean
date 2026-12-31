module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.finite_cone_bulk_completion
public import HodgeAtoms.Nodes.«def».iritani.novikov_super_substitution
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.kirwan_core.substitution_coefficient.laurent_values
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.bulk_free_substitution_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.sigma_signs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_generators.api

/-!
A selected bulk variable of the cone-bulk ring has the series of the corresponding variable.
-/

public section

open scoped BigOperators TensorProduct DirectSum
open TauCeti

set_option quotPrecheck false
set_option autoImplicit false

namespace HodgeAtoms

open BlowupCoefficientRings

local notation "Pos" => {n : ℕ // 0 < n}
local notation "Idx[" d "]" =>
  (({a : Pos // Even (d a)} →₀ ℕ) × Finset {a : Pos // Odd (d a)})
local notation "𝒮(" p "," e "," A ")" =>
  NovikovSeries (SuperMvPowerSeries p (AlgHom.id A A)) _ e
local notation "Mon[" d "," τ "," n "]" =>
  ((Finsupp.subtypeDomain (fun j => Even (d j)) (Finsupp.mapDomain τ n),
    Finset.subtype (fun j => Odd (d j)) (Finsupp.mapDomain τ n).support) : Idx[d])

/-- The monomial of the bulk variable `b_a`. -/
private noncomputable abbrev varIdx (d : Pos → ℕ) (a : Pos) : Idx[d] :=
  if h : Even (d a) then (Finsupp.single ⟨a, h⟩ 1, ∅)
  else (0, {⟨a, Nat.not_even_iff_odd.mp h⟩})

private theorem varIdx_even {d : Pos → ℕ} (a : Pos) (b : {b : Pos // Even (d b)}) :
    (varIdx d a).1 b = if b.val = a then 1 else 0 := by
  classical
  by_cases h : Even (d a)
  · simp only [varIdx, dite_eq_left h]
    rw [Finsupp.single_apply]
    exact if_congr ⟨fun h' => (congrArg Subtype.val h').symm, fun h' => Subtype.ext h'.symm⟩ rfl rfl
  · simp only [varIdx, dite_eq_right h]
    have hb : ¬b.val = a := fun h' => h (h' ▸ b.2)
    rw [ite_eq_right hb, Finsupp.zero_apply]

private theorem varIdx_odd {d : Pos → ℕ} (a : Pos) (b : {b : Pos // Odd (d b)}) :
    b ∈ (varIdx d a).2 ↔ b.val = a := by
  classical
  by_cases h : Even (d a)
  · simp only [varIdx, dite_eq_left h]
    exact ⟨fun h' => absurd h' (Finset.notMem_empty b),
      fun h' => absurd h (Nat.not_even_iff_odd.mpr (h' ▸ b.2))⟩
  · simp only [varIdx, dite_eq_right h, Finset.mem_singleton]
    exact ⟨fun h' => congrArg Subtype.val h', fun h' => Subtype.ext h'⟩

/-- A monomial in the selected variables without repeated odd variable is the variable `b_(τ i)`
exactly when its exponent is the `i`-th unit vector. -/
private theorem monomial_eq_varIdx_iff {K : Type} (τ : K ↪ Pos) {d : Pos → ℕ} (n : K →₀ ℕ)
    (hn : ∀ l, Odd (d (τ l)) → n l ≤ 1) (i : K) :
    Mon[d,τ,n] = varIdx d (τ i) ↔ n = Finsupp.single i 1 := by
  classical
  have hval : ∀ l, Finsupp.mapDomain τ n (τ l) = n l :=
    fun l => Finsupp.mapDomain_apply_of_injective τ.injective n l
  constructor
  · intro h
    refine Finsupp.ext fun l => ?_
    rw [Finsupp.single_apply]
    by_cases hl : Even (d (τ l))
    · have h1 := DFunLike.congr_fun (congrArg Prod.fst h) (⟨τ l, hl⟩ : {b : Pos // Even (d b)})
      rw [varIdx_even] at h1
      rw [← hval l]
      refine h1.trans (if_congr ⟨fun h' => (τ.injective h').symm, fun h' => by rw [h']⟩ rfl rfl)
    · have hl' := Nat.not_even_iff_odd.mp hl
      have h1 : (⟨τ l, hl'⟩ : {b : Pos // Odd (d b)}) ∈ Mon[d,τ,n].2 ↔ τ l = τ i := by
        rw [h]
        exact varIdx_odd (τ i) _
      rw [Finset.mem_subtype, Finsupp.mem_support_iff, hval] at h1
      have h2 := hn l hl'
      by_cases hli : i = l
      · rw [ite_eq_left hli]
        have h3 : n l ≠ 0 := h1.mpr (by rw [hli])
        omega
      · rw [ite_eq_right hli]
        by_contra h3
        exact hli (τ.injective (h1.mp h3)).symm
  · rintro rfl
    refine Prod.ext (Finsupp.ext fun b => ?_) (Finset.ext fun b => ?_)
    · rw [varIdx_even]
      change Finsupp.mapDomain τ (Finsupp.single i 1) b.val = _
      rw [Finsupp.mapDomain_single, Finsupp.single_apply]
      exact if_congr ⟨fun h => h.symm, fun h => h.symm⟩ rfl rfl
    · rw [varIdx_odd, Finset.mem_subtype, Finsupp.mem_support_iff, Finsupp.mapDomain_single,
        Finsupp.single_apply]
      by_cases h : τ i = b.val
      · rw [ite_eq_left h]
        exact ⟨fun _ => h.symm, fun _ => one_ne_zero⟩
      · rw [ite_eq_right h]
        exact ⟨fun h' => absurd rfl h', fun h' => absurd h'.symm h⟩

/-- The bulk variable `b_(τ i)` lies in the finite completion on the selected variables and has the
series of the `i`-th variable. -/
theorem finiteSlice_generator_series
    (degA : ℤ) (laur : LaurentGradedCompletionData ℂ 2 degA)
    (M : Type) [AddCommMonoid M] (degM : M →+ ℤ) (wt : M →+ ℝ) (d : Pos → ℕ)
    (data : @ConeBulkCompletionData ℂ inferInstance laur.1 laur.2.1
      laur.2.2.1 laur.2.2.2.1 M inferInstance degM wt d)
    (e : M →+ ℝ) {K : Type} [Fintype K] [LinearOrder K] (p : K → ZMod 2)
    (cd : K → ℕ) (τ : K ↪ Pos) (hcd : ∀ i, d (τ i) = cd i) (stride : ℤ) (hstride : 0 < stride)
    (i : K) :
    letI := laur.2.1
    letI := laur.2.2.1
    let y : coneBulkCompletedAlgebra data :=
      (laurentConeBulkGenerators degA laur M degM wt d data).2.2.2 (τ i)
    let f : 𝒮(p,e,LaurentSeries ℂ) := NovikovSeries.single 0
      (SuperMvPowerSeries.X p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) i)
    y ∈ finiteConeBulkCompletion data (Finset.univ.map τ) ∧
      ∀ (β : M) (n : K →₀ ℕ) (z : ℕ) (k : ℤ), (∀ l, Odd (cd l) → n l ≤ 1) →
        laur.presentation.coefficient z k (coneBulkCoefficient data β Mon[d,τ,n] y) =
          if z = 0 ∧ stride ∣ k then ((f.coeff β).coeff n).coeff (k / stride) else 0 := by
  classical
  let := laur.2.1
  let := laur.2.2.1
  intro y f
  have hy : ∀ (β : M) (ν : Idx[d]), coneBulkCoefficient data β ν y =
      if (β, ν) = ((0 : M), varIdx d (τ i)) then (1 : laur.1) else 0 := by
    intro β ν
    have h := coneBulkCoefficient_bulkC laur data (τ i) β ν
    dsimp only [y]
    rw [laurentConeBulkGenerators_bulk]
    convert h using 2
  refine ⟨(mem_finiteConeBulkCompletion data _ y).2 fun β ν hν => ?_, fun β n z k hn => ?_⟩
  · rw [hy, ite_eq_right]
    intro h
    have h2 : ν = varIdx d (τ i) := congrArg Prod.snd h
    have hmem : τ i ∈ Finset.univ.map τ := Finset.mem_map_of_mem τ (Finset.mem_univ i)
    rcases hν with ⟨a, ha, hna⟩ | ⟨a, ha, hna⟩
    · rw [h2, Finsupp.mem_support_iff, varIdx_even] at ha
      have h3 : a.val = τ i := by
        by_contra h3
        exact ha (ite_eq_right h3)
      exact hna (h3 ▸ hmem)
    · rw [h2, varIdx_odd] at ha
      exact hna (ha ▸ hmem)
  · have hiff := monomial_eq_varIdx_iff τ (d := d) n (fun l hl => hn l (hcd l ▸ hl)) i
    have hk : k / stride = 0 ∧ stride ∣ k ↔ k = 0 := by
      constructor
      · rintro ⟨h1, h2⟩
        rw [← Int.ediv_mul_cancel h2, h1, zero_mul]
      · rintro rfl
        exact ⟨Int.zero_ediv _, dvd_zero _⟩
    rw [hy]
    by_cases hβ : β = 0
    · subst hβ
      have hf : f.coeff 0 =
          SuperMvPowerSeries.X p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)) i :=
        NovikovSeries.coeff_single_same _ _
      rw [hf]
      by_cases hni : n = Finsupp.single i 1
      · have hcond : ((0 : M), Mon[d,τ,n]) = ((0 : M), varIdx d (τ i)) :=
          Prod.ext rfl (hiff.mpr hni)
        rw [ite_eq_left hcond, laurentCoefficient_one]
        subst hni
        rw [SuperMvPowerSeries.coeff_X_same]
        by_cases hz : z = 0 ∧ stride ∣ k
        · rw [ite_eq_left hz]
          by_cases hk0 : k = 0
          · subst hk0
            rw [ite_eq_left ⟨hz.1, rfl⟩, Int.zero_ediv]
            rw [HahnSeries.coeff_one, ite_eq_left rfl]
          · rw [ite_eq_right fun h => hk0 h.2]
            rw [HahnSeries.coeff_one, ite_eq_right fun h => hk0 (hk.mp ⟨h, hz.2⟩)]
        · rw [ite_eq_right hz, ite_eq_right]
          rintro ⟨h1, rfl⟩
          exact hz ⟨h1, dvd_zero _⟩
      · rw [ite_eq_right fun h => hni (hiff.mp (congrArg Prod.snd h)), map_zero,
          SuperMvPowerSeries.coeff_X_ne hni, HahnSeries.coeff_zero, ite_self]
    · have hf : f.coeff β = 0 := NovikovSeries.coeff_single_of_ne hβ _
      rw [ite_eq_right fun h => hβ (congrArg Prod.fst h), map_zero, hf,
        SuperMvPowerSeries.coeff_zero, HahnSeries.coeff_zero, ite_self]

end HodgeAtoms
