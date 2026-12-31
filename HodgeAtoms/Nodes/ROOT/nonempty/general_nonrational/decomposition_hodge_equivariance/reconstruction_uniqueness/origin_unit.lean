module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.triangular
public import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.coefficients
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Matrix.Diagonal
public import Mathlib.Data.Finsupp.Antidiagonal
public import Mathlib.Data.Finsupp.Weight

public noncomputable section

open TauCeti
open Classical

namespace HodgeAtoms

set_option quotPrecheck false

local notation "𝒮(" p "," e "," A ")" => TauCeti.NovikovSeries
  (TauCeti.SuperMvPowerSeries p (AlgHom.id A A)) _ e

/-- The nonrecursive summand of a matrix product coefficient is nonzero only away from the
origin, so the other factor shrinks along the product well-order on `D × (K →₀ ℕ)`:
either the class has strictly smaller energy, or the class is the same and the bulk
monomial has strictly smaller degree. This is the version used when the recursion is on
the second factor. -/
private theorem energy_or_degree_smaller_snd
    {D K : Type} [AddCommMonoid D] [LinearOrder K]
    (e : D →+ ℝ) (hp : ∀ d, d ≠ 0 → 0 < e d)
    {d : D} {m : K →₀ ℕ} {qd : D × D} {pm : (K →₀ ℕ) × (K →₀ ℕ)}
    (hqd : qd.1 + qd.2 = d) (hpm : pm.1 + pm.2 = m)
    (hne : ¬((qd.1, pm.1) = (0, 0))) :
    e qd.2 < e d ∨ (qd.2 = d ∧ pm.2.degree < m.degree) := by
  have h0 (β : D) : 0 ≤ e β := by
    rcases eq_or_ne β 0 with rfl | h
    · rw [map_zero]
    · exact (hp β h).le
  have he : e qd.1 + e qd.2 = e d := by rw [← map_add, hqd]
  rcases eq_or_ne qd.1 0 with hqd1 | hne1
  · right
    have hpm1 : pm.1 ≠ 0 := fun h => hne (Prod.ext hqd1 h)
    have hd2 : qd.2 = d := by
      have h := hqd
      rw [hqd1, zero_add] at h
      exact h
    refine ⟨hd2, ?_⟩
    have hdeg : pm.1.degree + pm.2.degree = m.degree := by
      rw [← hpm, map_add]
    have h1 : 1 ≤ pm.1.degree :=
      Nat.one_le_iff_ne_zero.mpr (fun h => hpm1 ((Finsupp.degree_eq_zero_iff _).mp h))
    omega
  · left
    have h1 : 0 < e qd.1 := hp qd.1 hne1
    have h2 := h0 qd.2
    linarith

/-- The same decrease for the first factor, used when the recursion is on the first factor. -/
private theorem energy_or_degree_smaller_fst
    {D K : Type} [AddCommMonoid D] [LinearOrder K]
    (e : D →+ ℝ) (hp : ∀ d, d ≠ 0 → 0 < e d)
    {d : D} {m : K →₀ ℕ} {qd : D × D} {pm : (K →₀ ℕ) × (K →₀ ℕ)}
    (hqd : qd.1 + qd.2 = d) (hpm : pm.1 + pm.2 = m)
    (hne : ¬((qd.2, pm.2) = (0, 0))) :
    e qd.1 < e d ∨ (qd.1 = d ∧ pm.1.degree < m.degree) := by
  have h0 (β : D) : 0 ≤ e β := by
    rcases eq_or_ne β 0 with rfl | h
    · rw [map_zero]
    · exact (hp β h).le
  have he : e qd.1 + e qd.2 = e d := by rw [← map_add, hqd]
  rcases eq_or_ne qd.2 0 with hqd2 | hne2
  · right
    have hpm2 : pm.2 ≠ 0 := fun h => hne (Prod.ext hqd2 h)
    have hd1 : qd.1 = d := by
      have h := hqd
      rw [hqd2, add_zero] at h
      exact h
    refine ⟨hd1, ?_⟩
    have hdeg : pm.1.degree + pm.2.degree = m.degree := by
      rw [← hpm, map_add]
    have h1 : 1 ≤ pm.2.degree :=
      Nat.one_le_iff_ne_zero.mpr (fun h => hpm2 ((Finsupp.degree_eq_zero_iff _).mp h))
    omega
  · left
    have h1 : 0 < e qd.2 := hp qd.2 hne2
    have h2 := h0 qd.1
    linarith

/-- The constant-term computation shared by both inverse constructions: if `T` minus the
identity has zero `(0,0)`-coefficients, so does `T - 1`. -/
private theorem originUnit_coeff_sub_one
    {D K A : Type} [AddCommMonoid D] [LinearOrder K] [Fintype K] [CommRing A]
    (p : K → ZMod 2) (e : D →+ ℝ)
    (_hp : ∀ d, d ≠ 0 → 0 < e d)
    (T : Matrix K K 𝒮(p, e, A))
    (ht0 : ∀ i j, ((T i j).coeff 0).coeff 0 = if i = j then 1 else 0) :
    ∀ i j, (((T - 1 : Matrix K K 𝒮(p, e, A)) i j).coeff 0).coeff 0 = 0 := by
  classical
  intro i j
  have h1 : (((1 : Matrix K K 𝒮(p, e, A)) i j).coeff 0).coeff 0 = if i = j then 1 else 0 := by
    by_cases hij : i = j
    · subst hij
      rw [Matrix.one_apply_eq, if_pos rfl, NovikovSeries.coeff_one, ite_eq_left rfl,
        SuperMvPowerSeries.coeff_one, ite_eq_left rfl]
    · rw [Matrix.one_apply_ne hij, if_neg hij, NovikovSeries.coeff_zero,
        SuperMvPowerSeries.coeff_zero]
  show ((T i j - (1 : Matrix K K 𝒮(p, e, A)) i j).coeff 0).coeff 0 = 0
  rw [NovikovSeries.coeff_sub, SuperMvPowerSeries.coeff_sub, ht0 i j, h1, sub_self]

/-- The right inverse half: a matrix whose `(0,0)`-terms are the identity has a right inverse. -/
private theorem originUnitRightInv
    {D K A : Type} [AddCommMonoid D] [LinearOrder K] [Fintype K] [CommRing A]
    (p : K → ZMod 2) (e : D →+ ℝ)
    (hp : ∀ d, d ≠ 0 → 0 < e d)
    (hfin : ∀ C : ℝ, {d | e d < C}.Finite)
    (T : Matrix K K 𝒮(p, e, A))
    (ht0 : ∀ i j, ((T i j).coeff 0).coeff 0 = if i = j then 1 else 0) :
    ∃ W : Matrix K K 𝒮(p, e, A), T * W = 1 := by
  classical
  let V : Matrix K K 𝒮(p, e, A) := T - 1
  let F : D × (K →₀ ℕ) → Matrix K K A :=
    (novikovSuper_wellFounded (K := K) hfin).fix fun dm rec =>
      Matrix.of fun i j =>
        if hi : OddSquarefree p dm.2 then
          (if dm.1 = 0 ∧ dm.2 = 0 then (if i = j then (1 : A) else 0) else 0) -
            ∑ l : K, ∑ qd ∈ (finite_add_eq_of_energy hp hfin dm.1).toFinset,
              ∑ pm ∈ Finset.antidiagonal dm.2,
                if h1 : qd.1 + qd.2 = dm.1 ∧ pm.1 + pm.2 = dm.2 then
                  if hne : (qd.1, pm.1) = (0, 0) then 0 else
                    ((-1 : ℤˣ) ^ koszulExponent p pm.1 pm.2) •
                      (((V i l).coeff qd.1).coeff pm.1 *
                        (rec (qd.2, pm.2)
                          (energy_or_degree_smaller_snd e hp h1.1 h1.2 hne) l j))
                else 0
        else 0
  have hV : ∀ i j, ((V i j).coeff 0).coeff 0 = 0 := originUnit_coeff_sub_one p e hp T ht0
  have hF : ∀ dm, F dm = Matrix.of
      (fun i j =>
        if hi : OddSquarefree p dm.2 then
          (if dm.1 = 0 ∧ dm.2 = 0 then (if i = j then (1 : A) else 0) else 0) -
            ∑ l : K, ∑ qd ∈ (finite_add_eq_of_energy hp hfin dm.1).toFinset,
              ∑ pm ∈ Finset.antidiagonal dm.2,
                if h1 : qd.1 + qd.2 = dm.1 ∧ pm.1 + pm.2 = dm.2 then
                  if hne : (qd.1, pm.1) = (0, 0) then 0 else
                    ((-1 : ℤˣ) ^ koszulExponent p pm.1 pm.2) •
                      (((V i l).coeff qd.1).coeff pm.1 *
                        (F (qd.2, pm.2) l j))
                else 0
        else 0) := fun dm => WellFounded.fix_eq _ _ dm
  let WEntry : K → K → 𝒮(p, e, A) := fun i j =>
    { coeff := fun d =>
        { coeff := fun m => (F (d, m)) i j
          coeff_eq_zero_of_not_oddSquarefree := fun {m} hm => by
            show (F (d, m)) i j = 0
            rw [hF (d, m)]
            simp only [Matrix.of_apply, dif_neg hm] }
      finite_lt := fun C => (hfin C).subset fun d hd => hd.2 }
  have hW0 : ∀ i j (d : D) (m : K →₀ ℕ),
      ((Matrix.of WEntry i j).coeff d).coeff m = (F (d, m)) i j := fun _ _ _ _ => rfl
  refine ⟨Matrix.of WEntry, ?_⟩
  apply Matrix.ext
  intro i j
  refine NovikovSeries.ext fun d => SuperMvPowerSeries.ext (funext fun n => ?_)
  by_cases hn : OddSquarefree p n
  · have hS : ∀ q : D × D,
        q ∈ (finite_add_eq_of_energy hp hfin d).toFinset ↔ q.1 + q.2 = d :=
      fun _ => Set.Finite.mem_toFinset _
    rw [Matrix.mul_apply, NovikovSeries.coeff_sum, superCoeff_sum]
    simp_rw [novikovSuper_coeff_mul _ _ d _ hS hn]
    let δ : K → 𝒮(p, e, A) := fun l => if i = l then (1 : 𝒮(p, e, A)) else 0
    have hTsplit : ∀ l a b, ((T i l).coeff a).coeff b =
        (((δ l).coeff a).coeff b) + ((V i l).coeff a).coeff b := by
      intro l a b
      have hTel : T i l = δ l + V i l := by
        by_cases hij : i = l
        · subst hij
          show T i i = (if i = i then (1 : 𝒮(p, e, A)) else 0) + (T - 1) i i
          rw [if_pos rfl, Matrix.sub_apply, Matrix.one_apply_eq]
          exact (add_sub_cancel 1 (T i i)).symm
        · show T i l = (if i = l then (1 : 𝒮(p, e, A)) else 0) + (T - 1) i l
          rw [if_neg hij, Matrix.sub_apply, Matrix.one_apply_ne hij, sub_zero, zero_add]
      rw [hTel, NovikovSeries.coeff_add, SuperMvPowerSeries.coeff_add]
    simp_rw [hTsplit, add_mul, smul_add]
    simp_rw [Finset.sum_add_distrib]
    -- Evaluate the identity part: only the `(0, 0)` summand survives.
    have hδ : ∑ l : K, ∑ qd ∈ (finite_add_eq_of_energy hp hfin d).toFinset,
          ∑ pm ∈ Finset.antidiagonal n,
            ((-1 : ℤˣ) ^ koszulExponent p pm.1 pm.2) •
              (((if i = l then (1 : 𝒮(p, e, A)) else 0).coeff qd.1).coeff pm.1 *
                (((Matrix.of WEntry) l j).coeff qd.2).coeff pm.2)
        = (((Matrix.of WEntry) i j).coeff d).coeff n := by
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i) (fun l _ hli => ?_)]
      · rw [if_pos rfl]
        have hSd0 : ((0 : D), d) ∈ (finite_add_eq_of_energy hp hfin d).toFinset :=
          Set.Finite.mem_toFinset _ |>.mpr (by simp)
        have hcoef0 : ∀ (qd : D × D) (hqd : qd.1 + qd.2 = d), qd.1 ≠ 0 →
            ∀ pm ∈ Finset.antidiagonal n,
            ((-1 : ℤˣ) ^ koszulExponent p pm.1 pm.2) •
              (((1 : 𝒮(p, e, A)).coeff qd.1).coeff pm.1 *
                (((Matrix.of WEntry) i j).coeff qd.2).coeff pm.2) = 0 := by
          intro qd hqd hqd1 pm _
          rw [NovikovSeries.coeff_one, if_neg hqd1, SuperMvPowerSeries.coeff_zero, zero_mul,
            smul_zero]
        rw [Finset.sum_eq_single_of_mem (0, d) hSd0 (fun qd hqd hqd' => ?_)]
        · dsimp only
          rw [Finset.sum_eq_single_of_mem (0, n) (Finset.mem_antidiagonal.mpr (by simp))
            (fun pm hpm hpm' => ?_)]
          · dsimp only
            have hk0 : koszulExponent p 0 n = 0 := by
              rw [TauCeti.koszulExponent_apply]
              simp
            rw [hk0, pow_zero, one_smul, NovikovSeries.coeff_one, ite_eq_left rfl,
              SuperMvPowerSeries.coeff_one, ite_eq_left rfl, one_mul]
          · by_cases hpm1 : pm.1 = 0
            · have hpm2 : pm.2 = n := by
                have h := Finset.mem_antidiagonal.mp hpm
                rw [hpm1, zero_add] at h
                exact h
              exact absurd (Prod.ext hpm1 hpm2) hpm'
            · rw [NovikovSeries.coeff_one, ite_eq_left rfl, SuperMvPowerSeries.coeff_one,
                if_neg hpm1, zero_mul, smul_zero]
        · by_cases hqd1 : qd.1 = 0
          · have hd2 : qd.2 = d := by
              have h : qd.1 + qd.2 = d :=
                Set.Finite.mem_toFinset (finite_add_eq_of_energy hp hfin d) |>.mp hqd
              rw [hqd1, zero_add] at h
              exact h
            exact absurd (Prod.ext hqd1 hd2) hqd'
          · exact Finset.sum_eq_zero fun pm hpm =>
              hcoef0 qd (Set.Finite.mem_toFinset _ |>.mp hqd) hqd1 pm hpm
      · refine Finset.sum_eq_zero fun qd hqd => Finset.sum_eq_zero fun pm hpm => ?_
        rw [if_neg (fun h => hli h.symm), NovikovSeries.coeff_zero,
          SuperMvPowerSeries.coeff_zero, zero_mul, smul_zero]
    rw [hδ]
    -- Identify the `V`-part with the recursion subtrahend of `F`.
    have hVpart : ∑ l : K, ∑ qd ∈ (finite_add_eq_of_energy hp hfin d).toFinset,
          ∑ pm ∈ Finset.antidiagonal n,
            ((-1 : ℤˣ) ^ koszulExponent p pm.1 pm.2) •
              (((V i l).coeff qd.1).coeff pm.1 *
                (((Matrix.of WEntry) l j).coeff qd.2).coeff pm.2)
        = ∑ l : K, ∑ qd ∈ (finite_add_eq_of_energy hp hfin d).toFinset,
            ∑ pm ∈ Finset.antidiagonal n,
              if h1 : qd.1 + qd.2 = d ∧ pm.1 + pm.2 = n then
                (if hne : (qd.1, pm.1) = (0, 0) then 0 else
                  ((-1 : ℤˣ) ^ koszulExponent p pm.1 pm.2) •
                    (((V i l).coeff qd.1).coeff pm.1 * (F (qd.2, pm.2) l j)))
              else 0 := by
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun qd hqd =>
        Finset.sum_congr rfl fun pm hpm => ?_
      have hqd' : qd.1 + qd.2 = d := Set.Finite.mem_toFinset _ |>.mp hqd
      have hpm' : pm.1 + pm.2 = n := Finset.mem_antidiagonal.mp hpm
      rw [dif_pos ⟨hqd', hpm'⟩]
      by_cases hz : (qd.1, pm.1) = (0, 0)
      · have h1 : qd.1 = 0 := congrArg Prod.fst hz
        have h2 : pm.1 = 0 := congrArg Prod.snd hz
        rw [h1, h2, dif_pos rfl, hV i l, zero_mul, smul_zero]
      · rw [dif_neg hz, hW0 l j qd.2 pm.2]
    rw [hVpart]
    -- Close via the recursion equation for `F`.
    have hfin2 : (((Matrix.of WEntry) i j).coeff d).coeff n +
        (∑ l : K, ∑ qd ∈ (finite_add_eq_of_energy hp hfin d).toFinset,
          ∑ pm ∈ Finset.antidiagonal n,
            if h1 : qd.1 + qd.2 = d ∧ pm.1 + pm.2 = n then
              (if hne : (qd.1, pm.1) = (0, 0) then 0 else
                ((-1 : ℤˣ) ^ koszulExponent p pm.1 pm.2) •
                  (((V i l).coeff qd.1).coeff pm.1 * (F (qd.2, pm.2) l j)))
            else 0)
        = (((1 : Matrix K K 𝒮(p, e, A)) i j).coeff d).coeff n := by
      rw [hW0, hF (d, n)]
      simp only [Matrix.of_apply, dif_pos hn, sub_add_cancel]
      by_cases h00 : d = 0 ∧ n = 0
      · rcases h00 with ⟨rfl, rfl⟩
        rw [if_pos ⟨rfl, rfl⟩]
        by_cases hij : i = j
        · subst hij
          rw [if_pos rfl, Matrix.one_apply_eq, NovikovSeries.coeff_one, ite_eq_left rfl,
            SuperMvPowerSeries.coeff_one, ite_eq_left rfl]
        · rw [if_neg hij, Matrix.one_apply_ne hij, NovikovSeries.coeff_zero,
          SuperMvPowerSeries.coeff_zero]
      · rw [if_neg h00]
        by_cases hij : i = j
        · subst hij
          rw [Matrix.one_apply_eq]
          by_cases hd : d = 0
          · subst hd
            have hn0 : n ≠ 0 := fun h => h00 ⟨rfl, h⟩
            rw [NovikovSeries.coeff_one, ite_eq_left rfl, SuperMvPowerSeries.coeff_one,
              if_neg hn0]
          · rw [NovikovSeries.coeff_one, if_neg hd, SuperMvPowerSeries.coeff_zero]
        · rw [Matrix.one_apply_ne hij, NovikovSeries.coeff_zero, SuperMvPowerSeries.coeff_zero]
    exact hfin2
  · have hLHS : (((T * Matrix.of WEntry) i j).coeff d).coeff n = 0 :=
      SuperMvPowerSeries.coeff_eq_zero_of_not_oddSquarefree _ hn
    have hRHS : (((1 : Matrix K K 𝒮(p, e, A)) i j).coeff d).coeff n = 0 :=
      SuperMvPowerSeries.coeff_eq_zero_of_not_oddSquarefree _ hn
    rw [hLHS, hRHS]

/-- A square matrix whose `(0,0)`-coefficients are the identity has a left inverse. The
construction mirrors `originUnitRightInv` with the factors in the other order. -/
private theorem originUnitLeftInv
    {D K A : Type} [AddCommMonoid D] [LinearOrder K] [Fintype K] [CommRing A]
    (p : K → ZMod 2) (e : D →+ ℝ)
    (hp : ∀ d, d ≠ 0 → 0 < e d)
    (hfin : ∀ C : ℝ, {d | e d < C}.Finite)
    (T : Matrix K K 𝒮(p, e, A))
    (ht0 : ∀ i j, ((T i j).coeff 0).coeff 0 = if i = j then 1 else 0) :
    ∃ W : Matrix K K 𝒮(p, e, A), W * T = 1 := by
  classical
  let V : Matrix K K 𝒮(p, e, A) := T - 1
  let F : D × (K →₀ ℕ) → Matrix K K A :=
    (novikovSuper_wellFounded (K := K) hfin).fix fun dm rec =>
      Matrix.of fun i j =>
        if hi : OddSquarefree p dm.2 then
          (if dm.1 = 0 ∧ dm.2 = 0 then (if i = j then (1 : A) else 0) else 0) -
            ∑ l : K, ∑ qd ∈ (finite_add_eq_of_energy hp hfin dm.1).toFinset,
              ∑ pm ∈ Finset.antidiagonal dm.2,
                if h1 : qd.1 + qd.2 = dm.1 ∧ pm.1 + pm.2 = dm.2 then
                  if hne : (qd.2, pm.2) = (0, 0) then 0 else
                    ((-1 : ℤˣ) ^ koszulExponent p pm.1 pm.2) •
                      ((rec (qd.1, pm.1)
                        (energy_or_degree_smaller_fst e hp h1.1 h1.2 hne) i l) *
                        ((V l j).coeff qd.2).coeff pm.2)
                else 0
        else 0
  have hV : ∀ i j, ((V i j).coeff 0).coeff 0 = 0 := originUnit_coeff_sub_one p e hp T ht0
  have hF : ∀ dm, F dm = Matrix.of
      (fun i j =>
        if hi : OddSquarefree p dm.2 then
          (if dm.1 = 0 ∧ dm.2 = 0 then (if i = j then (1 : A) else 0) else 0) -
            ∑ l : K, ∑ qd ∈ (finite_add_eq_of_energy hp hfin dm.1).toFinset,
              ∑ pm ∈ Finset.antidiagonal dm.2,
                if h1 : qd.1 + qd.2 = dm.1 ∧ pm.1 + pm.2 = dm.2 then
                  if hne : (qd.2, pm.2) = (0, 0) then 0 else
                    ((-1 : ℤˣ) ^ koszulExponent p pm.1 pm.2) •
                      ((F (qd.1, pm.1) i l) *
                        ((V l j).coeff qd.2).coeff pm.2)
                else 0
        else 0) := fun dm => WellFounded.fix_eq _ _ dm
  let WEntry : K → K → 𝒮(p, e, A) := fun i j =>
    { coeff := fun d =>
        { coeff := fun m => (F (d, m)) i j
          coeff_eq_zero_of_not_oddSquarefree := fun {m} hm => by
            show (F (d, m)) i j = 0
            rw [hF (d, m)]
            simp only [Matrix.of_apply, dif_neg hm] }
      finite_lt := fun C => (hfin C).subset fun d hd => hd.2 }
  have hW0 : ∀ i j (d : D) (m : K →₀ ℕ),
      ((Matrix.of WEntry i j).coeff d).coeff m = (F (d, m)) i j := fun _ _ _ _ => rfl
  refine ⟨Matrix.of WEntry, ?_⟩
  apply Matrix.ext
  intro i j
  refine NovikovSeries.ext fun d => SuperMvPowerSeries.ext (funext fun n => ?_)
  by_cases hn : OddSquarefree p n
  · have hS : ∀ q : D × D,
        q ∈ (finite_add_eq_of_energy hp hfin d).toFinset ↔ q.1 + q.2 = d :=
      fun _ => Set.Finite.mem_toFinset _
    rw [Matrix.mul_apply, NovikovSeries.coeff_sum, superCoeff_sum]
    simp_rw [novikovSuper_coeff_mul _ _ d _ hS hn]
    let δ : K → 𝒮(p, e, A) := fun l => if j = l then (1 : 𝒮(p, e, A)) else 0
    have hTsplit : ∀ l a b, ((T l j).coeff a).coeff b =
        (((δ l).coeff a).coeff b) + ((V l j).coeff a).coeff b := by
      intro l a b
      have hTel : T l j = δ l + V l j := by
        by_cases hjl : j = l
        · subst hjl
          show T j j = (if j = j then (1 : 𝒮(p, e, A)) else 0) + (T - 1) j j
          rw [if_pos rfl, Matrix.sub_apply, Matrix.one_apply_eq]
          exact (add_sub_cancel 1 (T j j)).symm
        · show T l j = (if j = l then (1 : 𝒮(p, e, A)) else 0) + (T - 1) l j
          rw [if_neg hjl, Matrix.sub_apply, Matrix.one_apply_ne (Ne.symm hjl), sub_zero,
            zero_add]
      rw [hTel, NovikovSeries.coeff_add, SuperMvPowerSeries.coeff_add]
    simp_rw [hTsplit, mul_add, smul_add]
    simp_rw [Finset.sum_add_distrib]
    -- Evaluate the identity part: only the `(0, 0)` summand survives.
    have hδ : ∑ l : K, ∑ qd ∈ (finite_add_eq_of_energy hp hfin d).toFinset,
          ∑ pm ∈ Finset.antidiagonal n,
            ((-1 : ℤˣ) ^ koszulExponent p pm.1 pm.2) •
              ((((Matrix.of WEntry) i l).coeff qd.1).coeff pm.1 *
                ((if j = l then (1 : 𝒮(p, e, A)) else 0).coeff qd.2).coeff pm.2)
        = (((Matrix.of WEntry) i j).coeff d).coeff n := by
      rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j) (fun l _ hli => ?_)]
      · rw [if_pos rfl]
        have hSd0 : ((d : D), 0) ∈ (finite_add_eq_of_energy hp hfin d).toFinset :=
          Set.Finite.mem_toFinset _ |>.mpr (by simp)
        have hcoef0 : ∀ (qd : D × D) (hqd : qd.1 + qd.2 = d), qd.2 ≠ 0 →
            ∀ pm ∈ Finset.antidiagonal n,
            ((-1 : ℤˣ) ^ koszulExponent p pm.1 pm.2) •
              ((((Matrix.of WEntry) i j).coeff qd.1).coeff pm.1 *
                ((1 : 𝒮(p, e, A)).coeff qd.2).coeff pm.2) = 0 := by
          intro qd hqd hqd2 pm _
          rw [NovikovSeries.coeff_one, if_neg hqd2, SuperMvPowerSeries.coeff_zero, mul_zero,
            smul_zero]
        rw [Finset.sum_eq_single_of_mem (d, 0) hSd0 (fun qd hqd hqd' => ?_)]
        · dsimp only
          rw [Finset.sum_eq_single_of_mem (n, 0) (Finset.mem_antidiagonal.mpr (by simp))
            (fun pm hpm hpm' => ?_)]
          · dsimp only
            have hk0 : koszulExponent p n 0 = 0 := by
              rw [TauCeti.koszulExponent_apply]
              simp
            rw [hk0, pow_zero, one_smul, NovikovSeries.coeff_one, ite_eq_left rfl,
              SuperMvPowerSeries.coeff_one, ite_eq_left rfl, mul_one]
          · by_cases hpm2 : pm.2 = 0
            · have hpm1 : pm.1 = n := by
                have h := Finset.mem_antidiagonal.mp hpm
                rw [hpm2, add_zero] at h
                exact h
              exact absurd (Prod.ext hpm1 hpm2) hpm'
            · rw [NovikovSeries.coeff_one, ite_eq_left rfl, SuperMvPowerSeries.coeff_one,
                if_neg hpm2, mul_zero, smul_zero]
        · by_cases hqd2 : qd.2 = 0
          · have hd1 : qd.1 = d := by
              have h : qd.1 + qd.2 = d :=
                Set.Finite.mem_toFinset (finite_add_eq_of_energy hp hfin d) |>.mp hqd
              rw [hqd2, add_zero] at h
              exact h
            exact absurd (Prod.ext hd1 hqd2) hqd'
          · exact Finset.sum_eq_zero fun pm hpm =>
              hcoef0 qd (Set.Finite.mem_toFinset _ |>.mp hqd) hqd2 pm hpm
      · refine Finset.sum_eq_zero fun qd hqd => Finset.sum_eq_zero fun pm hpm => ?_
        rw [if_neg (fun h => hli h.symm), NovikovSeries.coeff_zero,
          SuperMvPowerSeries.coeff_zero, mul_zero, smul_zero]
    rw [hδ]
    -- Identify the `V`-part with the recursion subtrahend of `F`.
    have hVpart : ∑ l : K, ∑ qd ∈ (finite_add_eq_of_energy hp hfin d).toFinset,
          ∑ pm ∈ Finset.antidiagonal n,
            ((-1 : ℤˣ) ^ koszulExponent p pm.1 pm.2) •
              ((((Matrix.of WEntry) i l).coeff qd.1).coeff pm.1 *
                ((V l j).coeff qd.2).coeff pm.2)
        = ∑ l : K, ∑ qd ∈ (finite_add_eq_of_energy hp hfin d).toFinset,
            ∑ pm ∈ Finset.antidiagonal n,
              if h1 : qd.1 + qd.2 = d ∧ pm.1 + pm.2 = n then
                (if hne : (qd.2, pm.2) = (0, 0) then 0 else
                  ((-1 : ℤˣ) ^ koszulExponent p pm.1 pm.2) •
                    ((F (qd.1, pm.1) i l) * ((V l j).coeff qd.2).coeff pm.2))
              else 0 := by
      refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun qd hqd =>
        Finset.sum_congr rfl fun pm hpm => ?_
      have hqd' : qd.1 + qd.2 = d := Set.Finite.mem_toFinset _ |>.mp hqd
      have hpm' : pm.1 + pm.2 = n := Finset.mem_antidiagonal.mp hpm
      rw [dif_pos ⟨hqd', hpm'⟩]
      by_cases hz : (qd.2, pm.2) = (0, 0)
      · have h1 : qd.2 = 0 := congrArg Prod.fst hz
        have h2 : pm.2 = 0 := congrArg Prod.snd hz
        rw [h1, h2, dif_pos rfl, hV l j, mul_zero, smul_zero]
      · rw [dif_neg hz, hW0 i l qd.1 pm.1]
    rw [hVpart]
    -- Close via the recursion equation for `F`.
    have hfin2 : (((Matrix.of WEntry) i j).coeff d).coeff n +
        (∑ l : K, ∑ qd ∈ (finite_add_eq_of_energy hp hfin d).toFinset,
          ∑ pm ∈ Finset.antidiagonal n,
            if h1 : qd.1 + qd.2 = d ∧ pm.1 + pm.2 = n then
              (if hne : (qd.2, pm.2) = (0, 0) then 0 else
                ((-1 : ℤˣ) ^ koszulExponent p pm.1 pm.2) •
                  ((F (qd.1, pm.1) i l) * ((V l j).coeff qd.2).coeff pm.2))
            else 0)
        = (((1 : Matrix K K 𝒮(p, e, A)) i j).coeff d).coeff n := by
      rw [hW0, hF (d, n)]
      simp only [Matrix.of_apply, dif_pos hn, sub_add_cancel]
      by_cases h00 : d = 0 ∧ n = 0
      · rcases h00 with ⟨rfl, rfl⟩
        rw [if_pos ⟨rfl, rfl⟩]
        by_cases hij : i = j
        · subst hij
          rw [if_pos rfl, Matrix.one_apply_eq, NovikovSeries.coeff_one, ite_eq_left rfl,
            SuperMvPowerSeries.coeff_one, ite_eq_left rfl]
        · rw [if_neg hij, Matrix.one_apply_ne hij, NovikovSeries.coeff_zero,
          SuperMvPowerSeries.coeff_zero]
      · rw [if_neg h00]
        by_cases hij : i = j
        · subst hij
          rw [Matrix.one_apply_eq]
          by_cases hd : d = 0
          · subst hd
            have hn0 : n ≠ 0 := fun h => h00 ⟨rfl, h⟩
            rw [NovikovSeries.coeff_one, ite_eq_left rfl, SuperMvPowerSeries.coeff_one,
              if_neg hn0]
          · rw [NovikovSeries.coeff_one, if_neg hd, SuperMvPowerSeries.coeff_zero]
        · rw [Matrix.one_apply_ne hij, NovikovSeries.coeff_zero, SuperMvPowerSeries.coeff_zero]
    exact hfin2
  · have hLHS : (((Matrix.of WEntry * T) i j).coeff d).coeff n = 0 :=
      SuperMvPowerSeries.coeff_eq_zero_of_not_oddSquarefree _ hn
    have hRHS : (((1 : Matrix K K 𝒮(p, e, A)) i j).coeff d).coeff n = 0 :=
      SuperMvPowerSeries.coeff_eq_zero_of_not_oddSquarefree _ hn
    rw [hLHS, hRHS]

/-- A square matrix over the super Novikov series whose "origin" image (the constant terms
at Novikov class zero and bulk monomial zero) is the identity matrix is a unit. -/
theorem originUnitMatrix_isUnit
    {D K A : Type} [AddCommMonoid D] [LinearOrder K] {inst : DecidableEq K} [Fintype K]
    [CommRing A]
    (p : K → ZMod 2) (e : D →+ ℝ)
    (hp : ∀ d, d ≠ 0 → 0 < e d)
    (hfin : ∀ C : ℝ, {d | e d < C}.Finite)
    (T : Matrix K K 𝒮(p, e, A)) :
    let origin (a : 𝒮(p, e, A)) : 𝒮(p, e, A) :=
      NovikovSeries.single 0 (SuperMvPowerSeries.C p (AlgHom.id A A) ((a.coeff 0).coeff 0))
    T.map origin = 1 → IsUnit T := by
  obtain rfl : inst = LinearOrder.toDecidableEq := Subsingleton.elim _ _
  classical
  intro origin hT
  have ht0_of : ∀ (M : Matrix K K 𝒮(p, e, A)), M.map origin = 1 →
      ∀ i j, ((M i j).coeff 0).coeff 0 = if i = j then 1 else 0 := by
    intro M hM i j
    have h2 := congrFun (congrFun hM i) j
    rw [Matrix.map_apply, Matrix.one_apply] at h2
    have h3 : ((origin (M i j)).coeff 0).coeff 0 = ((M i j).coeff 0).coeff 0 := by
      show ((NovikovSeries.single 0
        (SuperMvPowerSeries.C p (AlgHom.id A A) (((M i j).coeff 0).coeff 0))).coeff 0).coeff 0 =
        ((M i j).coeff 0).coeff 0
      rw [NovikovSeries.coeff_single_same, SuperMvPowerSeries.coeff_zero_C]
    rw [h2] at h3
    by_cases hij : i = j
    · rw [if_pos hij, NovikovSeries.coeff_one, ite_eq_left rfl, SuperMvPowerSeries.coeff_one,
        ite_eq_left rfl] at h3
      rw [if_pos hij]
      exact h3.symm
    · rw [if_neg hij, NovikovSeries.coeff_zero, SuperMvPowerSeries.coeff_zero] at h3
      rw [if_neg hij]
      exact h3.symm
  have ht0 : ∀ i j, ((T i j).coeff 0).coeff 0 = if i = j then 1 else 0 := ht0_of T hT
  obtain ⟨W, hW⟩ := originUnitRightInv p e hp hfin T ht0
  obtain ⟨W₂, hW₂⟩ := originUnitLeftInv p e hp hfin T ht0
  have hLW : W₂ = W := by
    calc W₂ = W₂ * 1 := (mul_one _).symm
      _ = W₂ * (T * W) := by rw [hW]
      _ = (W₂ * T) * W := by rw [← mul_assoc]
      _ = 1 * W := by rw [hW₂]
      _ = W := one_mul W
  exact ⟨⟨T, W, hW, hLW ▸ hW₂⟩, rfl⟩
end HodgeAtoms
