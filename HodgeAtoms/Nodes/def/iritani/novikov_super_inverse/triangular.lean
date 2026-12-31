module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.operator

public section

namespace HodgeAtoms

open TauCeti

set_option quotPrecheck false

variable {L D K : Type} [CommRing L] [AddCommMonoid D] [LinearOrder K]

local notation "𝓡[" p "," e "," L' "," D' "]" =>
  NovikovSeries (SuperMvPowerSeries p (AlgHom.id L' L')) D' e

local notation "mon[" V "," J "]" =>
  (List.map (fun i => V i ^ (J : K →₀ ℕ) i) ((J : K →₀ ℕ).support.sort)).prod

local notation "e[" p "," L' "," t "]" =>
  NovikovSeries.single (Prod.fst t) (SuperMvPowerSeries.monomial p (AlgHom.id L' L') (Prod.snd t) 1)

/-- Substituting the variables themselves gives back the monomials. -/
theorem novikovSuper_monomial_X {par : K → ZMod 2} {energy : D →+ ℝ} (t : D × (K →₀ ℕ)) :
    (NovikovSeries.single t.1 1 * mon[fun a => NovikovSeries.single (0 : D)
      (SuperMvPowerSeries.X par (AlgHom.id L L) a), t.2] : 𝓡[par, energy, L, D]) =
      e[par, L, t] := by
  have h (l : List K) : (List.map (fun i => (NovikovSeries.single (0 : D)
      (SuperMvPowerSeries.X par (AlgHom.id L L) i) : 𝓡[par, energy, L, D]) ^ t.2 i) l).prod =
      NovikovSeries.single 0
        (List.map (fun i => SuperMvPowerSeries.X par (AlgHom.id L L) i ^ t.2 i) l).prod := by
    induction l with
    | nil => rfl
    | cons a l ih => rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons,
        NovikovSeries.single_pow, smul_zero, NovikovSeries.single_mul_single, add_zero]
  rw [h, sortedProd_X, NovikovSeries.single_mul_single, add_zero, one_mul]

/-- At the class zero a product of series is the product of the coefficients at zero. -/
theorem novikovSuper_coeff_zero_mul {par : K → ZMod 2} {energy : D →+ ℝ}
    (hpos : ∀ β, β ≠ 0 → 0 < energy β) (x y : 𝓡[par, energy, L, D]) :
    (x * y).coeff 0 = x.coeff 0 * y.coeff 0 := by
  have h0 (β : D) : 0 ≤ energy β := by
    rcases eq_or_ne β 0 with rfl | h
    · rw [map_zero]
    · exact (hpos β h).le
  rw [NovikovSeries.coeff_mul_eq_sum (s := {(0, 0)})
    (fun p hp => by rw [Finset.mem_singleton.mp hp, add_zero]) fun u v huv _ _ => ?_,
    Finset.sum_singleton]
  have h : energy u + energy v = 0 := by rw [← map_add, huv, map_zero]
  have hu := h0 u
  have hv := h0 v
  have hu0 : u = 0 := by
    by_contra hc
    linarith [hpos u hc]
  have hv0 : v = 0 := by
    by_contra hc
    linarith [hpos v hc]
  rw [hu0, hv0, Finset.mem_singleton]

/-- Two families of series with vanishing constant coefficient and the same linear coefficients
at the class zero have products with the same lowest-order coefficients. -/
theorem novikovSuper_listProd_congr {par : K → ZMod 2} {energy : D →+ ℝ}
    (hpos : ∀ β, β ≠ 0 → 0 < energy β) {T T' : K → 𝓡[par, energy, L, D]}
    (hT : ∀ a, ((T a).coeff 0).coeff 0 = 0) (hT' : ∀ a, ((T' a).coeff 0).coeff 0 = 0)
    (h : ∀ a b, ((T a).coeff 0).coeff (Finsupp.single b 1) =
      ((T' a).coeff 0).coeff (Finsupp.single b 1)) (l : List K) :
    ∀ n : K →₀ ℕ, n.degree ≤ l.length →
      (((l.map T).prod).coeff 0).coeff n = (((l.map T').prod).coeff 0).coeff n := by
  have hlen (S : K → 𝓡[par, energy, L, D]) (hS : ∀ a, ((S a).coeff 0).coeff 0 = 0)
      (m : List K) (n : K →₀ ℕ) (hn : n.degree < m.length) :
      (((m.map S).prod).coeff 0).coeff n = 0 := by
    by_contra hne
    have h1 := novikovSuper_length_le hpos S hS (ε := 1) (C := 0) one_pos
      (fun β hβ hle => absurd (hpos β hβ) hle.not_gt) m 0 n (by rw [map_zero]) hne
    rw [map_zero, mul_one, one_mul, zero_add] at h1
    exact absurd (Nat.cast_le.mp h1) hn.not_ge
  induction l with
  | nil => exact fun n _ => rfl
  | cons a l ih =>
    intro n hn
    by_cases ho : OddSquarefree par n
    · rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons,
        novikovSuper_coeff_zero_mul hpos, novikovSuper_coeff_zero_mul hpos, superCoeff_mul _ _ ho,
        superCoeff_mul _ _ ho]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hd : p.1.degree + p.2.degree = n.degree := by
        rw [← map_add, Finset.mem_antidiagonal.mp hp]
      rw [List.length_cons] at hn
      congr 1
      rcases Nat.lt_trichotomy p.1.degree 1 with h1 | h1 | h1
      · have h2 : p.1 = 0 := (Finsupp.degree_eq_zero_iff _).mp (by omega)
        rw [h2, hT, hT', zero_mul, zero_mul]
      · obtain ⟨b, hb⟩ : ∃ b, p.1 = Finsupp.single b 1 := by
          have h2 : p.1 ≠ 0 := fun h3 => by rw [h3, map_zero] at h1; omega
          obtain ⟨b, hb⟩ := Finsupp.support_nonempty_iff.mpr h2
          have hb1 : 1 ≤ p.1 b := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hb)
          have h3 : Finsupp.single b 1 ≤ p.1 := Finsupp.single_le_iff.mpr hb1
          obtain ⟨c, hc⟩ := exists_add_of_le h3
          have h4 : c = 0 := by
            refine (Finsupp.degree_eq_zero_iff _).mp ?_
            have h5 := congrArg Finsupp.degree hc
            rw [map_add, Finsupp.degree_single] at h5
            omega
          exact ⟨b, by rw [hc, h4, add_zero]⟩
        rw [hb, h, ih p.2 (by omega)]
      · rw [hlen T hT l p.2 (by omega), hlen T' hT' l p.2 (by omega), mul_zero, mul_zero]
    · rw [SuperMvPowerSeries.coeff_eq_zero_of_not_oddSquarefree _ ho,
        SuperMvPowerSeries.coeff_eq_zero_of_not_oddSquarefree _ ho]

/-- **Substitution is triangular.** If the substituted series are the variables plus terms of
higher order, then a substituted monomial agrees with the monomial itself except at
coefficients of larger energy, or at the same class and larger degree. -/
theorem novikovSuper_monomial_coeff_eq {par : K → ZMod 2} {energy : D →+ ℝ}
    (hpos : ∀ β, β ≠ 0 → 0 < energy β) {T : K → 𝓡[par, energy, L, D]}
    (hT : ∀ a, ((T a).coeff 0).coeff 0 = 0)
    (hT1 : ∀ a b, ((T a).coeff 0).coeff (Finsupp.single b 1) = if a = b then 1 else 0)
    (t : D × (K →₀ ℕ)) (d : D) (n : K →₀ ℕ)
    (h : ¬(energy t.1 < energy d ∨ (t.1 = d ∧ t.2.degree < n.degree))) :
    ((NovikovSeries.single t.1 1 * mon[T, t.2]).coeff d).coeff n =
      ((e[par, L, t] : 𝓡[par, energy, L, D]).coeff d).coeff n := by
  classical
  rw [← novikovSuper_monomial_X t]
  push Not at h
  have h0 (β : D) : 0 ≤ energy β := by
    rcases eq_or_ne β 0 with rfl | h
    · rw [map_zero]
    · exact (hpos β h).le
  have hzero {v : D} (hv : t.1 + v = d) : v = 0 := by
    by_contra hc
    have h1 : energy t.1 + energy v = energy d := by rw [← map_add, hv]
    linarith [hpos v hc, h.1]
  have hsingle (y : 𝓡[par, energy, L, D]) : (NovikovSeries.single t.1 1 * y).coeff d =
      if t.1 = d then y.coeff 0 else 0 := by
    split_ifs with hd
    · subst hd
      rw [NovikovSeries.coeff_mul_eq_sum (s := {(t.1, 0)})
        (fun p hp => by rw [Finset.mem_singleton.mp hp, add_zero]) fun u v huv hu _ => ?_,
        Finset.sum_singleton, NovikovSeries.coeff_single_same, one_mul]
      have hu : u = t.1 := by_contra fun hc => hu (NovikovSeries.coeff_single_of_ne hc 1)
      subst hu
      rw [hzero huv, Finset.mem_singleton]
    · by_contra hc
      obtain ⟨u, v, huv, hu, -⟩ := NovikovSeries.exists_add_eq_of_coeff_mul_ne_zero hc
      have hu : u = t.1 := by_contra fun hc => hu (NovikovSeries.coeff_single_of_ne hc 1)
      subst hu
      exact hd (by rw [hzero huv, add_zero] at huv; exact huv)
  rw [hsingle, hsingle]
  split_ifs with hd
  · obtain ⟨l, hl, hprod⟩ := exists_list_sortedProd t.2
    rw [hprod T, hprod]
    refine novikovSuper_listProd_congr hpos hT (fun a => ?_) (fun a b => ?_) l n ?_
    · rw [NovikovSeries.coeff_single_same, SuperMvPowerSeries.coeff_X_ne]
      exact fun h1 => one_ne_zero (Finsupp.single_eq_zero.mp h1.symm)
    · rw [hT1, NovikovSeries.coeff_single_same]
      split_ifs with hab
      · rw [hab, SuperMvPowerSeries.coeff_X_same]
      · rw [SuperMvPowerSeries.coeff_X_ne]
        exact fun h1 => hab (Finsupp.single_left_injective one_ne_zero h1).symm
    · rw [hl]
      exact h.2 hd
  · rfl

/-- The relation "smaller energy, or the same class and smaller degree" is well founded. -/
theorem novikovSuper_wellFounded {energy : D →+ ℝ} (hfin : ∀ C : ℝ, {d | energy d < C}.Finite) :
    WellFounded fun t i : D × (K →₀ ℕ) =>
      energy t.1 < energy i.1 ∨ (t.1 = i.1 ∧ t.2.degree < i.2.degree) := by
  refine Subrelation.wf (r := InvImage (Prod.Lex (· < ·) (· < ·))
    fun t : D × (K →₀ ℕ) => ({d | energy d < energy t.1}.ncard, t.2.degree)) (fun {t i} h => ?_)
    (InvImage.wf _ (WellFounded.prod_lex wellFounded_lt wellFounded_lt))
  rcases h with h | ⟨h1, h2⟩
  · refine Prod.Lex.left _ _ (Set.ncard_lt_ncard ⟨fun d hd => lt_trans hd h, fun hc => ?_⟩
      (hfin _))
    exact lt_irrefl (energy t.1) (hc h)
  · show Prod.Lex _ _ (_, _) (_, _)
    rw [h1]
    exact Prod.Lex.right _ h2

/-- **The triangular form of substitution.** Each coefficient of the substituted series is the
same coefficient of the argument plus a finite combination of coefficients that come earlier. -/
theorem novikovSuperSubstitution_triangular [Finite K] {par : K → ZMod 2} {energy : D →+ ℝ}
    (hpos : ∀ β, β ≠ 0 → 0 < energy β) (hfin : ∀ C : ℝ, {d | energy d < C}.Finite)
    {T : K → 𝓡[par, energy, L, D]} (hT : ∀ a, ((T a).coeff 0).coeff 0 = 0)
    (hT1 : ∀ a b, ((T a).coeff 0).coeff (Finsupp.single b 1) = if a = b then 1 else 0)
    (i : D × (K →₀ ℕ)) (hi : OddSquarefree par i.2) :
    ∃ s : Finset (D × (K →₀ ℕ)),
      (∀ t ∈ s, energy t.1 < energy i.1 ∨ (t.1 = i.1 ∧ t.2.degree < i.2.degree)) ∧
      ∀ f out, NovikovSuperSubstitution par energy T f out →
        (out.coeff i.1).coeff i.2 = (f.coeff i.1).coeff i.2 +
          ∑ t ∈ s, (f.coeff t.1).coeff t.2 *
            ((NovikovSeries.single t.1 1 * mon[T, t.2]).coeff i.1).coeff i.2 := by
  classical
  let N := (novikovSuper_monomials_finite hpos hfin T hT i.1 i.2).toFinset
  refine ⟨N.filter fun t => energy t.1 < energy i.1 ∨ (t.1 = i.1 ∧ t.2.degree < i.2.degree),
    fun t ht => (Finset.mem_filter.mp ht).2, fun f out h => ?_⟩
  have hirr : ¬(energy i.1 < energy i.1 ∨ (i.1 = i.1 ∧ i.2.degree < i.2.degree)) := by
    rintro (h | ⟨-, h⟩) <;> exact lt_irrefl _ h
  rw [novikovSuperSubstitution_coeff_eq_sum h i.1 i.2 (insert i N) fun t ht =>
    Finset.mem_insert_of_mem ((Set.Finite.mem_toFinset _).mpr ht),
    ← Finset.sum_filter_add_sum_filter_not _
      fun t => energy t.1 < energy i.1 ∨ (t.1 = i.1 ∧ t.2.degree < i.2.degree),
    Finset.filter_insert, ite_eq_right hirr, add_comm]
  congr 1
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _, hirr⟩)]
  · rw [novikovSuper_monomial_coeff_eq hpos hT hT1 i i.1 i.2 hirr,
      NovikovSeries.coeff_single_same, SuperMvPowerSeries.coeff_monomial_same hi, mul_one]
  · intro t ht hti
    rw [novikovSuper_monomial_coeff_eq hpos hT hT1 t i.1 i.2 (Finset.mem_filter.mp ht).2]
    by_contra h0
    obtain ⟨h1, h2, -⟩ := novikovSuper_coeff_single_ne_zero (right_ne_zero_of_mul h0)
    exact hti (Prod.ext h1.symm h2.symm)

/-- A triangular substitution is injective. -/
theorem novikovSuperSubstitution_injective [Finite K] {par : K → ZMod 2} {energy : D →+ ℝ}
    (hpos : ∀ β, β ≠ 0 → 0 < energy β) (hfin : ∀ C : ℝ, {d | energy d < C}.Finite)
    {T : K → 𝓡[par, energy, L, D]} (hT : ∀ a, ((T a).coeff 0).coeff 0 = 0)
    (hT1 : ∀ a b, ((T a).coeff 0).coeff (Finsupp.single b 1) = if a = b then 1 else 0)
    {f f' out : 𝓡[par, energy, L, D]} (h : NovikovSuperSubstitution par energy T f out)
    (h' : NovikovSuperSubstitution par energy T f' out) : f = f' := by
  have key (i : D × (K →₀ ℕ)) : (f.coeff i.1).coeff i.2 = (f'.coeff i.1).coeff i.2 := by
    induction i using (novikovSuper_wellFounded (K := K) hfin).induction with
    | _ i ih =>
      by_cases hi : OddSquarefree par i.2
      · obtain ⟨s, hs, hf⟩ := novikovSuperSubstitution_triangular hpos hfin hT hT1 i hi
        have h1 := (hf f out h).symm.trans (hf f' out h')
        rw [Finset.sum_congr rfl fun t ht => by rw [ih t (hs t ht)]] at h1
        exact add_right_cancel h1
      · rw [SuperMvPowerSeries.coeff_eq_zero_of_not_oddSquarefree _ hi,
          SuperMvPowerSeries.coeff_eq_zero_of_not_oddSquarefree _ hi]
  exact NovikovSeries.ext fun d => SuperMvPowerSeries.ext (funext fun n => key (d, n))

/-- A triangular substitution is surjective. -/
theorem novikovSuperSubstitution_surjective [Finite K] {par : K → ZMod 2} {energy : D →+ ℝ}
    (hpos : ∀ β, β ≠ 0 → 0 < energy β) (hfin : ∀ C : ℝ, {d | energy d < C}.Finite)
    {T : K → 𝓡[par, energy, L, D]} (hT : ∀ a, ((T a).coeff 0).coeff 0 = 0)
    (hT1 : ∀ a b, ((T a).coeff 0).coeff (Finsupp.single b 1) = if a = b then 1 else 0)
    (g : 𝓡[par, energy, L, D]) : ∃ f, NovikovSuperSubstitution par energy T f g := by
  classical
  choose s hs hf using novikovSuperSubstitution_triangular hpos hfin hT hT1
  let F : D × (K →₀ ℕ) → L := (novikovSuper_wellFounded (K := K) hfin).fix fun i rec =>
    if hi : OddSquarefree par i.2 then (g.coeff i.1).coeff i.2 -
      ∑ t ∈ (s i hi).attach, rec t.1 (hs i hi t.1 t.2) *
        ((NovikovSeries.single t.1.1 1 * mon[T, t.1.2]).coeff i.1).coeff i.2
    else 0
  have hF (i : D × (K →₀ ℕ)) : F i = if hi : OddSquarefree par i.2 then (g.coeff i.1).coeff i.2 -
      ∑ t ∈ (s i hi).attach, F t.1 *
        ((NovikovSeries.single t.1.1 1 * mon[T, t.1.2]).coeff i.1).coeff i.2
    else 0 := WellFounded.fix_eq _ _ i
  let f : 𝓡[par, energy, L, D] :=
    { coeff := fun d => { coeff := fun n => F (d, n)
                          coeff_eq_zero_of_not_oddSquarefree := fun {n} hn =>
                            (hF (d, n)).trans (dif_neg hn) }
      finite_lt := fun C => (hfin C).subset fun _ h => h.2 }
  obtain ⟨out, hout⟩ := novikovSuperSubstitution_exists hpos hfin T hT f
  have h : out = g := by
    refine NovikovSeries.ext fun d => SuperMvPowerSeries.ext_of_oddSquarefree fun n hn => ?_
    refine (hf (d, n) hn f out hout).trans ?_
    have h1 : (f.coeff d).coeff n = (g.coeff d).coeff n -
        ∑ t ∈ s (d, n) hn, (f.coeff t.1).coeff t.2 *
          ((NovikovSeries.single t.1 1 * mon[T, t.2]).coeff d).coeff n := by
      refine ((hF (d, n)).trans (dif_pos hn)).trans (congrArg _ ?_)
      exact Finset.sum_attach (s (d, n) hn) fun t => F t *
        ((NovikovSeries.single t.1 1 * mon[T, t.2]).coeff d).coeff n
    exact (congrArg (· + _) h1).trans (sub_add_cancel _ _)
  exact ⟨f, h ▸ hout⟩

end HodgeAtoms
