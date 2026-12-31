module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.triangular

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

/-- Substitution of homogeneous series into a homogeneous series is homogeneous. -/
theorem novikovSuperSubstitution_homogeneous [Finite K] {Γ : Type} [AddCommGroup Γ]
    {G : Γ → AddSubgroup L} {par : K → ZMod 2} {energy : D →+ ℝ}
    (hpos : ∀ β, β ≠ 0 → 0 < energy β) (hfin : ∀ C : ℝ, {d | energy d < C}.Finite)
    (hG : ∀ i j a b, a ∈ G i → b ∈ G j → a * b ∈ G (i + j)) (deg : D × (K →₀ ℕ) →+ Γ)
    (h1 : (1 : L) ∈ G 0) {V : K → 𝓡[par, energy, L, D]}
    (hV0 : ∀ a, ((V a).coeff 0).coeff 0 = 0)
    (hV : ∀ a d n, ((V a).coeff d).coeff n ∈ G (deg (0, Finsupp.single a 1) - deg (d, n)))
    {f out : 𝓡[par, energy, L, D]} {δ : Γ}
    (hf : ∀ d n, (f.coeff d).coeff n ∈ G (δ - deg (d, n)))
    (h : NovikovSuperSubstitution par energy V f out) (d : D) (n : K →₀ ℕ) :
    (out.coeff d).coeff n ∈ G (δ - deg (d, n)) := by
  classical
  rw [novikovSuperSubstitution_coeff_eq_sum h d n
    (novikovSuper_monomials_finite hpos hfin V hV0 d n).toFinset fun t ht =>
      (Set.Finite.mem_toFinset _).mpr ht]
  refine AddSubgroup.sum_mem _ fun t _ => ?_
  have h2 := hG _ _ _ _ (hf t.1 t.2) (novikovSuper_homogeneous_monomial hG deg h1 hV t d n)
  rwa [Prod.mk.eta, sub_add_sub_cancel] at h2

/-- If the substitution of homogeneous series that start with the variables gives a homogeneous
series, then the series substituted into was homogeneous. -/
theorem novikovSuperSubstitution_homogeneous_of_out [Finite K] {Γ : Type} [AddCommGroup Γ]
    {G : Γ → AddSubgroup L} {par : K → ZMod 2} {energy : D →+ ℝ}
    (hpos : ∀ β, β ≠ 0 → 0 < energy β) (hfin : ∀ C : ℝ, {d | energy d < C}.Finite)
    (hG : ∀ i j a b, a ∈ G i → b ∈ G j → a * b ∈ G (i + j)) (deg : D × (K →₀ ℕ) →+ Γ)
    (h1 : (1 : L) ∈ G 0) {T : K → 𝓡[par, energy, L, D]}
    (hT : ∀ a, ((T a).coeff 0).coeff 0 = 0)
    (hT1 : ∀ a b, ((T a).coeff 0).coeff (Finsupp.single b 1) = if a = b then 1 else 0)
    (hTG : ∀ a d n, ((T a).coeff d).coeff n ∈ G (deg (0, Finsupp.single a 1) - deg (d, n)))
    {f out : 𝓡[par, energy, L, D]} {δ : Γ}
    (hout : ∀ d n, (out.coeff d).coeff n ∈ G (δ - deg (d, n)))
    (h : NovikovSuperSubstitution par energy T f out) (d : D) (n : K →₀ ℕ) :
    (f.coeff d).coeff n ∈ G (δ - deg (d, n)) := by
  have key (i : D × (K →₀ ℕ)) : (f.coeff i.1).coeff i.2 ∈ G (δ - deg i) := by
    induction i using (novikovSuper_wellFounded (K := K) hfin).induction with
    | _ i ih =>
      by_cases hi : OddSquarefree par i.2
      · obtain ⟨s, hs, hf⟩ := novikovSuperSubstitution_triangular hpos hfin hT hT1 i hi
        rw [← sub_eq_of_eq_add (hf f out h)]
        refine AddSubgroup.sub_mem _ (hout i.1 i.2) (AddSubgroup.sum_mem _ fun t ht => ?_)
        have h2 := hG _ _ _ _ (ih t (hs t ht))
          (novikovSuper_homogeneous_monomial hG deg h1 hTG t i.1 i.2)
        rwa [Prod.mk.eta, sub_add_sub_cancel] at h2
      · rw [SuperMvPowerSeries.coeff_eq_zero_of_not_oddSquarefree _ hi]
        exact AddSubgroup.zero_mem _
  exact key (d, n)

/-- Coefficients supported in one parity, written as a homogeneity condition. -/
theorem novikovSuper_parity_iff {par : K → ZMod 2} {energy : D →+ ℝ}
    (x : 𝓡[par, energy, L, D]) (p : ZMod 2) :
    (∀ d n, (x.coeff d).coeff n ≠ 0 → (oddDegree par n : ZMod 2) = p) ↔
      ∀ d n, (x.coeff d).coeff n ∈ (if p - (oddDegree par n : ZMod 2) = 0 then ⊤ else ⊥ :
        AddSubgroup L) := by
  refine forall_congr' fun d => forall_congr' fun n => ?_
  by_cases h : p - (oddDegree par n : ZMod 2) = 0
  · rw [ite_eq_left h]
    exact iff_of_true (fun _ => (sub_eq_zero.mp h).symm) (AddSubgroup.mem_top _)
  · rw [ite_eq_right h, AddSubgroup.mem_bot]
    exact ⟨fun h1 => by_contra fun h2 => h (sub_eq_zero.mpr (h1 h2).symm),
      fun h1 h2 => absurd h1 h2⟩

/-- Series of the parity of the variables satisfy the relations of the variables. -/
theorem novikovSuper_relations_of_parity [Finite K] {par : K → ZMod 2} {energy : D →+ ℝ}
    (hpos : ∀ β, β ≠ 0 → 0 < energy β) (hfin : ∀ C : ℝ, {d | energy d < C}.Finite)
    (h2 : ∀ a : L, a + a = 0 → a = 0) {V : K → 𝓡[par, energy, L, D]}
    (hV : ∀ a d n, ((V a).coeff d).coeff n ≠ 0 → (oddDegree par n : ZMod 2) = par a) :
    (∀ a b, V a * V b = (if par a = 1 ∧ par b = 1 then (-1 : ℤˣ) else 1) • (V b * V a)) ∧
      ∀ a, par a = 1 → V a * V a = 0 := by
  obtain ⟨_⟩ := nonempty_fintype K
  have h (a b : K) := novikovSuper_supercommute hpos hfin (hV a) (hV b)
  refine ⟨h, fun a ha => NovikovSeries.ext fun d => SuperMvPowerSeries.ext (funext fun n => ?_)⟩
  have h3 := h a a
  rw [ite_eq_left ⟨ha, ha⟩] at h3
  have h4 := congrArg (fun x : 𝓡[par, energy, L, D] => (x.coeff d).coeff n) h3
  have h5 := h4.trans (novikovSuper_coeff_units_smul (-1) (V a * V a) d n)
  rw [Units.neg_smul, one_smul] at h5
  exact h2 _ (add_eq_zero_iff_eq_neg.mpr h5)

/-- **Inverse function theorem for Novikov super series.** Let `T` be a finite family of series
of the parity of the variables, whose part at the class zero starts with the variables. Then
there is a family `V`, with no constant term at the class zero, inverse to `T` under
substitution on both sides. -/
theorem novikovSuper_exists_inverse [Finite K] {par : K → ZMod 2} {energy : D →+ ℝ}
    (hpos : ∀ β, β ≠ 0 → 0 < energy β) (hfin : ∀ C : ℝ, {d | energy d < C}.Finite)
    (h2 : ∀ a : L, a + a = 0 → a = 0) {T : K → 𝓡[par, energy, L, D]}
    (hT : ∀ a, ((T a).coeff 0).coeff 0 = 0)
    (hT1 : ∀ a b, ((T a).coeff 0).coeff (Finsupp.single b 1) = if a = b then 1 else 0)
    (hTp : ∀ a d n, ((T a).coeff d).coeff n ≠ 0 → (oddDegree par n : ZMod 2) = par a) :
    ∃ V : K → 𝓡[par, energy, L, D],
      (∀ a, ((V a).coeff 0).coeff 0 = 0) ∧
      (∀ a d n, ((V a).coeff d).coeff n ≠ 0 → (oddDegree par n : ZMod 2) = par a) ∧
      (∀ a, NovikovSuperSubstitution par energy V (T a)
        (NovikovSeries.single 0 (SuperMvPowerSeries.X par (AlgHom.id L L) a))) ∧
      ∀ a, NovikovSuperSubstitution par energy T (V a)
        (NovikovSeries.single 0 (SuperMvPowerSeries.X par (AlgHom.id L L) a)) := by
  classical
  choose V hV using fun a => novikovSuperSubstitution_surjective hpos hfin hT hT1
    (NovikovSeries.single 0 (SuperMvPowerSeries.X par (AlgHom.id L L) a))
  have hV0 (a : K) : ((V a).coeff 0).coeff 0 = 0 := by
    obtain ⟨s, hs, hf⟩ := novikovSuperSubstitution_triangular hpos hfin hT hT1
      ((0 : D), (0 : K →₀ ℕ)) (oddSquarefree_iff.mpr fun i _ => by
        rw [Finsupp.zero_apply]; exact Nat.zero_le _)
    have h := hf _ _ (hV a)
    have hs0 : s = ∅ := Finset.eq_empty_of_forall_notMem fun t ht => by
      rcases hs t ht with h | ⟨-, h⟩
      · rcases eq_or_ne t.1 0 with h0 | h0
        · rw [h0] at h
          exact lt_irrefl _ h
        · have h3 := hpos _ h0
          rw [map_zero] at h
          exact lt_asymm h h3
      · rw [map_zero] at h
        exact Nat.not_lt_zero _ h
    rw [hs0, Finset.sum_empty, add_zero, NovikovSeries.coeff_single_same,
      SuperMvPowerSeries.coeff_X_ne] at h
    · exact h.symm
    · exact fun h1 => one_ne_zero (Finsupp.single_eq_zero.mp h1.symm)
  let G : ZMod 2 → AddSubgroup L := fun q => if q = 0 then ⊤ else ⊥
  let deg : D × (K →₀ ℕ) →+ ZMod 2 :=
    ((Nat.castAddMonoidHom (ZMod 2)).comp (oddDegree par)).comp (AddMonoidHom.snd D (K →₀ ℕ))
  have hG (i j : ZMod 2) (a b : L) (ha : a ∈ G i) (hb : b ∈ G j) : a * b ∈ G (i + j) := by
    by_cases hi : i = 0
    · by_cases hj : j = 0
      · rw [hi, hj, add_zero]
        show _ ∈ (if (0 : ZMod 2) = 0 then ⊤ else ⊥ : AddSubgroup L)
        rw [ite_eq_left rfl]
        exact AddSubgroup.mem_top _
      · have h : b = 0 := AddSubgroup.mem_bot.mp ((ite_eq_right hj).subst (motive := (b ∈ ·)) hb)
        rw [h, mul_zero]
        exact AddSubgroup.zero_mem _
    · have h : a = 0 := AddSubgroup.mem_bot.mp ((ite_eq_right hi).subst (motive := (a ∈ ·)) ha)
      rw [h, zero_mul]
      exact AddSubgroup.zero_mem _
  have h1 : (1 : L) ∈ G 0 := by
    show _ ∈ (if (0 : ZMod 2) = 0 then ⊤ else ⊥ : AddSubgroup L)
    rw [ite_eq_left rfl]
    exact AddSubgroup.mem_top _
  have hdeg (a : K) : deg (0, Finsupp.single a 1) = par a := by
    show ((oddDegree par (Finsupp.single a 1) : ℕ) : ZMod 2) = par a
    rw [oddDegree_single]
    have h2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    rcases h2 (par a) with h | h <;> simp [h]
  have hTG (a : K) (d : D) (n : K →₀ ℕ) :
      ((T a).coeff d).coeff n ∈ G (deg (0, Finsupp.single a 1) - deg (d, n)) := by
    rw [hdeg]
    exact (novikovSuper_parity_iff (T a) (par a)).mp (hTp a) d n
  have hX (a : K) : (NovikovSeries.single 0 (SuperMvPowerSeries.X par (AlgHom.id L L) a) :
      𝓡[par, energy, L, D]) = e[par, L, ((0 : D), Finsupp.single a 1)] := by
    rw [SuperMvPowerSeries.X_def]
  have hVp (a : K) (d : D) (n : K →₀ ℕ) : ((V a).coeff d).coeff n ≠ 0 →
      (oddDegree par n : ZMod 2) = par a := by
    refine (novikovSuper_parity_iff (V a) (par a)).mpr (fun d n => ?_) d n
    have h := novikovSuperSubstitution_homogeneous_of_out hpos hfin hG deg h1 hT hT1 hTG
      (δ := par a) (fun d n => ?_) (hV a) d n
    · exact h
    · rw [hX, ← hdeg]
      exact novikovSuper_homogeneous_single deg h1 0 (Finsupp.single a 1) d n
  obtain ⟨hTs, hTq⟩ := novikovSuper_relations_of_parity hpos hfin h2 hTp
  obtain ⟨hVs, hVq⟩ := novikovSuper_relations_of_parity hpos hfin h2 hVp
  obtain ⟨σ, hσ, hσl, hσe, hσd⟩ := novikovSuperSubstitution_ringHom hpos hfin T hT hTs hTq
  obtain ⟨τ, hτ, hτl, hτe, hτd⟩ := novikovSuperSubstitution_ringHom hpos hfin V hV0 hVs hVq
  have hunique {f out out' : 𝓡[par, energy, L, D]} (h : NovikovSuperSubstitution par energy T f out)
      (h' : NovikovSuperSubstitution par energy T f out') : out = out' :=
    NovikovSeries.ext fun d => SuperMvPowerSeries.ext (funext fun n => by
      have hs (t : D × (K →₀ ℕ))
          (ht : ((NovikovSeries.single t.1 1 * mon[T, t.2]).coeff d).coeff n ≠ 0) :
          t ∈ (novikovSuper_monomials_finite hpos hfin T hT d n).toFinset :=
        (Set.Finite.mem_toFinset _).mpr ht
      rw [novikovSuperSubstitution_coeff_eq_sum h d n _ hs,
        novikovSuperSubstitution_coeff_eq_sum h' d n _ hs])
  have hσV (a : K) : σ (V a) = NovikovSeries.single 0
      (SuperMvPowerSeries.X par (AlgHom.id L L) a) := hunique (hσ (V a)) (hV a)
  let Φ : 𝓡[par, energy, L, D] →ₗ[L] 𝓡[par, energy, L, D] :=
    { toFun := fun f => σ (τ f)
      map_add' := fun f g => by rw [map_add, map_add]
      map_smul' := fun c f => by rw [hτl, hσl, RingHom.id_apply] }
  have hΦ : Φ = LinearMap.id := by
    refine novikovSuper_linearMap_ext (fun d n => ?_) (fun d n => ⟨{(d, n)}, fun f f' h =>
      h (d, n) (Finset.mem_singleton_self _)⟩) fun t => ?_
    · obtain ⟨s, hs⟩ := hσd d n
      choose r hr using hτd
      exact ⟨s.biUnion fun t => r t.1 t.2, fun f f' h => hs _ _ fun t ht =>
        hr t.1 t.2 f f' fun u hu => h u (Finset.mem_biUnion.mpr ⟨t, ht, hu⟩)⟩
    · show σ (τ e[par, L, t]) = e[par, L, t]
      rw [hτe, map_mul, map_list_prod, List.map_map, ← novikovSuper_monomial_X t]
      congr 1
      · have h := hσe (t.1, 0)
        rw [Finsupp.support_zero, Finset.sort_empty, List.map_nil, List.prod_nil, mul_one] at h
        exact h
      · refine congrArg List.prod (List.map_congr_left fun i _ => ?_)
        show σ (V i ^ t.2 i) = _
        rw [map_pow, hσV]
  have hσX (a : K) : σ (NovikovSeries.single 0
      (SuperMvPowerSeries.X par (AlgHom.id L L) a)) = T a := by
    have h := hσe ((0 : D), Finsupp.single a 1)
    rw [← hX] at h
    refine h.trans ?_
    have h3 : (NovikovSeries.single (0 : D) (1 : SuperMvPowerSeries par (AlgHom.id L L)) :
      𝓡[par, energy, L, D]) = 1 := rfl
    rw [h3, one_mul, Finsupp.support_single_ne_zero _ one_ne_zero, Finset.sort_singleton,
      List.map_singleton, List.prod_singleton, Finsupp.single_eq_same, pow_one]
  refine ⟨V, hV0, hVp, fun a => ?_, hV⟩
  have h : τ (T a) = NovikovSeries.single 0 (SuperMvPowerSeries.X par (AlgHom.id L L) a) := by
    refine novikovSuperSubstitution_injective hpos hfin hT hT1 (hσ _) ?_
    have h3 : σ (τ (T a)) = T a := LinearMap.congr_fun hΦ (T a)
    rw [h3, ← hσX a]
    exact hσ _
  exact h ▸ hτ (T a)

end HodgeAtoms
