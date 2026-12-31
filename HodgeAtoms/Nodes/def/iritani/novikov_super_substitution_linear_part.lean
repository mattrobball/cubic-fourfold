module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.novikov_super_substitution.api
public import Mathlib.Data.Finsupp.Antidiagonal
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Analysis.Complex.Basic

public noncomputable section

namespace HodgeAtoms

open TauCeti

variable {L D K : Type} [CommRing L] [LinearOrder K] [Fintype K] [AddCommMonoid D]

/-- A product of substituted variables in the Novikov series ring of a super power series ring
has bulk monomial degree at least the number of factors, when every substituted variable has zero
constant coefficient at curve class zero. -/
private theorem degree_le_length_of_prod_coeff_ne_zero
    (parity : K → ZMod 2) (energy : D →+ ℝ)
    (hpos : ∀ β : D, β ≠ 0 → 0 < energy β)
    (V : K → TauCeti.NovikovSeries (TauCeti.SuperMvPowerSeries parity (AlgHom.id L L)) D energy)
    (hV0 : ∀ i : K, ((V i).coeff 0).coeff 0 = 0) :
    ∀ (l : List K) (n : K →₀ ℕ), TauCeti.OddSquarefree parity n →
      ((((l.map V).prod : TauCeti.NovikovSeries
          (TauCeti.SuperMvPowerSeries parity (AlgHom.id L L)) D energy).coeff 0).coeff n) ≠ 0 →
      l.length ≤ Finsupp.degree n := by
  classical
  intro l
  induction l with
  | nil =>
      intro n _ hn
      have h1 : ((1 : TauCeti.NovikovSeries
          (TauCeti.SuperMvPowerSeries parity (AlgHom.id L L)) D energy).coeff 0) =
          (1 : TauCeti.SuperMvPowerSeries parity (AlgHom.id L L)) := by
        rw [TauCeti.NovikovSeries.one_def, TauCeti.NovikovSeries.coeff_single_same]
      rw [List.map_nil, List.prod_nil, h1, TauCeti.SuperMvPowerSeries.coeff_one] at hn
      have hn0 : n = 0 := by
        by_contra h
        exact hn (if_neg h)
      rw [hn0]
      simp
  | cons a l ih =>
      intro n hnOS hn
      simp only [List.map_cons, List.prod_cons] at hn
      have hne : (V a * (l.map V).prod).coeff 0 ≠ 0 := by
        intro hzero
        exact hn (by rw [hzero]; simp)
      obtain ⟨β1, β2, hsum, h1, h2⟩ :=
        TauCeti.NovikovSeries.exists_add_eq_of_coeff_mul_ne_zero hne
      have henergy_nonneg : ∀ β : D, 0 ≤ energy β := by
        intro β
        rcases eq_or_ne β 0 with h | h
        · simp [h]
        · exact (hpos β h).le
      have hβ1 : β1 = 0 := by
        rcases eq_or_ne β1 0 with h | h
        · exact h
        · exfalso
          have hpp := hpos β1 h
          have h0 : energy β1 + energy β2 = 0 := by rw [← map_add, hsum, map_zero]
          linarith [henergy_nonneg β2]
      have hβ2 : β2 = 0 := by
        rw [hβ1, zero_add] at hsum
        exact hsum
      subst hβ1
      subst hβ2
      have hpair : (V a * (l.map V).prod).coeff 0 =
          (V a).coeff 0 * ((l.map V).prod).coeff 0 := by
        rw [TauCeti.NovikovSeries.coeff_mul]
        refine Finset.sum_eq_single (0, 0) ?_ ?_
        · intro p hp hne
          rw [Set.Finite.mem_toFinset] at hp
          obtain ⟨hp1, hp2, hp3⟩ := hp
          exfalso
          apply hne
          have hE : energy p.1 + energy p.2 = 0 := by rw [← map_add, hp1, map_zero]
          have hp10 : p.1 = 0 := by
            rcases eq_or_ne p.1 0 with h | h
            · exact h
            · have hpp := hpos p.1 h
              linarith [henergy_nonneg p.2]
          have hp20 : p.2 = 0 := by
            rw [hp10, zero_add] at hp1
            exact hp1
          exact Prod.ext hp10 hp20
        · intro hmem
          by_contra hc
          apply hmem
          rw [Set.Finite.mem_toFinset]
          exact ⟨zero_add 0, left_ne_zero_of_mul hc, right_ne_zero_of_mul hc⟩
      rw [hpair] at hn
      rw [TauCeti.SuperMvPowerSeries.coeff_mul _ _ hnOS] at hn
      obtain ⟨p, hp, hpne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
      rw [Finset.mem_antidiagonal] at hp
      have hOSp2 : TauCeti.OddSquarefree parity p.2 := by
        rw [TauCeti.oddSquarefree_iff] at hnOS ⊢
        intro γ hγ
        have h1 : p.2 γ ≤ (p.1 + p.2) γ := by
          rw [Finsupp.add_apply]
          exact Nat.le_add_left _ _
        rw [hp] at h1
        exact h1.trans (hnOS γ hγ)
      have hw : ((V a).coeff 0).coeff p.1 *
          ((AlgHom.id L L) ^ (TauCeti.oddDegree parity p.1))
            ((((l.map V).prod).coeff 0).coeff p.2) ≠ 0 := by
        intro h0
        exact hpne (by rw [h0, smul_zero])
      have hpx : ((V a).coeff 0).coeff p.1 ≠ 0 := left_ne_zero_of_mul hw
      have hpy : (((l.map V).prod).coeff 0).coeff p.2 ≠ 0 := by
        intro hy
        apply hw
        rw [hy, map_zero, mul_zero]
      have hp1ne : p.1 ≠ 0 := by
        intro h0
        exact hpx (by rw [h0]; exact hV0 a)
      have hp1pos : 0 < Finsupp.degree p.1 := by
        rw [pos_iff_ne_zero, Ne, Finsupp.degree_eq_zero_iff]
        exact hp1ne
      have hp2 := ih p.2 hOSp2 hpy
      calc (a :: l).length = l.length + 1 := rfl
        _ ≤ Finsupp.degree p.2 + Finsupp.degree p.1 := by omega
        _ = Finsupp.degree p.1 + Finsupp.degree p.2 := by rw [add_comm]
        _ = Finsupp.degree (p.1 + p.2) := (map_add _ _ _).symm
        _ = Finsupp.degree n := by rw [hp]

/-- The product of powers over a list is the product of the flattened list of variables. -/
private theorem prod_map_pow_eq_prod_map_flatMap_replicate
    {parity : K → ZMod 2} {energy : D →+ ℝ}
    {V : K → TauCeti.NovikovSeries
      (TauCeti.SuperMvPowerSeries parity (AlgHom.id L L)) D energy}
    (e : K → ℕ) :
    ∀ l : List K,
      (l.map (fun i => V i ^ e i)).prod =
        ((l.flatMap (fun j => List.replicate (e j) j)).map V).prod := by
  intro l
  induction l with
  | nil => simp
  | cons a l ih =>
      rw [List.map_cons, List.prod_cons, ih, List.flatMap_cons, List.map_append,
        List.prod_append, List.map_replicate, List.prod_replicate]

/-- At curve class zero and a monomial of total degree one, an admissible substitution into the
Novikov series ring of a super power series ring, whose substituted variables have zero constant
coefficient at curve class zero, is its linear part: the coefficient is the sum over the
substituted variables of the outer linear coefficient times the substituted variable's
coefficient at that monomial. -/
theorem NovikovSuperSubstitution_linear_coeff
    (parity : K → ZMod 2) (energy : D →+ ℝ)
    (hpos : ∀ β : D, β ≠ 0 → 0 < energy β)
    (V : K → TauCeti.NovikovSeries (TauCeti.SuperMvPowerSeries parity (AlgHom.id L L)) D energy)
    (hV0 : ∀ i : K, ((V i).coeff 0).coeff 0 = 0)
    (f out : TauCeti.NovikovSeries
      (TauCeti.SuperMvPowerSeries parity (AlgHom.id L L)) D energy)
    (h : NovikovSuperSubstitution parity energy V f out)
    (m : K) :
    (out.coeff 0).coeff (Finsupp.single m 1) =
      ∑ a : K, ((f.coeff 0).coeff (Finsupp.single a 1)) *
        (((V a).coeff 0).coeff (Finsupp.single m 1)) := by
  classical
  have hOS : TauCeti.OddSquarefree parity (Finsupp.single m 1) :=
    TauCeti.oddSquarefree_single_one (par := parity) m
  have henergy_nonneg : ∀ β : D, 0 ≤ energy β := by
    intro β
    rcases eq_or_ne β 0 with h' | h'
    · simp [h']
    · exact (hpos β h').le
  have hdef := h
  rw [NovikovSuperSubstitution_def] at hdef
  obtain ⟨-, heq⟩ := hdef 0 (Finsupp.single m 1)
  set term : D × (K →₀ ℕ) → L := fun t =>
    (f.coeff t.1).coeff t.2 *
      (((TauCeti.NovikovSeries.single t.1 1) *
        (((t.2.support.sort).map fun i => V i ^ t.2 i)).prod).coeff 0).coeff
        (Finsupp.single m 1) with hterm
  have heq' : (out.coeff 0).coeff (Finsupp.single m 1) = ∑ᶠ t, term t := heq
  rw [heq']
  have hterm_zero : ∀ t : D × (K →₀ ℕ), (∀ a : K, t ≠ (0, Finsupp.single a 1)) →
      term t = 0 := by
    intro t ht
    change (f.coeff t.1).coeff t.2 *
      (((TauCeti.NovikovSeries.single t.1 1) *
        (((t.2.support.sort).map fun i => V i ^ t.2 i)).prod).coeff 0).coeff
        (Finsupp.single m 1) = 0
    have hmain : (((TauCeti.NovikovSeries.single t.1 1) *
        (((t.2.support.sort).map fun i => V i ^ t.2 i)).prod).coeff 0).coeff
        (Finsupp.single m 1) = 0 := by
      by_contra hc
      have ht1 : t.1 = 0 := by
        by_contra hne
        have hzero : ((TauCeti.NovikovSeries.single t.1 1) *
            (((t.2.support.sort).map fun i => V i ^ t.2 i)).prod).coeff 0 = 0 := by
          rw [TauCeti.NovikovSeries.coeff_mul]
          apply Finset.sum_eq_zero
          intro p hp
          rw [Set.Finite.mem_toFinset] at hp
          obtain ⟨hp1, hp2, hp3⟩ := hp
          have hpp1 : p.1 = t.1 := by
            by_contra hne'
            exact hp2 (TauCeti.NovikovSeries.coeff_single_of_ne hne' 1)
          have hE : energy p.1 + energy p.2 = 0 := by rw [← map_add, hp1, map_zero]
          rw [hpp1] at hE
          have hppos := hpos t.1 hne
          linarith [henergy_nonneg p.2]
        rw [hzero] at hc
        exact hc rfl
      rw [ht1, TauCeti.NovikovSeries.single_zero_one, one_mul] at hc
      have hdeg : t.2 = 0 ∨ ∃ a : K, t.2 = Finsupp.single a 1 := by
        have hlen := degree_le_length_of_prod_coeff_ne_zero parity energy hpos V hV0
          ((t.2.support.sort).flatMap (fun j => List.replicate (t.2 j) j))
          (Finsupp.single m 1) hOS (by
            rw [prod_map_pow_eq_prod_map_flatMap_replicate] at hc
            exact hc)
        rw [List.length_flatMap] at hlen
        simp only [List.length_replicate] at hlen
        rw [← List.sum_toFinset _ (Finset.sort_nodup _ _), Finset.sort_toFinset] at hlen
        rw [← Finsupp.degree_apply, Finsupp.degree_single] at hlen
        rcases lt_or_eq_of_le hlen with hlt | heq
        · left
          exact Finsupp.degree_eq_zero_iff _ |>.mp (by omega)
        · right
          obtain ⟨a, ha⟩ : t.2.support.Nonempty := by
            rw [Finsupp.support_nonempty_iff]
            intro h0
            rw [h0] at heq
            simp at heq
          refine ⟨a, ?_⟩
          ext b
          by_cases hb : b = a
          · subst hb
            rw [Finsupp.single_eq_same]
            have hle : t.2 b ≤ Finsupp.degree t.2 := Finsupp.le_degree b t.2
            have hposb : 0 < t.2 b := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp ha)
            omega
          · rw [Finsupp.single_eq_of_ne hb]
            by_contra hbne
            have hbmem : b ∈ t.2.support := Finsupp.mem_support_iff.mpr hbne
            have hle : t.2 a + t.2 b ≤ Finsupp.degree t.2 := by
              rw [Finsupp.degree_apply]
              calc t.2 a + t.2 b = ∑ x ∈ ({a, b} : Finset K), t.2 x := by
                    rw [Finset.sum_pair (Ne.symm hb)]
                _ ≤ ∑ x ∈ t.2.support, t.2 x :=
                    Finset.sum_le_sum_of_subset_of_nonneg
                      (by
                        intro x hx
                        rcases Finset.mem_insert.mp hx with h | h
                        · rw [h]; exact ha
                        · rw [Finset.mem_singleton.mp h]; exact hbmem)
                      (fun x _ _ => Nat.zero_le _)
            have hposa : 0 < t.2 a := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp ha)
            have hposb : 0 < t.2 b := Nat.pos_of_ne_zero hbne
            omega
      rcases hdeg with h0 | ⟨a, ha⟩
      · rw [h0] at hc
        exact hc (by simp)
      · exact ht a (Prod.ext ht1 ha)
    rw [hmain, mul_zero]

  have hsupp : Function.support term ⊆
      ↑(Finset.univ.image (fun a : K => ((0 : D), Finsupp.single a 1))) := by
    intro t ht
    rw [Function.mem_support] at ht
    by_contra hc
    exact ht (hterm_zero t (fun a he =>
      hc (Finset.mem_image.2 ⟨a, Finset.mem_univ _, he.symm⟩)))
  rw [finsum_eq_sum_of_support_subset _ hsupp]
  rw [Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro a _
    have hpr : ((Finsupp.single a 1).support.sort) = [a] := by
      rw [Finsupp.support_single a one_ne_zero, Finset.sort_singleton]
    simp only [hterm, hpr, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      Finsupp.single_eq_same, pow_one, mul_one, TauCeti.NovikovSeries.single_zero_one, one_mul]
  · intro a _ b _ hab
    have h1 : Finsupp.single a 1 = Finsupp.single b 1 := congrArg Prod.snd hab
    have h2 := congrFun (congrArg DFunLike.coe h1) a
    rw [Finsupp.single_eq_same] at h2
    by_contra hne
    rw [Finsupp.single_eq_of_ne hne] at h2
    exact Nat.one_ne_zero h2

/-- The linear parts of two mutually inverse admissible substitutions are inverse
matrices: at curve class zero, summing the outer linear coefficient against the inner
one over the intermediate variable gives the identity. -/
theorem NovikovSuperSubstitution_linear_matrix_inverse
    (parity : K → ZMod 2) (energy : D →+ ℝ)
    (hpos : ∀ β : D, β ≠ 0 → 0 < energy β)
    (T V : K → TauCeti.NovikovSeries
      (TauCeti.SuperMvPowerSeries parity (AlgHom.id L L)) D energy)
    (hV0 : ∀ i : K, ((V i).coeff 0).coeff 0 = 0)
    (hTV : ∀ a : K, NovikovSuperSubstitution parity energy V (T a)
      (TauCeti.NovikovSeries.single 0
        (TauCeti.SuperMvPowerSeries.X parity (AlgHom.id L L) a)))
    (a b : K) :
    ∑ c : K, (((T a).coeff 0).coeff (Finsupp.single c 1)) *
      (((V c).coeff 0).coeff (Finsupp.single b 1)) = if a = b then 1 else 0 := by
  classical
  have hmain := NovikovSuperSubstitution_linear_coeff parity energy hpos V hV0
    (T a) (TauCeti.NovikovSeries.single 0
      (TauCeti.SuperMvPowerSeries.X parity (AlgHom.id L L) a)) (hTV a) b
  have hgen : ((TauCeti.NovikovSeries.single 0
      (TauCeti.SuperMvPowerSeries.X parity (AlgHom.id L L) a) :
      TauCeti.NovikovSeries
        (TauCeti.SuperMvPowerSeries parity (AlgHom.id L L)) D energy).coeff 0).coeff
      (Finsupp.single b 1) = if b = a then 1 else 0 := by
    rw [TauCeti.NovikovSeries.coeff_single_same]
    by_cases h : b = a
    · rw [h, TauCeti.SuperMvPowerSeries.coeff_X_same, if_pos rfl]
    · rw [TauCeti.SuperMvPowerSeries.coeff_X_ne, if_neg h]
      intro hh
      have h1 := DFunLike.congr_fun hh b
      rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne h] at h1
      exact one_ne_zero h1
  rw [hgen] at hmain
  rw [← hmain]
  by_cases h : a = b
  · rw [if_pos h.symm, if_pos h]
  · rw [if_neg (fun hh => h hh.symm), if_neg h]

end HodgeAtoms
