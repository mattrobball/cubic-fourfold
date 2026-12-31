module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.triple_root_criterion.star_condition
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

public section

open Polynomial

/-- Finite products of monic pairs over a `ℚ`-algebra domain preserve condition (★). -/
@[blueprint "ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.star_product"]
theorem HodgeAtoms.star_product
    {R : Type*} [CommRing R] [IsDomain R] [Algebra ℚ R]
    {n : ℕ} (_hn : 0 < n)
    (f g : Fin n → R[X])
    (hf : ∀ i, (f i).Monic) (hg : ∀ i, (g i).Monic)
    (hstar : ∀ i, HodgeAtoms.StarCondition (f i) (g i) (hf i) (hg i)) :
    let F := ∏ i, f i
    let G := ∏ i, g i
    ∃ (hF : F.Monic) (hG : G.Monic),
      G.natDegree = ∑ i, (g i).natDegree ∧ HodgeAtoms.StarCondition F G hF hG := by
  classical
  let F : R[X] := ∏ i, f i
  let G : R[X] := ∏ i, g i
  have hF : F.Monic := monic_prod_of_monic _ _ fun i _ => hf i
  have hG : G.Monic := monic_prod_of_monic _ _ fun i _ => hg i
  have hdeg : G.natDegree = ∑ i, (g i).natDegree :=
    natDegree_prod_of_monic _ _ fun i _ => hg i
  -- Algebraic closure of the fraction field. Characteristic zero comes from `ℚ → R`.
  have : CharZero R := algebraRat.charZero R
  have : CharZero (FractionRing R) := IsFractionRing.charZero_of_isFractionRing (R := R)
  let K := AlgebraicClosure (FractionRing R)
  have hinjFracK : Function.Injective (algebraMap (FractionRing R) K) := by
    intro x y hxy
    by_contra hne
    have hmap : algebraMap (FractionRing R) K (x - y) = 0 := by
      rw [map_sub, hxy, sub_self]
    have hu : IsUnit (x - y) := isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne)
    have hu' : IsUnit (algebraMap (FractionRing R) K (x - y)) :=
      hu.map (algebraMap (FractionRing R) K)
    rw [hmap] at hu'
    exact not_isUnit_zero hu'
  let ψ : R →+* K := (algebraMap (FractionRing R) K).comp (algebraMap R (FractionRing R))
  have hinj : Function.Injective ψ :=
    hinjFracK.comp (IsFractionRing.injective R (FractionRing R))
  have : CharZero K :=
    charZero_of_injective_algebraMap (R := FractionRing R) hinjFracK
  have : DecidableEq K := Classical.decEq K
  have hstarK : ∀ i,
      HodgeAtoms.StarCondition ((f i).map ψ) ((g i).map ψ) ((hf i).map ψ) ((hg i).map ψ) := by
    intro i
    obtain ⟨d0, d1, d2⟩ := hstar i
    have hm : ((g i).map ψ).natDegree = (g i).natDegree := natDegree_map_eq_of_injective hinj _
    refine ⟨?_, ?_, ?_⟩
    · have h := map_dvd ψ d0
      rw [Polynomial.map_pow, ← hm] at h
      exact h
    · have h := map_dvd ψ d1
      rw [Polynomial.map_pow, ← derivative_map, ← hm] at h
      exact h
    · have h := map_dvd ψ d2
      rw [Polynomial.map_pow, ← derivative_map, ← derivative_map, ← hm] at h
      exact h
  let fk : Fin n → K[X] := fun i => (f i).map ψ
  let gk : Fin n → K[X] := fun i => (g i).map ψ
  have hfk : ∀ i, (fk i).Monic := fun i => (hf i).map ψ
  have hgk : ∀ i, (gk i).Monic := fun i => (hg i).map ψ
  let FK : K[X] := ∏ i, fk i
  let GK : K[X] := ∏ i, gk i
  have hFK : FK.Monic := monic_prod_of_monic _ _ fun i _ => hfk i
  have hGK : GK.Monic := monic_prod_of_monic _ _ fun i _ => hgk i
  have hFKmap : F.map ψ = FK := by
    simpa [F, FK, fk] using Polynomial.map_prod ψ f Finset.univ
  have hGKmap : G.map ψ = GK := by
    simpa [G, GK, gk] using Polynomial.map_prod ψ g Finset.univ
  have rootMult_pow (p : K[X]) (a : K) (k : ℕ) (hp : p ≠ 0) :
      (p ^ k).rootMultiplicity a = k * p.rootMultiplicity a := by
    induction k with
    | zero =>
      rw [pow_zero, ← C_1, zero_mul]
      simp
    | succ k ih =>
      rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero _ hp) hp), ih, ← Nat.succ_mul]
  have mult_le_natDegree (p : K[X]) (a : K) : p.rootMultiplicity a ≤ p.natDegree := by
    calc
      p.rootMultiplicity a = p.roots.count a := (count_roots p).symm
      _ ≤ p.roots.card := Multiset.count_le_card a p.roots
      _ = p.natDegree := IsAlgClosed.card_roots_eq_natDegree
  have hfac : ∀ i a, (gk i).IsRoot a → 3 ≤ (fk i).rootMultiplicity a := by
    intro i a ha
    obtain ⟨d0, d1, d2⟩ := hstarK i
    have hgi : gk i ≠ 0 := (hgk i).ne_zero
    have hfi : fk i ≠ 0 := (hfk i).ne_zero
    have hmi : 0 < (gk i).natDegree :=
      lt_of_lt_of_le ((rootMultiplicity_pos hgi).mpr ha) (mult_le_natDegree (gk i) a)
    have root_of_dvd {p : K[X]} (hdvd : gk i ∣ p ^ (gk i).natDegree) : p.IsRoot a := by
      have hpow : (p ^ (gk i).natDegree).IsRoot a := ha.dvd hdvd
      rw [IsRoot, eval_pow, pow_eq_zero_iff (Nat.ne_of_gt hmi)] at hpow
      exact hpow
    have hf0 : (fk i).IsRoot a := root_of_dvd d0
    have hf1 : (derivative (fk i)).IsRoot a := root_of_dvd d1
    have hf2 : (derivative (derivative (fk i))).IsRoot a := root_of_dvd d2
    have hlt : 2 < (fk i).rootMultiplicity a :=
      (lt_rootMultiplicity_iff_isRoot_iterate_derivative hfi).mpr <| by
        intro m hm
        rcases m with _ | _ | _ | m
        · simpa [Function.iterate_zero] using hf0
        · simpa [Function.iterate_succ, Function.iterate_zero] using hf1
        · simpa [Function.iterate_succ, Function.iterate_zero] using hf2
        · omega
    omega
  have rootMult_prod (s : Finset (Fin n)) (a : K) :
      (∏ i ∈ s, fk i).rootMultiplicity a = ∑ i ∈ s, (fk i).rootMultiplicity a := by
    induction s using Finset.induction with
    | empty =>
      rw [Finset.prod_empty, Finset.sum_empty, ← C_1]
      simp
    | insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi,
        rootMultiplicity_mul (mul_ne_zero (hfk i).ne_zero
          (monic_prod_of_monic s fk fun j hj => hfk j).ne_zero),
        ih]
  have hFge : ∀ a, GK.IsRoot a → 3 ≤ FK.rootMultiplicity a := by
    intro a ha
    rw [isRoot_prod] at ha
    obtain ⟨j, hj, haj⟩ := ha
    have hsum : FK.rootMultiplicity a = ∑ i, (fk i).rootMultiplicity a := by
      simpa [FK] using rootMult_prod Finset.univ a
    have hle : (fk j).rootMultiplicity a ≤ FK.rootMultiplicity a := by
      rw [hsum]
      exact Finset.single_le_sum (f := fun i => (fk i).rootMultiplicity a)
        (fun _ _ => Nat.zero_le _) hj
    exact le_trans (hfac j a haj) hle
  have dvd_of_mult (H : K[X]) (hroot : ∀ a, GK.IsRoot a → 1 ≤ H.rootMultiplicity a) :
      GK ∣ H ^ GK.natDegree := by
    by_cases hH : H = 0
    · by_cases hm0 : GK.natDegree = 0
      · rw [eq_one_of_monic_natDegree_zero hGK hm0]
        exact one_dvd _
      · rw [hH, zero_pow hm0]
        exact dvd_zero _
    · rw [IsAlgClosed.dvd_iff_roots_le_roots hGK.ne_zero (pow_ne_zero _ hH),
        Multiset.le_iff_count]
      intro a
      rw [count_roots, count_roots, rootMult_pow H a GK.natDegree hH]
      by_cases ha : GK.IsRoot a
      · have hle : GK.rootMultiplicity a ≤ GK.natDegree := mult_le_natDegree GK a
        calc
          GK.rootMultiplicity a ≤ GK.natDegree := hle
          _ ≤ GK.natDegree * H.rootMultiplicity a :=
            Nat.le_mul_of_pos_right _ (hroot a ha)
      · rw [rootMultiplicity_eq_zero ha]
        exact Nat.zero_le _
  have hGKF : GK ∣ FK ^ GK.natDegree :=
    dvd_of_mult FK fun a ha => (by decide : (1 : ℕ) ≤ 3).trans (hFge a ha)
  have hder : ∀ a, GK.IsRoot a →
      (derivative FK).rootMultiplicity a = FK.rootMultiplicity a - 1 := by
    intro a ha
    have hroot : FK.IsRoot a :=
      (rootMultiplicity_pos hFK.ne_zero).mp <|
        (by decide : (0 : ℕ) < 3).trans_le (hFge a ha)
    exact derivative_rootMultiplicity_of_root hroot
  have hGKF' : GK ∣ derivative FK ^ GK.natDegree :=
    dvd_of_mult (derivative FK) fun a ha => by
      rw [hder a ha]
      have h3 := hFge a ha
      omega
  have hder2 : ∀ a, GK.IsRoot a →
      (derivative (derivative FK)).rootMultiplicity a =
        (derivative FK).rootMultiplicity a - 1 := by
    intro a ha
    have hpos : 0 < (derivative FK).rootMultiplicity a := by
      rw [hder a ha]
      have h3 := hFge a ha
      omega
    have hne : derivative FK ≠ 0 := by
      intro hzero
      have : (derivative FK).rootMultiplicity a = 0 := by simp [hzero]
      omega
    exact derivative_rootMultiplicity_of_root ((rootMultiplicity_pos hne).mp hpos)
  have hGKF'' : GK ∣ derivative (derivative FK) ^ GK.natDegree :=
    dvd_of_mult (derivative (derivative FK)) fun a ha => by
      rw [hder2 a ha, hder a ha]
      have h3 := hFge a ha
      omega
  have reflect (H : R[X]) (hdiv : GK ∣ (H.map ψ) ^ GK.natDegree) : G ∣ H ^ G.natDegree := by
    have hm : GK.natDegree = G.natDegree := by
      rw [← hGKmap]
      exact natDegree_map_eq_of_injective hinj G
    have hdiv' : G.map ψ ∣ (H.map ψ) ^ G.natDegree := by
      rw [hm, ← hGKmap] at hdiv
      exact hdiv
    have hdiv'' : G.map ψ ∣ (H ^ G.natDegree).map ψ := by
      simpa [Polynomial.map_pow] using hdiv'
    exact (map_dvd_map ψ hinj hG).mp hdiv''
  refine ⟨hF, hG, hdeg, ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · exact reflect F (by simpa [← hFKmap] using hGKF)
  · exact reflect (derivative F) <| by
      have hmap : derivative FK = (derivative F).map ψ := by
        rw [← hFKmap, derivative_map]
      simpa [hmap] using hGKF'
  · exact reflect (derivative (derivative F)) <| by
      have hmap : derivative (derivative FK) = (derivative (derivative F)).map ψ := by
        rw [← hFKmap, derivative_map, derivative_map]
      simpa [hmap] using hGKF''
