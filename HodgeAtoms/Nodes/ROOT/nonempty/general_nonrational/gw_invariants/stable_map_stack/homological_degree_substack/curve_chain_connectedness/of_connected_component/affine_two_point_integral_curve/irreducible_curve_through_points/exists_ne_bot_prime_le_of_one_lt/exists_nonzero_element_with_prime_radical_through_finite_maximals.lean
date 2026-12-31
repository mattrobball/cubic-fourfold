module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Finiteness.Small
import Mathlib.Algebra.Algebra.Shrink
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Component.ClosedPointDimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.curve_chain_connectedness.of_connected_component.affine_two_point_integral_curve.irreducible_curve_through_points.exists_ne_bot_prime_le_of_one_lt.exists_nonzero_element_with_prime_radical_through_finite_maximals.stacks_bertini_bridge

public section

universe u

@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.curve_chain_connectedness.of_connected_component.affine_two_point_integral_curve.irreducible_curve_through_points.exists_ne_bot_prime_le_of_one_lt.exists_nonzero_element_with_prime_radical_through_finite_maximals.finite_linear_system_with_codimension_two_witness"]
theorem finite_linear_system_with_codimension_two_witness
    {B : Type u} [CommRing B] [Algebra ℂ B] [Algebra.FiniteType ℂ B] [IsDomain B]
    (hdim : 1 < ringKrullDim B) (S : Finset (Ideal B))
    (hmax : ∀ P ∈ S, P.IsMaximal) :
    ∃ t : Finset B,
      Ideal.span (t : Set B) = sInf (S : Set (Ideal B)) ∧
      (∀ q : PrimeSpectrum B, Ideal.span (t : Set B) ≤ q.asIdeal →
        2 ≤ Order.height q) ∧
      ∃ a ∈ t, ∃ b ∈ t, ∃ c ∈ t, ∃ q : PrimeSpectrum B,
        q.asIdeal ∈ (Ideal.span ({b, c} : Set B)).minimalPrimes ∧
        Order.height q = 2 ∧ a ∉ q.asIdeal := by
  classical
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing ℂ B
  have : IsJacobsonRing B := isJacobsonRing_of_finiteType (A := ℂ)
  have hmaxht : ∀ P : Ideal B, P.IsMaximal → 2 ≤ P.height := by
    intro P hP
    have h := Algebra.FiniteType.height_eq_ringKrullDim_of_isMaximal (k := ℂ) P
    rw [← h] at hdim
    have h1 : (1 : ℕ∞) < P.height := by exact_mod_cast hdim
    have h2 := Order.add_one_le_of_lt h1
    rwa [one_add_one_eq_two] at h2
  have hprime_ge : ∀ q : Ideal B, q.IsPrime → sInf (S : Set (Ideal B)) ≤ q → q ∈ S := by
    intro q hq hle
    rw [← Finset.inf_id_eq_sInf] at hle
    obtain ⟨P, hPS, hPq⟩ := (Ideal.IsPrime.inf_le' hq).mp hle
    have hPq' : P = q := (hmax P hPS).eq_of_le hq.ne_top hPq
    exact hPq' ▸ hPS
  -- an auxiliary maximal ideal outside `S`
  obtain ⟨m, hm, hmS⟩ : ∃ m : Ideal B, m.IsMaximal ∧ m ∉ S := by
    by_contra hcon
    push Not at hcon
    have hj : (⊥ : Ideal B).jacobson = ⊥ :=
      IsJacobsonRing.out' ⊥ (Ideal.isPrime_bot (α := B)).isRadical
    have hbot : sInf (S : Set (Ideal B)) ≤ ⊥ := by
      rw [← hj]
      exact le_sInf fun K hK => sInf_le (hcon K hK.2)
    have hbS := hprime_ge ⊥ Ideal.isPrime_bot hbot
    have h2 := hmaxht ⊥ (hmax ⊥ hbS)
    simp [Ideal.height_bot] at h2
  have hmprime : m.IsPrime := hm.isPrime
  set J : Ideal B := sInf (S : Set (Ideal B)) ⊓ m with hJ
  have hJprime : ∀ q : Ideal B, q.IsPrime → J ≤ q → 2 ≤ q.height := by
    intro q hq hle
    rcases hq.inf_le.mp hle with h | h
    · exact hmaxht q (hmax q (hprime_ge q hq h))
    · have hmq : m = q := hm.eq_of_le hq.ne_top h
      exact hmq ▸ hmaxht m hm
  obtain ⟨b, hbJ, hb0⟩ : ∃ b ∈ J, b ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have hle : J ≤ ⊥ := fun x hx => by simpa using hcon x hx
    have h2 := hJprime ⊥ Ideal.isPrime_bot hle
    simp [Ideal.height_bot] at h2
  have hfin := Ideal.finite_minimalPrimes_of_isNoetherianRing B (Ideal.span ({b} : Set B))
  obtain ⟨c, hcJ, hc⟩ : ∃ c ∈ J, ∀ p ∈ (Ideal.span ({b} : Set B)).minimalPrimes, c ∉ p := by
    by_contra hcon
    push Not at hcon
    have hsub : (J : Set B) ⊆ ⋃ p ∈ (Ideal.span ({b} : Set B)).minimalPrimes,
        ((id p : Ideal B) : Set B) := by
      intro x hx
      obtain ⟨p, hp, hxp⟩ := hcon x hx
      exact Set.mem_biUnion hp hxp
    obtain ⟨p, hp, hJp⟩ :=
      (Ideal.subset_union_prime_finite hfin ⊥ ⊥ (fun i hi _ _ => hi.1.1)).mp hsub
    have h2 := hJprime p hp.1.1 hJp
    have h1 := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ p hp
    exact absurd (h2.trans h1) (by norm_num)
  have hbc_m : Ideal.span ({b, c} : Set B) ≤ m := by
    refine Ideal.span_le.mpr ?_
    rintro x (rfl | rfl)
    · exact (inf_le_right : J ≤ m) hbJ
    · exact (inf_le_right : J ≤ m) hcJ
  obtain ⟨q, hqmin, hqm⟩ := Ideal.exists_minimalPrimes_le hbc_m
  have hqprime : q.IsPrime := hqmin.1.1
  have hq_le2 : q.height ≤ 2 := by
    have h := Ideal.height_le_card_of_mem_minimalPrimes_span_finset (s := {b, c}) (p := q)
      (by simpa using hqmin)
    exact h.trans (by exact_mod_cast Finset.card_le_two)
  have hq_ge2 : 2 ≤ q.height := by
    have hbq : Ideal.span ({b} : Set B) ≤ q :=
      (Ideal.span_mono (by simp)).trans hqmin.1.2
    obtain ⟨p, hp, hpq⟩ := Ideal.exists_minimalPrimes_le hbq
    have hpprime : p.IsPrime := hp.1.1
    have hpq' : p < q := lt_of_le_of_ne hpq (by
      rintro rfl
      exact hc p hp (hqmin.1.2 (Ideal.subset_span (by simp))))
    have hbp : (⊥ : Ideal B) < p := bot_lt_iff_ne_bot.mpr (by
      rintro rfl
      exact hb0 (by simpa using hp.1.2 (Ideal.subset_span (Set.mem_singleton b))))
    have h1 : (⊥ : Ideal B).height < p.height :=
      Ideal.height_strict_mono_of_isPrime_of_isPrime hbp
    have h2 : p.height < q.height := Ideal.height_strict_mono_of_isPrime_of_isPrime hpq'
    have h3 : (1 : ℕ∞) ≤ p.height := by
      have := Order.add_one_le_of_lt h1
      simpa [Ideal.height_bot] using this
    have h4 := Order.add_one_le_of_lt (lt_of_le_of_lt h3 h2)
    rwa [one_add_one_eq_two] at h4
  have hqS : ¬ sInf (S : Set (Ideal B)) ≤ q := by
    intro hle
    have hqS := hprime_ge q hqprime hle
    have hqm' : q = m := (hmax q hqS).eq_of_le hm.ne_top hqm
    exact hmS (hqm' ▸ hqS)
  obtain ⟨a, haI, haq⟩ := Set.not_subset.mp hqS
  obtain ⟨t₀, ht₀⟩ := IsNoetherian.noetherian (sInf (S : Set (Ideal B)))
  have hbI : b ∈ sInf (S : Set (Ideal B)) := (inf_le_left : J ≤ _) hbJ
  have hcI : c ∈ sInf (S : Set (Ideal B)) := (inf_le_left : J ≤ _) hcJ
  have hspan : Ideal.span ((t₀ ∪ {a, b, c} : Finset B) : Set B) = sInf (S : Set (Ideal B)) := by
    apply le_antisymm
    · refine Ideal.span_le.mpr ?_
      intro x hx
      simp only [Finset.coe_union, Finset.coe_insert, Finset.coe_singleton, Set.mem_union,
        Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with hx | rfl | rfl | rfl
      · rw [← ht₀]
        exact Ideal.subset_span hx
      · exact haI
      · exact hbI
      · exact hcI
    · rw [← ht₀]
      exact Ideal.span_mono (by
        rw [Finset.coe_union]
        exact Set.subset_union_left)
  refine ⟨t₀ ∪ {a, b, c}, hspan, ?_, a, by simp, b, by simp, c, by simp, ⟨q, hqprime⟩, hqmin, ?_,
    haq⟩
  · intro r hr
    rw [hspan] at hr
    rw [← PrimeSpectrum.height_eq_orderHeight]
    exact hmaxht _ (hmax _ (hprime_ge r.asIdeal r.isPrime hr))
  · rw [← PrimeSpectrum.height_eq_orderHeight]
    exact le_antisymm hq_le2 hq_ge2

@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.curve_chain_connectedness.of_connected_component.affine_two_point_integral_curve.irreducible_curve_through_points.exists_ne_bot_prime_le_of_one_lt.exists_nonzero_element_with_prime_radical_through_finite_maximals.affine_bertini_unique_minimal_prime.affine_bertini_generic_open"]
theorem affine_bertini_generic_open
    {B : Type u} [CommRing B] [Algebra ℂ B] [Algebra.FiniteType ℂ B] [IsDomain B]
    (t : Finset B)
    (hbase : ∀ q : PrimeSpectrum B, Ideal.span (t : Set B) ≤ q.asIdeal →
      2 ≤ Order.height q)
    (hwitness : ∃ a ∈ t, ∃ b ∈ t, ∃ c ∈ t, ∃ q : PrimeSpectrum B,
      q.asIdeal ∈ (Ideal.span ({b, c} : Set B)).minimalPrimes ∧
      Order.height q = 2 ∧ a ∉ q.asIdeal) :
    ∃ p : MvPolynomial {x : B // x ∈ t} ℂ,
      (∃ c : {x : B // x ∈ t} → ℂ, p.eval c ≠ 0) ∧
      ∀ c : {x : B // x ∈ t} → ℂ, p.eval c ≠ 0 →
        ∃ f : B,
          f = Finset.sum t.attach (fun x => c x • (x : B)) ∧
          f ≠ 0 ∧ f ∈ Submodule.span ℂ (t : Set B) ∧
          ∃ q : Ideal B, (Ideal.span ({f} : Set B)).minimalPrimes = {q} :=
  HodgeAtoms.StacksBridge.stacks_affine_bertini_generic_open t hbase hwitness

@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.curve_chain_connectedness.of_connected_component.affine_two_point_integral_curve.irreducible_curve_through_points.exists_ne_bot_prime_le_of_one_lt.exists_nonzero_element_with_prime_radical_through_finite_maximals.affine_bertini_unique_minimal_prime"]
theorem affine_bertini_unique_minimal_prime
    {B : Type u} [CommRing B] [Algebra ℂ B] [Algebra.FiniteType ℂ B] [IsDomain B]
    (t : Finset B)
    (hbase : ∀ q : PrimeSpectrum B, Ideal.span (t : Set B) ≤ q.asIdeal →
      2 ≤ Order.height q)
    (hwitness : ∃ a ∈ t, ∃ b ∈ t, ∃ c ∈ t, ∃ q : PrimeSpectrum B,
      q.asIdeal ∈ (Ideal.span ({b, c} : Set B)).minimalPrimes ∧
      Order.height q = 2 ∧ a ∉ q.asIdeal) :
    ∃ f : B, f ≠ 0 ∧ f ∈ Submodule.span ℂ (t : Set B) ∧
      ∃ q : Ideal B, (Ideal.span ({f} : Set B)).minimalPrimes = {q} := by
  obtain ⟨p, ⟨c, hc⟩, hgood⟩ :=
    affine_bertini_generic_open t hbase hwitness
  obtain ⟨f, _, hf, hfspan, q, hq⟩ := hgood c hc
  exact ⟨f, hf, hfspan, q, hq⟩

@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.curve_chain_connectedness.of_connected_component.affine_two_point_integral_curve.irreducible_curve_through_points.exists_ne_bot_prime_le_of_one_lt.exists_nonzero_element_with_prime_radical_through_finite_maximals"]
theorem exists_nonzero_element_with_prime_radical_through_finite_maximals
    {B : Type u} [CommRing B] [Algebra ℂ B] [Algebra.FiniteType ℂ B] [IsDomain B]
    (hdim : 1 < ringKrullDim B) (S : Finset (Ideal B))
    (hmax : ∀ P ∈ S, P.IsMaximal) :
    ∃ f : B, f ≠ 0 ∧ (∀ P ∈ S, f ∈ P) ∧ (Ideal.radical (Ideal.span {f})).IsPrime := by
  obtain ⟨t, hgen, hbase, hwitness⟩ :=
    finite_linear_system_with_codimension_two_witness hdim S hmax
  obtain ⟨f, hf, hfspan, q, hq⟩ := affine_bertini_unique_minimal_prime t hbase hwitness
  refine ⟨f, hf, ?_, ?_⟩
  · intro P hP
    have htP : Ideal.span (t : Set B) ≤ P := by
      rw [hgen]
      exact sInf_le hP
    have hspan : Submodule.span ℂ (t : Set B) ≤ P.restrictScalars ℂ :=
      Submodule.span_le.mpr (fun _ hg => htP (Ideal.subset_span hg))
    exact hspan hfspan
  · have hqmem : q ∈ (Ideal.span ({f} : Set B)).minimalPrimes := by
      rw [hq]
      exact Set.mem_singleton q
    have hrad : (Ideal.span ({f} : Set B)).radical = q := by
      rw [← Ideal.sInf_minimalPrimes, hq, sInf_singleton]
    rw [hrad]
    exact hqmem.isPrime

end
