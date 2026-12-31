module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.Ideal.Cotangent
public import Mathlib.RingTheory.Regular.RegularSequence
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Data.List.GetD

public section

namespace HodgeAtoms

universe u

/-- The conormal module of a weakly regular sequence is free on its generators. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.koszul_top_ext.kalg.weakly_regular_conormal_basis"]
theorem weaklyRegularConormalBasis
    {A : Type u} [CommRing A] {c : ℕ} (f : Fin c → A)
    (hf : RingTheory.Sequence.IsWeaklyRegular A (List.ofFn f)) :
    ∃ b : Module.Basis (Fin c) (A ⧸ Ideal.ofList (List.ofFn f))
        (Ideal.ofList (List.ofFn f)).Cotangent,
      ∀ i, b i = (Ideal.ofList (List.ofFn f)).toCotangent
        ⟨f i, by
          apply Ideal.subset_span
          change f i ∈ List.ofFn f
          rw [List.mem_ofFn']
          exact ⟨i, rfl⟩⟩ := by
  classical
  let rs : List A := List.ofFn f
  let I : Ideal A := Ideal.ofList rs
  have hN : rs.length = c := by simp [rs]
  set s : ℕ → A := fun j => rs.getD j 0 with hs
  have hsucc : ∀ n, Ideal.span (s '' Set.Iio (n + 1)) =
      Ideal.span (s '' Set.Iio n) ⊔ Ideal.span {s n} := by
    intro n
    have hset : Set.Iio (n + 1) = insert n (Set.Iio n) := by
      ext i
      simp
    rw [hset, Set.image_insert_eq, Ideal.span_insert, sup_comm]
  have hsum_mem : ∀ n (a : ℕ → A),
      ∑ i ∈ Finset.range n, a i * s i ∈ Ideal.span (s '' Set.Iio n) := fun n a =>
    Ideal.sum_mem _ fun i hi => Ideal.mul_mem_left _ _
      (Ideal.subset_span ⟨i, Finset.mem_range.1 hi, rfl⟩)
  have hcoeff : ∀ n {x : A}, x ∈ Ideal.span (s '' Set.Iio n) →
      ∃ a : ℕ → A, x = ∑ i ∈ Finset.range n, a i * s i := by
    intro n
    induction n with
    | zero =>
      intro x hx
      refine ⟨0, ?_⟩
      simpa using hx
    | succ n ih =>
      intro x hx
      rw [hsucc, Submodule.mem_sup] at hx
      obtain ⟨y, hy, z, hz, rfl⟩ := hx
      obtain ⟨a, rfl⟩ := ih hy
      obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton'.1 hz
      refine ⟨Function.update a n d, ?_⟩
      rw [Finset.sum_range_succ, Function.update_self]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Function.update_of_ne (Finset.mem_range.1 hi).ne]
  have htake : ∀ i, i ≤ c →
      Ideal.ofList (rs.take i) = Ideal.span (s '' Set.Iio i) := by
    intro i hi
    unfold Ideal.ofList
    congr 1
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_Iio, List.mem_take_iff_getElem]
    constructor
    · rintro ⟨j, hj, rfl⟩
      exact ⟨j, by omega, (List.getElem_eq_getD 0).symm⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨j, by omega, List.getElem_eq_getD 0⟩
  have hIJ : I = Ideal.span (s '' Set.Iio c) := by
    calc
      I = Ideal.ofList rs := rfl
      _ = Ideal.ofList (rs.take c) := by rw [← hN, List.take_length]
      _ = Ideal.span (s '' Set.Iio c) := htake c le_rfl
  have hreg' : ∀ i < c, ∀ x : A, s i * x ∈ Ideal.span (s '' Set.Iio i) →
      x ∈ Ideal.span (s '' Set.Iio i) := by
    intro i hi x hx
    have hr := hf.regular_mod_prev i (by simpa [rs] using hi)
    have hsi : rs[i] = s i := List.getElem_eq_getD 0
    rw [htake i (Nat.le_of_lt hi), hsi] at hr
    have hJ : (Ideal.span (s '' Set.Iio i) • ⊤ : Submodule A A) =
        Ideal.span (s '' Set.Iio i) := by
      rw [Ideal.smul_eq_mul, Ideal.mul_top]
    have h0 : (Submodule.Quotient.mk x :
        A ⧸ (Ideal.span (s '' Set.Iio i) • ⊤ : Submodule A A)) = 0 := by
      apply hr
      change s i • Submodule.Quotient.mk x = s i • 0
      rw [smul_zero, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, hJ]
      exact hx
    rwa [Submodule.Quotient.mk_eq_zero, hJ] at h0
  have hquasi : ∀ n ≤ c, ∀ a : ℕ → A,
      ∑ i ∈ Finset.range n, a i * s i ∈ Ideal.span (s '' Set.Iio n) ^ 2 →
      ∀ i < n, a i ∈ Ideal.span (s '' Set.Iio n) := by
    intro n
    induction n with
    | zero => intro _ a _ i hi; exact absurd hi (Nat.not_lt_zero i)
    | succ n ih =>
      intro hn a ha
      rw [hsucc] at ha ⊢
      have hle : (Ideal.span (s '' Set.Iio n) ⊔ Ideal.span {s n}) ^ 2 ≤
          Ideal.span (s '' Set.Iio n) ^ 2 ⊔
            Ideal.span {s n} * (Ideal.span (s '' Set.Iio n) ⊔ Ideal.span {s n}) := by
        rw [pow_two, pow_two, Ideal.sup_mul, Ideal.mul_sup]
        refine sup_le (sup_le le_sup_left ?_) le_sup_right
        rw [mul_comm]
        exact le_sup_of_le_right (Ideal.mul_mono_right le_sup_left)
      obtain ⟨k2, hk2, z, hz, hsum⟩ := Submodule.mem_sup.1 (hle ha)
      obtain ⟨y, hy, rfl⟩ := Ideal.mem_span_singleton_mul.1 hz
      rw [Finset.sum_range_succ] at hsum
      have hk2K : k2 ∈ Ideal.span (s '' Set.Iio n) := Ideal.pow_le_self two_ne_zero hk2
      have hmem : s n * (a n - y) ∈ Ideal.span (s '' Set.Iio n) := by
        have hEq : s n * (a n - y) = k2 - ∑ i ∈ Finset.range n, a i * s i := by
          linear_combination -hsum
        rw [hEq]
        exact Ideal.sub_mem _ hk2K (hsum_mem n a)
      have hk' : a n - y ∈ Ideal.span (s '' Set.Iio n) := hreg' n (by omega) _ hmem
      obtain ⟨d, hd⟩ := hcoeff n hk'
      have hsumK : ∑ i ∈ Finset.range n, (a i + s n * d i) * s i ∈
          Ideal.span (s '' Set.Iio n) ^ 2 := by
        have hEq : ∑ i ∈ Finset.range n, (a i + s n * d i) * s i = k2 := by
          simp only [add_mul, Finset.sum_add_distrib]
          rw [show ∑ i ∈ Finset.range n, s n * d i * s i =
              s n * ∑ i ∈ Finset.range n, d i * s i by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => by ring]
          rw [← hd]
          linear_combination -hsum
        rw [hEq]
        exact hk2
      have hIH := ih (by omega) (fun i => a i + s n * d i) hsumK
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi
      · have h1 : a i + s n * d i ∈
            Ideal.span (s '' Set.Iio n) ⊔ Ideal.span {s n} :=
          Ideal.mem_sup_left (hIH i hi)
        have h2 : s n * d i ∈ Ideal.span (s '' Set.Iio n) ⊔ Ideal.span {s n} :=
          Ideal.mem_sup_right (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))
        simpa using Ideal.sub_mem _ h1 h2
      · rw [hi]
        have h1 : a n - y ∈ Ideal.span (s '' Set.Iio n) ⊔ Ideal.span {s n} :=
          Ideal.mem_sup_left hk'
        simpa using Ideal.add_mem _ h1 hy
  have hsI : ∀ j, j < c → s j ∈ I := fun j hj => by
    rw [hIJ]
    exact Ideal.subset_span ⟨j, hj, rfl⟩
  let g : Fin c → I.Cotangent := fun i => I.toCotangent ⟨s i, hsI i i.2⟩
  have hli : LinearIndependent (A ⧸ I) g := by
    rw [Fintype.linearIndependent_iff]
    intro a ha i
    obtain ⟨a₀, ha₀⟩ : ∃ a₀ : Fin c → A,
        ∀ i, Ideal.Quotient.mk I (a₀ i) = a i :=
      ⟨fun i => (Ideal.Quotient.mk_surjective (a i)).choose,
        fun i => (Ideal.Quotient.mk_surjective (a i)).choose_spec⟩
    have ha' : I.toCotangent (∑ i, a₀ i • (⟨s i, hsI i i.2⟩ : I)) = 0 := by
      rw [map_sum, ← ha]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, ← ha₀ i, ← Ideal.Quotient.algebraMap_eq, algebraMap_smul]
    rw [Ideal.toCotangent_eq_zero] at ha'
    simp only [Submodule.coe_sum, Submodule.coe_smul, smul_eq_mul] at ha'
    let a' : ℕ → A := fun j => if h : j < c then a₀ ⟨j, h⟩ else 0
    have hsum : ∑ i : Fin c, a₀ i * s i = ∑ j ∈ Finset.range c, a' j * s j := by
      rw [← Fin.sum_univ_eq_sum_range (fun j => a' j * s j)]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [a', i.2]
    rw [hsum, hIJ] at ha'
    have hai := hquasi c le_rfl a' ha' i i.2
    rw [← hIJ] at hai
    simp only [a', i.2, dite_true] at hai
    rw [← ha₀ i, Ideal.Quotient.eq_zero_iff_mem]
    exact hai
  have hsp : ⊤ ≤ Submodule.span (A ⧸ I) (Set.range g) := by
    rintro m -
    obtain ⟨x, rfl⟩ := I.toCotangent_surjective m
    have hx2 : (x : A) ∈ Ideal.span (s '' Set.Iio c) := hIJ ▸ x.2
    obtain ⟨a, ha⟩ := hcoeff c hx2
    have hx : x = ∑ i : Fin c, a i • (⟨s i, hsI i i.2⟩ : I) := by
      apply Subtype.ext
      simp only [Submodule.coe_sum, Submodule.coe_smul, smul_eq_mul]
      rw [ha, ← Fin.sum_univ_eq_sum_range (fun j => a j * s j)]
    rw [hx, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_smul, ← algebraMap_smul (A ⧸ I) (a i)]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let b := Module.Basis.mk hli hsp
  refine ⟨b, ?_⟩
  intro i
  have hfi : f i ∈ I := by
    dsimp [I]
    change f i ∈ Ideal.span {r : A | r ∈ rs}
    apply Ideal.subset_span
    change f i ∈ List.ofFn f
    rw [List.mem_ofFn']
    exact ⟨i, rfl⟩
  have hsFin : s (i : ℕ) = f i := by
    dsimp [s, rs]
    have hi : (i : ℕ) < (List.ofFn f).length := by simp
    rw [List.getD_eq_getElem (List.ofFn f) 0 hi]
    simp
  change b i = I.toCotangent ⟨f i, hfi⟩
  rw [Module.Basis.mk_apply]
  exact congrArg I.toCotangent (Subtype.ext hsFin)

end HodgeAtoms
