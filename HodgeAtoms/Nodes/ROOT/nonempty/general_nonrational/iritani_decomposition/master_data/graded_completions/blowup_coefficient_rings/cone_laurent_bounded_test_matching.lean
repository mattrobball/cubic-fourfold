module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Ring.Defs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_graded_completion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_tensor_coefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_tensor_coefficient_public.quotientTowerCoefficientMatches

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_tensor_coefficient.quotient_matching.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.degreewise_bulk_coordinate_completion.degreewise_inverse_limits.quotient_tower.api
import TauCeti.Algebra.Category.ModuleCat.Tower.Quotient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_tensor_coefficient.api

public section

open scoped TensorProduct

namespace HodgeAtoms.BlowupCoefficientRings

local notation "EvenIdx[" d "]" => {a : {n : ℕ // 0 < n} // Even (d a)}
local notation "OddIdx[" d "]" => {a : {n : ℕ // 0 < n} // Odd (d a)}
local notation "BulkIndex[" d "]" => ((EvenIdx[d] →₀ ℕ) × Finset OddIdx[d])
local notation "BulkPoly[" R ", " d "]" =>
  (MvPolynomial EvenIdx[d] R ⊗[R] ExteriorAlgebra R (OddIdx[d] →₀ R))
local notation "ConePoly[" R ", " S ", " M ", " d "]" =>
  ((S ⊗[R] AddMonoidAlgebra R M) ⊗[R] BulkPoly[R, d])


/-- A diagonal argument: if every test matches at its own source level and every target
element has only finitely many nonzero tests, then one source level works for all tests. -/
private theorem uniform_level
    {R : Type*} [CommRing R]
    {P Q : Type*} [Ring P] [Ring Q] [Algebra R P] [Algebra R Q]
    {G : ℤ → Submodule R P} {H : ℤ → Submodule R Q}
    {K : ∀ w : ℤ, ℕ → Submodule R (G w)} {L : ∀ w : ℤ, ℕ → Submodule R (H w)}
    {J : ℕ → Ideal P} {I : ℕ → Ideal Q}
    {algG : ∀ a : R, algebraMap R P a ∈ G 0}
    {algH : ∀ a : R, algebraMap R Q a ∈ H 0}
    {mulG : ∀ u v (x : G u) (y : G v), (x : P) * y ∈ G (u + v)}
    {mulH : ∀ u v (x : H u) (y : H v), (x : Q) * y ∈ H (u + v)}
    (source : QuotientComponentProductData G K J algG mulG)
    (target : QuotientComponentProductData H L I algH mulH)
    (w : ℤ) (f : (source.quotientTower w).lim →ₗ[R] (target.quotientTower w).lim) (N : ℕ)
    {T : Type*} (A : Set T) (oldC : T → G w → R) (newC : T → H w →+ R)
    (hmatch : ∀ t ∈ A, quotientTowerCoefficientMatches source target w f N (oldC t) (newC t))
    (hfin : ∀ b : H w, {t | t ∈ A ∧ newC t b ≠ 0}.Finite) :
    ∃ M : ℕ, ∀ a ∈ K w M, ∀ t ∈ A, oldC t a = 0 := by
  classical
  by_contra hcon
  push Not at hcon
  have hlev := fun t (ht : t ∈ A) =>
    quotientTowerCoefficientMatches_level source target w f N (oldC t) (newC t) (hmatch t ht)
  choose ℓ hℓ using hlev
  choose a ha t ht hne using hcon
  have hK := source.kernel_antitone w
  let toL : G w →ₗ[R] (source.quotientTower w).lim :=
    TauCeti.ModuleTower.toLimQuotients (K w) hK
  have htoL : ∀ (c : G w) (n : ℕ),
      (source.quotientTowerLimEquiv w (toL c)).1 n = Submodule.Quotient.mk c := by
    intro c n
    rw [QuotientComponentProductData.quotientTowerLimEquiv_apply]
    exact (congrArg (TauCeti.ModuleTower.quotientsObjEquiv (K w) hK n)
      (TauCeti.ModuleTower.coe_toLimQuotients_apply (K w) hK c n)).trans
      (TauCeti.ModuleTower.quotientsObjEquiv_quotientsπ (K w) hK n c)
  have hrep : ∀ x : (source.quotientTower w).lim, ∃ b : H w,
      (target.quotientTowerLimEquiv w (f x)).1 N = Submodule.Quotient.mk b := fun x => by
    obtain ⟨b, hb⟩ := Submodule.Quotient.mk_surjective _ ((target.quotientTowerLimEquiv w (f x)).1 N)
    exact ⟨b, hb.symm⟩
  choose rb hrb using hrep
  have kill : ∀ s (hs : s ∈ A) (c : G w), c ∈ K w (ℓ s hs) → oldC s c = 0 := by
    intro s hs c hc
    have h := hℓ s hs 0 c 0
      (by rw [map_zero]; exact ((Submodule.Quotient.mk_eq_zero _).mpr hc).symm)
      (by rw [map_zero, map_zero]; exact (Submodule.Quotient.mk_zero _).symm)
    rw [map_zero] at h
    exact h.symm
  have oldadd : ∀ s (hs : s ∈ A) (c c' : G w), oldC s (c + c') = oldC s c + oldC s c' := by
    intro s hs c c'
    have h := hℓ s hs (toL (c + c')) (c + c') (rb (toL c) + rb (toL c')) (htoL _ _)
      (by rw [map_add, map_add, map_add, Submodule.coe_add, Pi.add_apply, hrb, hrb,
            Submodule.Quotient.mk_add])
    rw [← h, map_add, hℓ s hs (toL c) c _ (htoL _ _) (hrb _),
      hℓ s hs (toL c') c' _ (htoL _ _) (hrb _)]
  have oldeq : ∀ s (hs : s ∈ A) (c c' : G w), c - c' ∈ K w (ℓ s hs) → oldC s c = oldC s c' := by
    intro s hs c c' h
    have := oldadd s hs (c - c') c'
    rw [sub_add_cancel, kill s hs _ h, zero_add] at this
    exact this
  let ℓ' : T → ℕ := fun s => if hs : s ∈ A then ℓ s hs else 0
  have hℓ' : ∀ s (hs : s ∈ A), ℓ' s = ℓ s hs := fun s hs => dif_pos hs
  let lam : ℕ → ℕ := fun n => Nat.rec 0 (fun _ l => max (l + 1) (ℓ' (t l))) n
  have lam_succ : ∀ n, lam (n + 1) = max (lam n + 1) (ℓ' (t (lam n))) := fun n => rfl
  have lam_mono : StrictMono lam := strictMono_nat_of_lt_succ fun n => by
    rw [lam_succ]; omega
  have lam_ge : ∀ n, n ≤ lam n := fun n => lam_mono.id_le n
  have lam_ℓ : ∀ n, ℓ (t (lam n)) (ht _) ≤ lam (n + 1) := fun n => by
    rw [lam_succ, ← hℓ' _ (ht _)]; omega
  let S : ℕ → G w := fun n => Nat.rec 0 (fun m Sm =>
    if oldC (t (lam m)) Sm = 0 then Sm + a (lam m) else Sm) n
  have S_succ : ∀ n, S (n + 1) =
      if oldC (t (lam n)) (S n) = 0 then S n + a (lam n) else S n := fun n => rfl
  have Sdiff : ∀ n m, n ≤ m → S m - S n ∈ K w (lam n) := by
    intro n m hnm
    induction m, hnm using Nat.le_induction with
    | base => rw [sub_self]; exact zero_mem _
    | succ m hnm ih =>
      have hstep : S (m + 1) - S m ∈ K w (lam n) := by
        rw [S_succ]
        split_ifs
        · rw [add_sub_cancel_left]; exact hK (lam_mono.monotone hnm) (ha _)
        · rw [sub_self]; exact zero_mem _
      have := add_mem hstep ih
      rwa [sub_add_sub_cancel] at this
  have Snz : ∀ n, oldC (t (lam n)) (S (n + 1)) ≠ 0 := by
    intro n
    rw [S_succ]
    split_ifs with h
    · rw [oldadd _ (ht _), h, zero_add]; exact hne _
    · exact h
  let y : (source.quotientTower w).lim :=
    ⟨fun m => TauCeti.ModuleTower.quotientsπ (K w) hK m (S m), by
      refine (TauCeti.ModuleTower.mem_lim
        (F := TauCeti.ModuleTower.quotients (K w) hK)).mpr fun m => ?_
      rw [TauCeti.ModuleTower.transition_quotientsπ,
        TauCeti.ModuleTower.quotientsπ_eq_quotientsπ_iff]
      exact hK (lam_ge m) (Sdiff m (m + 1) (Nat.le_succ m))⟩
  have hy : ∀ n, (source.quotientTowerLimEquiv w y).1 n = Submodule.Quotient.mk (S n) := by
    intro n
    rw [QuotientComponentProductData.quotientTowerLimEquiv_apply]
    exact TauCeti.ModuleTower.quotientsObjEquiv_quotientsπ (K w) hK n (S n)
  have hmem : ∀ n, t (lam n) ∈ {s | s ∈ A ∧ newC s (rb y) ≠ 0} := by
    intro n
    refine ⟨ht _, ?_⟩
    set l := ℓ (t (lam n)) (ht _) with hl
    rw [hℓ _ (ht _) y (S l) (rb y) (hy _) (hrb _)]
    rw [oldeq _ (ht _) (S l) (S (n + 1)) ?_]
    · exact Snz n
    · rcases le_total (n + 1) l with h | h
      · exact hK (lam_ℓ n) (Sdiff _ _ h)
      · have := neg_mem (hK (lam_ge l) (Sdiff _ _ h))
        rwa [neg_sub] at this
  have hinj : Function.Injective fun n => t (lam n) := by
    have key : ∀ n m, n < m → t (lam n) ≠ t (lam m) := by
      intro n m hnm heq
      apply hne (lam m)
      have hle : ℓ (t (lam n)) (ht _) ≤ lam m :=
        (lam_ℓ n).trans (lam_mono.monotone hnm)
      have hm : a (lam m) ∈ K w (ℓ (t (lam m)) (ht _)) := by
        have h1 := hK hle (ha (lam m))
        have : ℓ (t (lam n)) (ht _) = ℓ (t (lam m)) (ht _) := by
          rw [← hℓ' _ (ht (lam n)), ← hℓ' _ (ht (lam m)), heq]
        rwa [this] at h1
      exact kill _ (ht _) _ hm
    intro n m h
    by_contra hnm
    rcases lt_or_gt_of_ne hnm with h' | h'
    · exact key n m h' h
    · exact key m n h' h.symm
  exact Set.infinite_of_injective_forall_mem hinj hmem (hfin (rb y))

/-- A cone polynomial has only finitely many nonzero tests with bounded polynomial exponent. -/
private theorem tests_finite
    {R : Type} [CommRing R] {degZ degA : ℤ} (hdegA : degA ≠ 0)
    {S : Type} [CommRing S] [Algebra R S] {GS : ℤ → Submodule R S}
    (laur : LaurentCompletionPresentation R degZ degA S GS)
    {d : {a : ℕ // 0 < a} → ℕ} {M : Type} [AddCommMonoid M] (D : ℕ)
    (z : ConePoly[R, S, M, d]) :
    {t : ℕ × ℤ × M × BulkIndex[d] | t.1 ≤ D ∧
      laur.1.2.2 t.1 t.2.1 (coneTensorCoefficient (S := S) d t.2.2.1 t.2.2.2 z) ≠ 0}.Finite := by
  classical
  letI : DirectSum.Decomposition GS := laur.2.1.chooseDecomposition
  have hoff : ∀ (w : ℤ) (x : S), x ∈ GS w → ∀ (i : ℕ) (k : ℤ), w ≠ (i : ℤ) * degZ + k * degA →
      laur.1.2.2 i k x = 0 := by
    intro w x hx i k hne
    have h := laur.2.2.2.2.2.2.2.2.1 i k w ((laur.1.1 w).symm ⟨x, hx⟩) hne
    simpa using h
  -- finitely many Laurent exponents per scalar
  have hS : ∀ s : S, {jk : ℕ × ℤ | jk.1 ≤ D ∧ laur.1.2.2 jk.1 jk.2 s ≠ 0}.Finite := by
    intro s
    refine (((DirectSum.decompose GS s).support ×ˢ Finset.range (D + 1)).finite_toSet.image
      (fun uj : ℤ × ℕ => (uj.2, (uj.1 - uj.2 * degZ) / degA))).subset ?_
    rintro ⟨j, k⟩ ⟨hj, hne⟩
    rw [← DirectSum.sum_support_decompose GS s, map_sum] at hne
    obtain ⟨u, hu, hne'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hdeg : u = (j : ℤ) * degZ + k * degA := by
      by_contra h
      exact hne' (hoff u _ (DirectSum.decompose GS s u).2 j k h)
    refine ⟨(u, j), ?_, ?_⟩
    · simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range]
      exact ⟨hu, by omega⟩
    · simp only [Prod.mk.injEq, true_and]
      rw [hdeg, add_sub_cancel_left, Int.mul_ediv_cancel k hdegA]
  -- finitely many nonzero coefficient positions
  have hz : ∀ z : ConePoly[R, S, M, d],
      {p : M × BulkIndex[d] | coneTensorCoefficient (S := S) d p.1 p.2 z ≠ 0}.Finite := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy =>
      refine (hx.union hy).subset fun p hp => ?_
      by_contra h
      simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at h
      exact hp (by rw [map_add, h.1, h.2, add_zero])
    | tmul y b =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy =>
        refine (hx.union hy).subset fun p hp => ?_
        by_contra h
        simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at h
        exact hp (by rw [TensorProduct.add_tmul, map_add, h.1, h.2, add_zero])
      | tmul s m =>
        refine ((m.coeff.support.finite_toSet).prod
          ((((MvPolynomial.basisMonomials _ R).tensorProduct
            (Finsupp.basisSingleOne (R := R)).ExteriorAlgebra).repr b).support.finite_toSet)).subset
          fun p hp => ?_
        simp only [Set.mem_setOf_eq, coneTensorCoefficient_tmul] at hp
        refine ⟨?_, ?_⟩
        · simp only [Finset.mem_coe, Finsupp.mem_support_iff]
          intro h0
          apply hp
          simp [h0]
        · simp only [Finset.mem_coe, Finsupp.mem_support_iff]
          intro h0
          apply hp
          simp [h0]
  refine ((hz z).biUnion fun p _ =>
    (hS (coneTensorCoefficient (S := S) d p.1 p.2 z)).image
      (fun jk : ℕ × ℤ => (jk.1, jk.2, p.1, p.2))).subset ?_
  rintro ⟨j, k, q, mb⟩ ⟨hj, hne⟩
  simp only [Set.mem_iUnion, Set.mem_image]
  refine ⟨(q, mb), ?_, (j, k), ⟨hj, hne⟩, rfl⟩
  intro h0
  exact hne (by simp only at h0 ⊢; rw [h0, map_zero])

/-- Bounded polynomial degree allows the surviving tests to use a common source level. -/
@[blueprint "cone_laurent_bounded_test_matching"]
theorem coneLaurentBoundedTestMatching
    (R : Type) [CommRing R] (P : Type) [Ring P] [Algebra R P]
    {G : ℤ → Submodule R P} {K : ∀ w : ℤ, ℕ → Submodule R (G w)} {J : ℕ → Ideal P}
    {algG : ∀ c : R, algebraMap R P c ∈ G 0}
    {mulG : ∀ u v (x : G u) (y : G v), (x : P) * y ∈ G (u + v)}
    (src : QuotientComponentProductData G K J algG mulG)
    (degZ degA : ℤ) (hdegA : degA ≠ 0)
    (S : Type) [CommRing S] [Algebra R S] (GS : ℤ → Submodule R S)
    (laur : LaurentCompletionPresentation R degZ degA S GS)
    (d : {a : ℕ // 0 < a} → ℕ)
    (M_tgt : Type) [AddCommMonoid M_tgt] (degTgt : M_tgt →+ ℤ) (wtTgt : M_tgt →+ ℝ)
    (tgt : ConeBulkCompletionData R S GS M_tgt degTgt wtTgt d)
    (w : ℤ) (N D : ℕ)
    (F : G w → ConePoly[R, S, M_tgt, d])
    (f : (src.quotientTower w).lim →ₗ[R]
      (tgt.quotData.quotientTower w).lim)
    (hmatch : ∀ (j : ℕ) (k : ℤ) (q : M_tgt) (mb : BulkIndex[d]),
      j ≤ D → wtTgt q < ((N + 1 : ℕ) : ℝ) → ((∀ a : EvenIdx[d], (a.1.1 ≤ N + 1 → mb.1 a < N + 1) ∧
        (N + 1 < a.1.1 → mb.1 a = 0)) ∧
      (∀ a ∈ mb.2, a.1.1 ≤ N + 1 ∧ 0 < N)) →
      quotientTowerCoefficientMatches src tgt.quotData w f N
        (fun a : G w => laur.1.2.2 j k
          (coneTensorCoefficient (S := S) d q mb (F a)))
        (fun b : tgt.grading w => laur.1.2.2 j k
          (coneTensorCoefficient (S := S) d q mb b.1))) :
    ∃ L : ℕ, ∀ (a : G w), a ∈ K w L →
      ∀ (j : ℕ) (k : ℤ) (q : M_tgt) (mb : BulkIndex[d]),
        j ≤ D → wtTgt q < ((N + 1 : ℕ) : ℝ) → ((∀ a : EvenIdx[d], (a.1.1 ≤ N + 1 → mb.1 a < N + 1) ∧
        (N + 1 < a.1.1 → mb.1 a = 0)) ∧
      (∀ a ∈ mb.2, a.1.1 ≤ N + 1 ∧ 0 < N)) →
        laur.1.2.2 j k (coneTensorCoefficient (S := S) d q mb (F a)) = 0 := by
  classical
  let A : Set (ℕ × ℤ × M_tgt × BulkIndex[d]) := {t | t.1 ≤ D ∧
    (wtTgt t.2.2.1 < ((N + 1 : ℕ) : ℝ) ∧ ((∀ a : EvenIdx[d], (a.1.1 ≤ N + 1 → t.2.2.2.1 a < N + 1) ∧
        (N + 1 < a.1.1 → t.2.2.2.1 a = 0)) ∧
      (∀ a ∈ t.2.2.2.2, a.1.1 ≤ N + 1 ∧ 0 < N)))}
  let newC : ℕ × ℤ × M_tgt × BulkIndex[d] → tgt.grading w →+ R := fun t =>
    AddMonoidHom.mk' (fun b => laur.1.2.2 t.1 t.2.1
      (coneTensorCoefficient (S := S) d t.2.2.1 t.2.2.2 b.1))
      (fun b b' => by simp only [Submodule.coe_add, map_add])
  let oldC : ℕ × ℤ × M_tgt × BulkIndex[d] → G w → R := fun t a =>
    laur.1.2.2 t.1 t.2.1 (coneTensorCoefficient (S := S) d t.2.2.1 t.2.2.2 (F a))
  obtain ⟨L, hL⟩ := uniform_level src tgt.quotData w f N A oldC newC
    (fun t ht => hmatch t.1 t.2.1 t.2.2.1 t.2.2.2 ht.1 ht.2.1 ht.2.2)
    (fun b => (tests_finite hdegA laur D b.1).subset fun t ht => ⟨ht.1.1, ht.2⟩)
  exact ⟨L, fun a ha j k q mb hj hq hs => hL a ha (j, k, q, mb) ⟨hj, hq, hs⟩⟩

end HodgeAtoms.BlowupCoefficientRings
