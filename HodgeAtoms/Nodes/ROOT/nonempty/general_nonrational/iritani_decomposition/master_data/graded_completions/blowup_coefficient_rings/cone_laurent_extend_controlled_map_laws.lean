module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Ring.Defs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_graded_completion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_tensor_coefficient

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_laurent_bounded_test_matching

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_laurent_product_test

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_laurent_test_separation

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.degreewise_bulk_coordinate_completion.degreewise_inverse_limits.coordinatewise_product.api

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.degreewise_bulk_coordinate_completion.degreewise_inverse_limits.quotient_tower.api

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_tensor_coefficient.quotient_matching.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_tensor_coefficient_public.quotientTowerCoefficientMatches
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.degreewise_bulk_coordinate_completion.degreewise_inverse_limits.scalar_sequence.api

@[expose] public section

open scoped TensorProduct

namespace HodgeAtoms.BlowupCoefficientRings

local notation "EvenIdx[" d "]" => {a : {n : ℕ // 0 < n} // Even (d a)}
local notation "OddIdx[" d "]" => {a : {n : ℕ // 0 < n} // Odd (d a)}
local notation "BulkIndex[" d "]" => ((EvenIdx[d] →₀ ℕ) × Finset OddIdx[d])
local notation "BulkPoly[" R ", " d "]" =>
  (MvPolynomial EvenIdx[d] R ⊗[R] ExteriorAlgebra R (OddIdx[d] →₀ R))
local notation "ConePoly[" R ", " S ", " M ", " d "]" =>
  ((S ⊗[R] AddMonoidAlgebra R M) ⊗[R] BulkPoly[R, d])

/-- Extend algebra laws by testing quotient representatives at sufficiently high source levels. -/
private theorem quotientTowerMapLawsOfTests
    {R P Q ι : Type} [CommRing R] [Ring P] [Ring Q] [Algebra R P] [Algebra R Q]
    {G : ℤ → Submodule R P} {H : ℤ → Submodule R Q}
    {K : ∀ w : ℤ, ℕ → Submodule R (G w)} {L : ∀ w : ℤ, ℕ → Submodule R (H w)}
    {J : ℕ → Ideal P} {I : ℕ → Ideal Q}
    {algG : ∀ c : R, algebraMap R P c ∈ G 0}
    {algH : ∀ c : R, algebraMap R Q c ∈ H 0}
    {mulG : ∀ u v (x : G u) (y : G v), (x : P) * y ∈ G (u + v)}
    {mulH : ∀ u v (x : H u) (y : H v), (x : Q) * y ∈ H (u + v)}
    (src : QuotientComponentProductData G K J algG mulG)
    (tgt : QuotientComponentProductData H L I algH mulH)
    (F : P →ₐ[R] Q) (hgraded : ∀ w (a : G w), F a.1 ∈ H w)
    (f : ∀ w, (src.quotientTower w).lim →ₗ[R] (tgt.quotientTower w).lim)
    (survives : ℕ → ι → Prop) (test : ℕ → ι → Q →ₗ[R] R)
    (hmatch : ∀ w N j t, survives N t → quotientTowerCoefficientMatches src tgt w (f w) N
      (fun a => test j t (F a.1)) (fun b => test j t b.1))
    (hvanish : ∀ w N D, ∃ m, ∀ (a : G w), a ∈ K w m →
      ∀ j t, j ≤ D → survives N t → test j t (F a.1) = 0)
    (hseparate : ∀ w N (a b : H w),
      (∀ j t, survives N t → test j t a.1 = test j t b.1) → a.1 - b.1 ∈ I N)
    (hprod : ∀ u v N j (a A : H u) (b B : H v),
      (∀ i t, i ≤ j → survives N t → test i t a.1 = test i t A.1) →
      (∀ i t, i ≤ j → survives N t → test i t b.1 = test i t B.1) →
      ∀ t, survives N t → test j t (a.1 * b.1) = test j t (A.1 * B.1)) :
    (∀ c : R, f 0 (src.scalarSequence c) = tgt.scalarSequence c) ∧
    (∀ (u v : ℤ) (x : (src.quotientTower u).lim) (y : (src.quotientTower v).lim),
      f (u + v) (src.coordinatewiseProduct u v x y) =
        tgt.coordinatewiseProduct u v (f u x) (f v y)) := by
  have lower (w : ℤ) (x : (src.quotientTower w).lim) {i m : ℕ}
      (him : i ≤ m) (a : G w)
      (ha : (src.quotientTowerLimEquiv w x).1 m = Submodule.Quotient.mk a) :
      (src.quotientTowerLimEquiv w x).1 i = Submodule.Quotient.mk a := by
    exact (src.quotientTowerLimEquiv_factor w x him).symm.trans
      ((congrArg (Submodule.factor (src.kernel_antitone w him)) ha).trans
        (Submodule.factor_mk (src.kernel_antitone w him) a))
  have matchBounded (w : ℤ) (N D : ℕ) :
      ∃ m : ℕ, ∀ (x : (src.quotientTower w).lim) (a : G w) (b : H w),
        (src.quotientTowerLimEquiv w x).1 m = Submodule.Quotient.mk a →
        (tgt.quotientTowerLimEquiv w (f w x)).1 N = Submodule.Quotient.mk b →
        ∀ j t, j ≤ D → survives N t → test j t b.1 = test j t (F a.1) := by
    obtain ⟨m, hm⟩ := hvanish w N D
    refine ⟨m, ?_⟩
    intro x a b ha hb j t hj ht
    obtain ⟨n, hn⟩ := quotientTowerCoefficientMatches_level _ _ _ _ _ _ _ (hmatch w N j t ht)
    obtain ⟨a', ha'⟩ := Submodule.Quotient.mk_surjective (K w (max m n))
      ((src.quotientTowerLimEquiv w x).1 (max m n))
    have hm' := lower w x (le_max_left m n) a' ha'.symm
    have hmem := (Submodule.Quotient.eq (K w m)).mp (hm'.symm.trans ha)
    have hzero := hm (a' - a) hmem j t hj ht
    change test j t (F ((a' : P) - (a : P))) = 0 at hzero
    rw [map_sub, map_sub, sub_eq_zero] at hzero
    exact (hn x a' b (lower w x (le_max_right m n) a' ha'.symm) hb).trans hzero
  have separate (w : ℤ) (N : ℕ) (a b : H w)
      (h : ∀ j t, survives N t → test j t a.1 = test j t b.1) :
      Submodule.Quotient.mk (p := L w N) a = Submodule.Quotient.mk b :=
    (Submodule.Quotient.eq _).mpr ((tgt.kernel_iff w N (a - b)).mpr (hseparate w N a b h))
  constructor
  · intro c
    apply (tgt.quotientTowerLimEquiv 0).injective
    apply Subtype.ext
    funext N
    obtain ⟨b, hb⟩ := Submodule.Quotient.mk_surjective (L 0 N)
      ((tgt.quotientTowerLimEquiv 0 (f 0 (src.scalarSequence c))).1 N)
    rw [← hb, tgt.quotientTowerLimEquiv_apply, tgt.scalarSequence_apply, tgt.scalar_mk]
    apply separate 0 N
    intro j t ht
    obtain ⟨L, hL⟩ := matchBounded 0 N j
    have hsrc : (src.quotientTowerLimEquiv 0 (src.scalarSequence c)).1 L =
        Submodule.Quotient.mk (⟨algebraMap R P c, algG c⟩ : G 0) := by
      rw [src.quotientTowerLimEquiv_apply, src.scalarSequence_apply, src.scalar_mk]
    have hc := hL (src.scalarSequence c) ⟨algebraMap R P c, algG c⟩ b
      hsrc hb.symm j t le_rfl ht
    simpa only [F.commutes] using hc
  · intro u v x y
    apply (tgt.quotientTowerLimEquiv (u + v)).injective
    apply Subtype.ext
    funext N
    obtain ⟨A, hA⟩ := Submodule.Quotient.mk_surjective (L u N)
      ((tgt.quotientTowerLimEquiv u (f u x)).1 N)
    obtain ⟨B, hB⟩ := Submodule.Quotient.mk_surjective (L v N)
      ((tgt.quotientTowerLimEquiv v (f v y)).1 N)
    obtain ⟨C, hC⟩ := Submodule.Quotient.mk_surjective (L (u + v) N)
      ((tgt.quotientTowerLimEquiv (u + v) (f (u + v) (src.coordinatewiseProduct u v x y))).1 N)
    rw [← hC, tgt.coordinatewiseProduct_apply, ← hA, ← hB, tgt.product_mk]
    apply separate (u + v) N
    intro j t ht
    obtain ⟨Lu, hu⟩ := matchBounded u N j
    obtain ⟨Lv, hv⟩ := matchBounded v N j
    obtain ⟨Luv, huv⟩ := matchBounded (u + v) N j
    let L := max Lu (max Lv Luv)
    obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ ((src.quotientTowerLimEquiv u x).1 L)
    obtain ⟨b, hb⟩ := Submodule.Quotient.mk_surjective _ ((src.quotientTowerLimEquiv v y).1 L)
    have hau := lower u x (le_max_left Lu _) a ha.symm
    have hbv := lower v y ((le_max_left Lv Luv).trans (le_max_right Lu _)) b hb.symm
    have hmulLevel : Luv ≤ L := (le_max_right Lv Luv).trans (le_max_right Lu _)
    have hab : (src.quotientTowerLimEquiv (u + v) (src.coordinatewiseProduct u v x y)).1 Luv =
        Submodule.Quotient.mk (⟨(a : P) * b, mulG u v a b⟩ : G (u + v)) := by
      rw [src.coordinatewiseProduct_apply, lower u x hmulLevel a ha.symm,
        lower v y hmulLevel b hb.symm, src.product_mk]
    have hleft := huv (src.coordinatewiseProduct u v x y) _ C hab hC.symm j t le_rfl ht
    rw [hleft, map_mul]
    exact hprod u v N j ⟨F a.1, hgraded u a⟩ A ⟨F b.1, hgraded v b⟩ B
      (fun i s hi hs => (hu x a A hau hA.symm i s hi hs).symm)
      (fun i s hi hs => (hv y b B hbv hB.symm i s hi hs).symm) t ht

/-- If the coefficient tests match for every degree, target level, polynomial exponent, Laurent
exponent, surviving curve position `q` with `wtTgt q < N+1`, and surviving bulk index whose
even exponents are below `N+1` when the coordinate index `a` satisfies `a ≤ N+1` and zero when
`a > N+1` and whose odd support satisfies `a ≤ N+1` with `N > 0` (index-based cutoffs as in
`cone_bulk_completion_data`, not degree-based), then the degree-zero map preserves scalar
sequences and all degreewise maps preserve coordinatewise products of quotient tower limits.
The matching predicate compares the Laurent projection of each cone tensor coefficient after
applying the algebra homomorphism with that of a target homogeneous representative, and may
choose a source quotient level separately for each coefficient test. -/
@[blueprint "cone_laurent_extend_controlled_map_laws"]
theorem coneLaurentExtendControlledMapLaws
    (R : Type) [CommRing R] (P : Type) [Ring P] [Algebra R P]
    {G : ℤ → Submodule R P} {K : ∀ w : ℤ, ℕ → Submodule R (G w)} {J : ℕ → Ideal P}
    {algG : ∀ c : R, algebraMap R P c ∈ G 0}
    {mulG : ∀ u v (x : G u) (y : G v), (x : P) * y ∈ G (u + v)}
    (src : QuotientComponentProductData G K J algG mulG)
    (degZ degA : ℤ) (hdegZ : 0 < degZ) (hdegA : degA < 0)
    (S : Type) [CommRing S] [Algebra R S] (GS : ℤ → Submodule R S)
    (laur : LaurentCompletionPresentation R degZ degA S GS)
    (d : {a : ℕ // 0 < a} → ℕ)
    (M_tgt : Type) [AddCommMonoid M_tgt] (degTgt : M_tgt →+ ℤ) (wtTgt : M_tgt →+ ℝ)
    (tgt : ConeBulkCompletionData R S GS M_tgt degTgt wtTgt d)
    (F : P →ₐ[R] ConePoly[R, S, M_tgt, d])
    (hgraded : ∀ (w : ℤ) (a : G w), F a.1 ∈ tgt.grading w)
    (f : ∀ w : ℤ, (src.quotientTower w).lim →ₗ[R]
      (tgt.quotData.quotientTower w).lim)
    (hmatch : ∀ (w : ℤ) (N j : ℕ) (k : ℤ) (q : M_tgt) (mb : BulkIndex[d]),
      wtTgt q < ((N + 1 : ℕ) : ℝ) → ((∀ a : EvenIdx[d], (a.1.1 ≤ N + 1 → mb.1 a < N + 1) ∧
        (N + 1 < a.1.1 → mb.1 a = 0)) ∧
      (∀ a ∈ mb.2, a.1.1 ≤ N + 1 ∧ 0 < N)) →
      quotientTowerCoefficientMatches src tgt.quotData w (f w) N
        (fun a : G w => laur.1.2.2 j k
          (coneTensorCoefficient (S := S) d q mb (F a.1)))
        (fun b : tgt.grading w => laur.1.2.2 j k
          (coneTensorCoefficient (S := S) d q mb b.1))) :
    (∀ c : R, f 0 (src.scalarSequence c) = tgt.quotData.scalarSequence c) ∧
    (∀ (u v : ℤ) (x : (src.quotientTower u).lim) (y : (src.quotientTower v).lim),
      f (u + v) (src.coordinatewiseProduct u v x y) =
        tgt.quotData.coordinatewiseProduct u v (f u x) (f v y)) := by
  let survives (N : ℕ) (t : ℤ × M_tgt × BulkIndex[d]) : Prop :=
    wtTgt t.2.1 < ((N + 1 : ℕ) : ℝ) ∧
      ((∀ a : EvenIdx[d], (a.1.1 ≤ N + 1 → t.2.2.1 a < N + 1) ∧
        (N + 1 < a.1.1 → t.2.2.1 a = 0)) ∧
      (∀ a ∈ t.2.2.2, a.1.1 ≤ N + 1 ∧ 0 < N))
  let test (j : ℕ) (t : ℤ × M_tgt × BulkIndex[d]) :=
    (laur.1.2.2 j t.1).comp (coneTensorCoefficient (S := S) d t.2.1 t.2.2)
  refine quotientTowerMapLawsOfTests src tgt.quotData F hgraded f survives test ?_ ?_ ?_ ?_
  · intro w N j t ht
    exact hmatch w N j t.1 t.2.1 t.2.2 ht.1 ht.2
  · intro w N D
    obtain ⟨m, hm⟩ := coneLaurentBoundedTestMatching R P src degZ degA (ne_of_lt hdegA) S GS
      laur d M_tgt degTgt wtTgt tgt w N D (fun a : G w => F a.1) (f w)
      (fun j k q mb _hj hq hmb => hmatch w N j k q mb hq hmb)
    exact ⟨m, fun a ha j t hj ht => hm a ha j t.1 t.2.1 t.2.2 hj ht.1 ht.2⟩
  · intro w N a b h
    exact coneLaurentTestSeparation R degZ degA S GS laur d M_tgt degTgt wtTgt
      tgt N a.1 b.1 (fun j k q mb hq hmb => h j (k, q, mb) ⟨hq, hmb⟩)
  · intro u v N j a A b B ha hb t ht
    exact coneLaurentProductTest R degZ degA S GS laur d M_tgt degTgt wtTgt tgt
      u v a A b B N j
      (fun i k q mb hi hq hmb => ha i (k, q, mb) hi ⟨hq, hmb⟩)
      (fun i k q mb hi hq hmb => hb i (k, q, mb) hi ⟨hq, hmb⟩) t.1 t.2.1 t.2.2 ht.1 ht.2

end HodgeAtoms.BlowupCoefficientRings
