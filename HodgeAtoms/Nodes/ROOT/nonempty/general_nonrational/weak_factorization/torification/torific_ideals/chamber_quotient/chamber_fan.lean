module

public import TauCeti.Geometry.Toric.Algebraic.Fan.Subdivision
public import TauCeti.Geometry.Toric.Algebraic.DualSemigroup.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.projective_cobordism_exists.graph_fan_exists.lower_hull
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# The fan of the quotient of an affine toric variety by a one-parameter subgroup

Let `(h j, n j)` be finitely many vectors of `ℤ × N`. A character `(d, m)` of `ℤ × N` is a pair of
an integer and an integral character of `N`; it takes the value `d * h j + m (n j)` at `(h j, n j)`.
The characters nonnegative on all vectors form the semigroup of an affine toric variety, and the
first component is the weight for the one-parameter subgroup of the first coordinate. When the
semigroup has elements of positive and of negative weight, the projections to `N` of the faces cut
out by the characters of positive weight form a fan which subdivides the projection of the cone.
-/

public section

namespace HodgeAtoms

open TauCeti.Toric

variable {N V ι : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] [Finite ι]

/-- The value of a character of `ℤ × N` at a vector, additive in the character. -/
private def charValue (h : ℤ) (n : N) : ℤ × (N →+ ℤ) →+ ℤ :=
  (AddMonoidHom.mulRight h).comp (AddMonoidHom.fst ℤ (N →+ ℤ)) +
    (AddMonoidHom.eval n).comp (AddMonoidHom.snd ℤ (N →+ ℤ))

private theorem charValue_apply (h : ℤ) (n : N) (s : ℤ × (N →+ ℤ)) :
    charValue h n s = s.1 * h + s.2 n := rfl

omit [Finite ι] in
/-- When every character is a difference of characters nonnegative on all vectors, some character
nonnegative on all vectors is positive on a given nonzero one. -/
private theorem exists_charValue_pos {i : N →+ V} (hi : IsIntegralLattice i) {h : ι → ℤ}
    {n : ι → N} (hgen : ∀ x : ℤ × (N →+ ℤ), ∃ a, (∀ j, 0 ≤ charValue (h j) (n j) a) ∧
      ∀ j, 0 ≤ charValue (h j) (n j) (a + x)) {j : ι} (hj : h j ≠ 0 ∨ n j ≠ 0) :
    ∃ a, (∀ k, 0 ≤ charValue (h k) (n k) a) ∧ 0 < charValue (h j) (n j) a := by
  have := hi.free
  have := hi.finite
  obtain ⟨x, hx⟩ : ∃ x, charValue (h j) (n j) x ≠ 0 := by
    by_cases hn : n j = 0
    · refine ⟨(1, 0), ?_⟩
      rw [charValue_apply, one_mul, AddMonoidHom.zero_apply, add_zero]
      exact hj.resolve_right (not_not.2 hn)
    · let b := Module.Free.chooseBasis ℤ N
      obtain ⟨k, hk⟩ := not_forall.1 (mt b.forall_coord_eq_zero_iff.1 hn)
      refine ⟨(0, (b.coord k).toAddMonoidHom), ?_⟩
      rw [charValue_apply, zero_mul, zero_add]
      exact hk
  obtain ⟨a, ha, hax⟩ := hgen x
  rcases (ha j).eq_or_lt with h0 | h0
  · refine ⟨a + x, hax, (hax j).lt_of_ne' ?_⟩
    rwa [map_add, ← h0, zero_add]
  · exact ⟨a, ha, h0⟩

/-- When the characters nonnegative on all vectors generate all characters and take both signs in
the first component, some character of `N` is positive on all projected vectors. -/
private theorem exists_character_pos {i : N →+ V} (hi : IsIntegralLattice i) {h : ι → ℤ}
    {n : ι → N} (hgen : ∀ x : ℤ × (N →+ ℤ), ∃ a, (∀ j, 0 ≤ charValue (h j) (n j) a) ∧
      ∀ j, 0 ≤ charValue (h j) (n j) (a + x))
    (hplus : ∃ a : ℤ × (N →+ ℤ), 0 < a.1 ∧ ∀ j, 0 ≤ charValue (h j) (n j) a)
    (hminus : ∃ a : ℤ × (N →+ ℤ), a.1 < 0 ∧ ∀ j, 0 ≤ charValue (h j) (n j) a)
    (hne : ∀ j, h j ≠ 0 ∨ n j ≠ 0) : ∃ m : N →+ ℤ, ∀ j, 0 < m (n j) := by
  classical
  have := Fintype.ofFinite ι
  choose s hs hspos using fun j => exists_charValue_pos hi hgen (hne j)
  have hsum : ∀ k, 0 < charValue (h k) (n k) (∑ j, s j) := fun k => by
    rw [map_sum]
    exact Finset.sum_pos' (fun j _ => hs j k) ⟨k, Finset.mem_univ k, hspos k⟩
  obtain ⟨a, ha1, ha2⟩ := hplus
  obtain ⟨b, hb1, hb2⟩ := hminus
  suffices H : ∃ t : ℤ × (N →+ ℤ), t.1 = 0 ∧ ∀ j, 0 < charValue (h j) (n j) t by
    obtain ⟨t, ht0, ht⟩ := H
    refine ⟨t.2, fun j => ?_⟩
    have h1 := ht j
    rwa [charValue_apply, ht0, zero_mul, zero_add] at h1
  rcases lt_trichotomy (∑ j, s j).1 0 with h0 | h0 | h0
  · refine ⟨a.1 • (∑ j, s j) + (-(∑ j, s j).1) • a, ?_, fun j => ?_⟩
    · change a.1 * (∑ j, s j).1 + -(∑ j, s j).1 * a.1 = 0
      ring
    · rw [map_add, map_zsmul, map_zsmul, smul_eq_mul, smul_eq_mul]
      exact add_pos_of_pos_of_nonneg (mul_pos ha1 (hsum j))
        (mul_nonneg (neg_nonneg.2 h0.le) (ha2 j))
  · exact ⟨_, h0, hsum⟩
  · refine ⟨(-b.1) • (∑ j, s j) + (∑ j, s j).1 • b, ?_, fun j => ?_⟩
    · change -b.1 * (∑ j, s j).1 + (∑ j, s j).1 * b.1 = 0
      ring
    · rw [map_add, map_zsmul, map_zsmul, smul_eq_mul, smul_eq_mul]
      exact add_pos_of_pos_of_nonneg (mul_pos (neg_pos.2 hb1) (hsum j))
        (mul_nonneg h0.le (hb2 j))

omit [Finite ι] in
/-- A real linear form with integral values on the lattice is an integral character there. -/
private theorem exists_character_of_integral {i : N →+ V} {m : V →ₗ[ℝ] ℝ}
    (hm : ∀ v : N, ∃ k : ℤ, m (i v) = k) : ∃ M : N →+ ℤ, ∀ v, m (i v) = M v := by
  choose k hk using hm
  refine ⟨AddMonoidHom.mk' k fun a b => ?_, hk⟩
  have h1 : ((k (a + b) : ℤ) : ℝ) = (k a + k b : ℤ) := by
    rw [← hk, map_add, map_add, hk, hk, Int.cast_add]
  exact_mod_cast h1

/-- Let `(h j, n j)` be finitely many nonzero vectors of `ℤ × N` such that every character of `ℤ × N`
is a difference of characters nonnegative on all of them, and such that some of the latter have
positive and some have negative first component. Then the `n j` span a strongly convex cone, and the
cones spanned by the `n j` with `s (h j, n j) = 0`, for the characters `s` with positive first
component which are nonnegative on all vectors, are the cones of a fan which subdivides it. -/
theorem exists_chamberFan {i : N →+ V} (hi : IsIntegralLattice i) {h : ι → ℤ} {n : ι → N}
    (hgen : ∀ x : ℤ × (N →+ ℤ), ∃ a : ℤ × (N →+ ℤ), (∀ j, 0 ≤ a.1 * h j + a.2 (n j)) ∧
      ∀ j, 0 ≤ (a + x).1 * h j + (a + x).2 (n j))
    (hplus : ∃ a : ℤ × (N →+ ℤ), 0 < a.1 ∧ ∀ j, 0 ≤ a.1 * h j + a.2 (n j))
    (hminus : ∃ a : ℤ × (N →+ ℤ), a.1 < 0 ∧ ∀ j, 0 ≤ a.1 * h j + a.2 (n j))
    (hne : ∀ j, h j ≠ 0 ∨ n j ≠ 0) :
    ∃ (hσ : IsToricCone i (PointedCone.hull ℝ (i '' Set.range n))) (Φ : Fan i),
      Φ.IsSubdivision (Fan.ofCone hi hσ) ∧
      ∀ κ, κ ∈ Φ.cones ↔ ∃ s : ℤ × (N →+ ℤ), 0 < s.1 ∧ (∀ j, 0 ≤ s.1 * h j + s.2 (n j)) ∧
        κ = PointedCone.hull ℝ (i '' (n '' {j | s.1 * h j + s.2 (n j) = 0})) := by
  obtain ⟨m, hm⟩ := exists_character_pos hi hgen hplus hminus hne
  have hpos : ∃ f : V →ₗ[ℝ] ℝ, ∀ j, 0 < f (i (n j)) :=
    ⟨hi.realCharacter m, fun j => by rw [hi.realCharacter_apply]; exact_mod_cast hm j⟩
  have hrange : i '' Set.range n = Set.range fun j => i (n j) := (Set.range_comp i n).symm
  have hσ : IsToricCone i (PointedCone.hull ℝ (i '' Set.range n)) := by
    obtain ⟨Ψ, hΨ, -⟩ := exists_lowerFaceFan_of_pos (ω := fun _ => 0) hi hpos
    refine Ψ.isToricCone ((hΨ _).2 ⟨0, fun j => le_rfl, ?_⟩)
    rw [hrange, ← Set.image_univ]
    congr 2
    exact (Set.eq_univ_of_forall fun j => rfl).symm
  obtain ⟨Φ, hΦ, hsupp⟩ := exists_lowerFaceFan_of_pos (ω := fun j => (h j : ℝ)) hi hpos
  refine ⟨hσ, Φ, ⟨fun κ hκ => ?_, ?_⟩, fun κ => ⟨fun hκ => ?_, ?_⟩⟩
  · obtain ⟨f, -, rfl⟩ := (hΦ κ).1 hκ
    refine ⟨_, (Fan.mem_ofCone_cones hi hσ).2 (PointedCone.IsFaceOf.refl _), ?_⟩
    rw [hrange]
    exact Submodule.span_mono (Set.image_subset_range _ _)
  · rw [hsupp, Fan.support_ofCone, hrange]
  · obtain ⟨f, hf, rfl⟩ := (hΦ κ).1 hκ
    obtain ⟨D, f', hD, hint, hle, heq⟩ := exists_integral_admissible hi hf
    obtain ⟨M, hM⟩ := exists_character_of_integral hint
    have hval : ∀ j, (((D : ℤ) * h j + (-M) (n j) : ℤ) : ℝ) = D * h j - f' (i (n j)) := fun j => by
      rw [hM, AddMonoidHom.neg_apply]
      push_cast
      ring
    refine ⟨((D : ℤ), -M), Int.natCast_pos.2 hD, fun j => ?_, ?_⟩
    · have h1 : (0 : ℝ) ≤ (((D : ℤ) * h j + (-M) (n j) : ℤ) : ℝ) := by
        rw [hval]
        exact sub_nonneg.2 (hle j)
      exact_mod_cast h1
    · rw [Set.image_image]
      congr 2
      ext j
      refine (heq j).symm.trans ?_
      change _ ↔ (D : ℤ) * h j + (-M) (n j) = 0
      rw [← Int.cast_inj (α := ℝ), hval, Int.cast_zero, sub_eq_zero, eq_comm]
  · rintro ⟨s, hs0, hs, rfl⟩
    have hs0' : (0 : ℝ) < s.1 := by exact_mod_cast hs0
    have hval : ∀ j, ((s.1 : ℝ)⁻¹ • hi.realCharacter (-s.2)) (i (n j)) =
        h j - (s.1 : ℝ)⁻¹ * ((s.1 * h j + s.2 (n j) : ℤ) : ℝ) := fun j => by
      rw [LinearMap.smul_apply, hi.realCharacter_apply, AddMonoidHom.neg_apply, smul_eq_mul]
      push_cast
      field_simp
      ring
    refine (hΦ _).2 ⟨(s.1 : ℝ)⁻¹ • hi.realCharacter (-s.2), fun j => ?_, ?_⟩
    · rw [hval]
      have h1 : (0 : ℝ) ≤ ((s.1 * h j + s.2 (n j) : ℤ) : ℝ) := by exact_mod_cast hs j
      exact sub_le_self _ (mul_nonneg (inv_nonneg.2 hs0'.le) h1)
    · rw [Set.image_image]
      congr 2
      ext j
      change s.1 * h j + s.2 (n j) = 0 ↔ _ = (h j : ℝ)
      rw [hval, sub_eq_self, mul_eq_zero, or_iff_right (inv_ne_zero hs0'.ne'), Int.cast_eq_zero]

/-- The integral characters nonnegative on the cone spanned by the `n j` with `s (h j, n j) = 0` are
the characters `m` such that `(0, m) + k • s` is nonnegative on all `(h j, n j)` for some `k`. -/
theorem mem_dualSemigroup_chamberCone_iff {i : N →+ V} (hi : IsIntegralLattice i) {h : ι → ℤ}
    {n : ι → N} {s : ℤ × (N →+ ℤ)} (hs : ∀ j, 0 ≤ s.1 * h j + s.2 (n j)) (m : N →+ ℤ) :
    m ∈ dualSemigroup hi (PointedCone.hull ℝ (i '' (n '' {j | s.1 * h j + s.2 (n j) = 0}))) ↔
      ∃ k : ℕ, ∀ j, 0 ≤ (k • s + (0, m)).1 * h j + (k • s + (0, m)).2 (n j) := by
  classical
  have := Fintype.ofFinite ι
  have hval : ∀ (k : ℕ) (j : ι), (k • s + (0, m)).1 * h j + (k • s + (0, m)).2 (n j) =
      k * (s.1 * h j + s.2 (n j)) + m (n j) := fun k j => by
    change charValue (h j) (n j) (k • s + (0, m)) = _
    rw [map_add, map_nsmul, nsmul_eq_mul, charValue_apply, charValue_apply, zero_mul, zero_add]
  rw [mem_dualSemigroup_hull_image]
  constructor
  · intro hm
    refine ⟨∑ j, (m (n j)).natAbs, fun j => ?_⟩
    rw [hval]
    rcases (hs j).eq_or_lt with h0 | h0
    · rw [← h0, mul_zero, zero_add]
      exact hm _ ⟨j, h0.symm, rfl⟩
    · have h1 : (m (n j)).natAbs ≤ ∑ j, (m (n j)).natAbs :=
        Finset.single_le_sum (f := fun j => (m (n j)).natAbs) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ j)
      have h2 : ((∑ j, (m (n j)).natAbs : ℕ) : ℤ) * 1 ≤
          (∑ j, (m (n j)).natAbs : ℕ) * (s.1 * h j + s.2 (n j)) :=
        mul_le_mul_of_nonneg_left h0 (Int.natCast_nonneg _)
      have h3 : ((m (n j)).natAbs : ℤ) ≤ ((∑ j, (m (n j)).natAbs : ℕ) : ℤ) := by exact_mod_cast h1
      have h4 : -(m (n j)) ≤ ((m (n j)).natAbs : ℤ) := by omega
      linarith
  · rintro ⟨k, hk⟩ _ ⟨j, hj, rfl⟩
    have h1 := hk j
    rw [hval] at h1
    rwa [show s.1 * h j + s.2 (n j) = 0 from hj, mul_zero, zero_add] at h1

end HodgeAtoms
