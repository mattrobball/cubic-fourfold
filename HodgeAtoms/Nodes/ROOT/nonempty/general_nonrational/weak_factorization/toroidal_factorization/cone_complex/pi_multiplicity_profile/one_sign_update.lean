module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.cone_pi_profile
public import TauCeti.Geometry.Toric.Algebraic.Lattice.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.cone_pi_profile.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.omitted_face_multiplicity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.profile_of_relation
import Mathlib.Tactic.Linarith

/-!
# The π-multiplicity profile after a star replacement with coefficients of one sign

Let `g` be a finite independent family in `E × ℝ` over primitive lattice vectors `n k` with relation
`∑ rₖ nₖ = 0`, and let `v` lie over a positive multiple of a primitive `x = ∑ aₖ nₖ` with
`0 ≤ aₖ < 1`, such that the `rₖ` with `aₖ ≠ 0` have one weak sign. Replacing a `g t` with `a_t > 0`
by `v` does not increase the profile (Abramovich, Matsuki, Rashid, Proposition 5.5).
-/

public section

namespace HodgeAtoms

open TauCeti.Toric

variable {N E ι : Type*} [AddCommGroup N] [AddCommGroup E] [Module ℝ E] [Fintype ι]
  {i : N →+ E} {n : ι → N} {g : ι → E × ℝ} {β r : ι → ℝ}

/-- With coefficients in `[0, 1)` and entries of one sign bounded by `R > 0`, the two-term
combinations are smaller than `R`. -/
theorem abs_mul_sub_mul_lt {p q s t R : ℝ} (hR : 0 < R) (hp0 : 0 ≤ p) (hp1 : p < 1) (hq0 : 0 ≤ q)
    (hq1 : q < 1) (hs : |s| ≤ R) (ht : |t| ≤ R)
    (hsign : p = 0 ∨ (0 ≤ s ∧ 0 ≤ t) ∨ (s ≤ 0 ∧ t ≤ 0)) : |p * t - q * s| < R := by
  have h1 : ∀ y z : ℝ, 0 ≤ y → y < 1 → 0 ≤ z → z ≤ R → 0 ≤ y * z ∧ y * z < R := by
    intro y z hy0 hy1 hz0 hz
    refine ⟨mul_nonneg hy0 hz0, ?_⟩
    calc y * z ≤ y * R := mul_le_mul_of_nonneg_left hz hy0
      _ < 1 * R := mul_lt_mul_of_pos_right hy1 hR
      _ = R := one_mul R
  rw [abs_le] at hs ht
  rcases hsign with rfl | ⟨hs0, ht0⟩ | ⟨hs0, ht0⟩
  · rw [zero_mul, zero_sub, abs_neg, abs_mul, abs_of_nonneg hq0]
    exact (h1 q |s| hq0 hq1 (abs_nonneg s) (abs_le.2 hs)).2
  · have h2 := h1 p t hp0 hp1 ht0 ht.2
    have h3 := h1 q s hq0 hq1 hs0 hs.2
    rw [abs_lt]
    constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]
  · have h2 := h1 p (-t) hp0 hp1 (by linarith) (by linarith [ht.1])
    have h3 := h1 q (-s) hq0 hq1 (by linarith) (by linarith [hs.1])
    rw [abs_lt]
    constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]

/-- Replacing a generator by a vector over a primitive lattice vector with coefficients in `[0, 1)`
whose support has relation coefficients of one weak sign does not increase the profile, and
decreases it if a face omitting a generator outside the support has the largest π-multiplicity. -/
@[blueprint "cone_pi_profile_update_le_of_one_sign"]
theorem conePiProfile_update_le_of_one_sign [DecidableEq ι] (hi : IsIntegralLattice i)
    (hg : LinearIndependent ℝ g) (hn : ∀ k, TauCeti.IsPrimitive (n k)) (hβ : ∀ k, 0 < β k)
    (hgn : ∀ k, i (n k) = β k • (g k).1) (hr : ∑ k, r k • i (n k) = 0) (hr0 : r ≠ 0)
    {t : ι} {v : E × ℝ} {x : N} {b : ℝ} {a : ι → ℝ} (hx : TauCeti.IsPrimitive x) (hb : 0 < b)
    (hxv : i x = b • v.1) (hxa : i x = ∑ k, a k • i (n k)) (ha0 : ∀ k, 0 ≤ a k)
    (ha1 : ∀ k, a k < 1) (hat : a t ≠ 0)
    (hsign : (∀ k, a k ≠ 0 → 0 ≤ r k) ∨ ∀ k, a k ≠ 0 → r k ≤ 0)
    (hgv : LinearIndependent ℝ (Function.update g t v))
    (hs : (PointedCone.hull ℝ (Set.range g)).IsSimplicial)
    (hs' : (PointedCone.hull ℝ (Set.range (Function.update g t v))).IsSimplicial) :
    conePiProfile i (PointedCone.hull ℝ (Set.range (Function.update g t v))) hs' ≤
        conePiProfile i (PointedCone.hull ℝ (Set.range g)) hs ∧
      ((∃ j, j ≠ t ∧ piMultiplicity i (PointedCone.hull ℝ (g '' {k | k ≠ j})) =
          piTopMultiplicity i (PointedCone.hull ℝ (Set.range g))) →
        conePiProfile i (PointedCone.hull ℝ (Set.range (Function.update g t v))) hs' <
          conePiProfile i (PointedCone.hull ℝ (Set.range g)) hs) := by
  obtain ⟨C, hC, hCr⟩ := exists_piMultiplicity_omit_eq hi hg hn hβ hgn hr hr0
  obtain ⟨hle, p, hp, hptop⟩ :=
    piMultiplicity_omit_le_piTopMultiplicity_and_exists_eq hi hg hn hβ hgn hr hr0
  have hup := piMultiplicity_omit_update_eq hi hg hn hβ hgn hr hr0 hCr hx hb hxv hxa hat hgv
  obtain ⟨hn', hβ', hgn', hr', hr'0⟩ := relation_update hn hβ hgn hr hr0 hx hb hxv hxa hat
    (r' := fun k => if k = t then -r t else a k * r t - a t * r k) (by simp)
    (fun k hk => by simp [hk])
  obtain ⟨hle', p', hp', hptop'⟩ :=
    piMultiplicity_omit_le_piTopMultiplicity_and_exists_eq hi hgv hn' hβ' hgn' hr' hr'0
  have hd : IsPiDependent (PointedCone.hull ℝ (Set.range g)) := by
    rw [← Set.image_univ]
    exact isPiDependent_omit_of_relation hg hβ hgn hr hr0 fun k _ => Set.mem_univ k
  have hd' : IsPiDependent (PointedCone.hull ℝ (Set.range (Function.update g t v))) := by
    rw [← Set.image_univ]
    exact isPiDependent_omit_of_relation hgv hβ' hgn' hr' hr'0 fun k _ => Set.mem_univ k
  have hcount := piTopCount_hull_range hi hg hn hβ hgn hr hr0
  have hcount' := piTopCount_hull_range hi hgv hn' hβ' hgn' hr' hr'0
  have hcirc := finrank_piCircuit_hull_range hg hβ hgn hr hr0 hs hd
  set top := piTopMultiplicity i (PointedCone.hull ℝ (Set.range g)) with htop
  set top' := piTopMultiplicity i (PointedCone.hull ℝ (Set.range (Function.update g t v)))
    with htop'
  -- the coefficients of the relation are bounded by that of a face of largest multiplicity
  have hR : 0 < |r p| := abs_pos.2 hp
  have htopR : (top : ℝ) = C * |r p| := by rw [← hptop, hCr p]
  have hbound : ∀ k, |r k| ≤ |r p| := fun k => by
    have h : (piMultiplicity i (PointedCone.hull ℝ (g '' {l | l ≠ k})) : ℝ) ≤ top :=
      Nat.cast_le.2 (hle k)
    rw [hCr k, htopR] at h
    exact le_of_mul_le_mul_left h hC
  -- the faces containing the new generator have smaller multiplicity
  have hnew : ∀ j, j ≠ t →
      piMultiplicity i (PointedCone.hull ℝ (Function.update g t v '' {k | k ≠ j})) < top := by
    intro j hj
    have h := hup j
    rw [ite_eq_right hj] at h
    have hlt : |a j * r t - a t * r j| < |r p| := by
      refine abs_mul_sub_mul_lt hR (ha0 j) (ha1 j) (ha0 t) (ha1 t) (hbound j) (hbound t) ?_
      by_cases hj0 : a j = 0
      · exact Or.inl hj0
      · exact Or.inr (hsign.imp (fun h => ⟨h j hj0, h t hat⟩) fun h => ⟨h j hj0, h t hat⟩)
    have h2 : (piMultiplicity i (PointedCone.hull ℝ (Function.update g t v '' {k | k ≠ j})) : ℝ) <
        top := by
      rw [h, htopR]
      exact mul_lt_mul_of_pos_left hlt hC
    exact Nat.cast_lt.1 h2
  -- the face omitting the new generator is an old face
  have hold : piMultiplicity i (PointedCone.hull ℝ (Function.update g t v '' {k | k ≠ t})) =
      piMultiplicity i (PointedCone.hull ℝ (g '' {k | k ≠ t})) := by
    have himg : Function.update g t v '' {k | k ≠ t} = g '' {k | k ≠ t} :=
      Set.image_congr fun k hk => Function.update_of_ne hk _ _
    rw [himg]
  have htople : top' ≤ top := by
    by_cases hpt : p' = t
    · rw [← hptop', hpt, hold]; exact hle t
    · rw [← hptop']; exact (hnew p' hpt).le
  rcases htople.lt_or_eq with hlt | heq
  · have h := conePiProfile_lt_of_piTopMultiplicity_lt hs hs' hd hd' hlt
    exact ⟨h.le, fun _ => h⟩
  have hpt : p' = t := by
    by_contra hpt
    exact (hnew p' hpt).ne (hptop'.trans heq)
  have hcount1 : piTopCount i (PointedCone.hull ℝ (Set.range (Function.update g t v))) ≤ 1 := by
    rw [hcount']
    refine (Set.ncard_le_ncard (t := {t}) (fun j hj => ?_) (Set.finite_singleton t)).trans
      (Set.ncard_singleton t).le
    by_contra hjt
    exact (hnew j hjt).ne ((show _ = _ from hj).trans heq)
  refine ⟨conePiProfile_le_of_piTopCount_le_one hs hs' hd hd' heq hcount1, ?_⟩
  rintro ⟨j, hj0, hj⟩
  have hjt : j ≠ t := hj0
  have htt : piMultiplicity i (PointedCone.hull ℝ (g '' {k | k ≠ t})) = top := by
    rw [hpt] at hptop'
    rw [← hold]
    exact hptop'.trans heq
  refine conePiProfile_lt_of_piTopMultiplicity_eq hs hs' hd hd' heq ?_ ?_ (Or.inl hcount1)
  · rw [hcount, ← Set.ncard_pair hjt]
    refine Set.ncard_le_ncard ?_ (Set.toFinite _)
    rintro k (rfl | rfl)
    · exact hj
    · exact htt
  · rw [hcirc]
    exact (Set.ncard_pos (Set.toFinite _)).2 ⟨p, hp⟩

end HodgeAtoms
