module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.cone_pi_profile
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.one_sided
public import TauCeti.Geometry.Toric.Algebraic.Lattice.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.circuit_center_update
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.cone_multiplicity.hull_range
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.cone_pi_profile.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.omitted_face_multiplicity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.one_sign_update
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.profile_of_relation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.rational_star_subdivision.maximal_cone
import TauCeti.Geometry.Convex.Cone.Face.Simplicial
import Mathlib.Tactic.Linarith

/-!
# The pieces of a cone under a star subdivision

Let `η` be spanned by a finite independent family `g` in `E × ℝ`. A star subdivision replaces one
generator by a new vector `v`. If `v` is the center of the circuit of `η` on a suitable side, or
lies over a lattice point of the half-open parallelepiped of a face on one side, every piece has
at most the profile of `η`, and at most one piece reaches it (Abramovich, Matsuki, Rashid,
arXiv:math/9803126v2, Propositions 5.5 and 5.9).
-/

public section

namespace HodgeAtoms

open TauCeti.Toric

variable {N E ι : Type*} [AddCommGroup N] [AddCommGroup E] [Module ℝ E] [Fintype ι]
  {i : N →+ E} {n : ι → N} {g : ι → E × ℝ} {β r : ι → ℝ}

/-- A face is on one side exactly when the coefficients of the relation at its generators have one
weak sign. -/
theorem isOneSided_iff_of_relation (hg : LinearIndependent ℝ g) (hβ : ∀ k, 0 < β k)
    (hgn : ∀ k, i (n k) = β k • (g k).1) (hr : ∑ k, r k • i (n k) = 0) (hr0 : r ≠ 0)
    {τ : PointedCone ℝ (E × ℝ)} :
    IsOneSided (PointedCone.hull ℝ (Set.range g)) τ ↔
      (∀ k, g k ∈ τ → 0 ≤ r k) ∨ ∀ k, g k ∈ τ → r k ≤ 0 := by
  have hH := height_ne_zero_of_relation hg hβ hgn hr hr0
  have hsum := sum_smul_generators_of_relation hgn hr
  set H := ∑ k, r k * β k * (g k).2 with hHdef
  have hs : ∑ k, (H⁻¹ * (r k * β k)) • g k = (0, 1) := by
    simp only [mul_smul H⁻¹, ← Finset.smul_sum]
    rw [hsum]
    exact Prod.ext (smul_zero _) (inv_mul_cancel₀ hH)
  have hpos : 0 < H → ∀ k, (0 ≤ H⁻¹ * (r k * β k) ↔ 0 ≤ r k) ∧
      (H⁻¹ * (r k * β k) ≤ 0 ↔ r k ≤ 0) := by
    intro h k
    have h1 := inv_pos.2 h
    constructor
    · rw [mul_nonneg_iff_of_pos_left h1, mul_nonneg_iff_of_pos_right (hβ k)]
    · rw [← not_lt, ← not_lt, mul_pos_iff_of_pos_left h1, mul_pos_iff_of_pos_right (hβ k)]
  have hneg : H < 0 → ∀ k, (0 ≤ H⁻¹ * (r k * β k) ↔ r k ≤ 0) ∧
      (H⁻¹ * (r k * β k) ≤ 0 ↔ 0 ≤ r k) := by
    intro h k
    have h1 : 0 < -H⁻¹ := neg_pos.2 (inv_lt_zero.2 h)
    have e : H⁻¹ * (r k * β k) = -(-H⁻¹ * (r k * β k)) := by ring
    rw [e]
    constructor
    · rw [neg_nonneg, ← not_lt, ← not_lt, mul_pos_iff_of_pos_left h1,
        mul_pos_iff_of_pos_right (hβ k)]
    · rw [neg_nonpos, mul_nonneg_iff_of_pos_left h1, mul_nonneg_iff_of_pos_right (hβ k)]
  constructor
  · intro h
    rcases lt_or_gt_of_ne hH with hH | hH
    · exact (h.sign hg rfl hs).symm.imp (fun h k hk => ((hneg hH k).2).1 (h k hk))
        fun h k hk => ((hneg hH k).1).1 (h k hk)
    · exact (h.sign hg rfl hs).imp (fun h k hk => ((hpos hH k).1).1 (h k hk))
        fun h k hk => ((hpos hH k).2).1 (h k hk)
  · intro h
    refine isOneSided_of_sign hg rfl hs ?_
    rcases lt_or_gt_of_ne hH with hH | hH
    · exact h.symm.imp (fun h k hk => ((hneg hH k).1).2 (h k hk))
        fun h k hk => ((hneg hH k).2).2 (h k hk)
    · exact h.imp (fun h k hk => ((hpos hH k).1).2 (h k hk))
        fun h k hk => ((hpos hH k).2).2 (h k hk)

/-- The largest π-multiplicity is the first entry of the profile. -/
theorem piTopMultiplicity_eq_of_conePiProfile_eq {η η' : PointedCone ℝ (E × ℝ)}
    (hs : η.IsSimplicial) (hs' : η'.IsSimplicial) (hd : IsPiDependent η) (hd' : IsPiDependent η')
    (h : conePiProfile i η' hs' = conePiProfile i η hs) :
    piTopMultiplicity i η' = piTopMultiplicity i η := by
  rw [conePiProfile_of_isPiDependent hs hd, conePiProfile_of_isPiDependent hs' hd'] at h
  exact congrArg (fun p => (ofLex p).1) h

/-- The pieces of a star subdivision at a circuit center. Every piece has at most the profile of the
cone. If the piece omitting `g t` reaches it, then `t` is the only index with `r_t = -R`, and the
old face omitting `g t` has the largest π-multiplicity of the piece and is on one side in it. -/
theorem conePiProfile_center_piece [DecidableEq ι] (hi : IsIntegralLattice i)
    (hg : LinearIndependent ℝ g) (hn : ∀ k, TauCeti.IsPrimitive (n k)) (hβ : ∀ k, 0 < β k)
    (hgn : ∀ k, i (n k) = β k • (g k).1) (hr : ∑ k, r k • i (n k) = 0)
    {t : ι} (hrt0 : r t ≠ 0) {R : ℝ} (hR : ∀ k, |r k| ≤ R) (hRe : ∃ k, |r k| = R)
    (hside : (∀ k, r k ≠ R) ∨
      (∃ k, r k = -R) ∧ (∃ k, r k = R) ∧ ∀ t, ∃ k, k ≠ t ∧ 0 < r k)
    {v : E × ℝ} {x : N} {b e : ℝ} (hx : TauCeti.IsPrimitive x) (hb : 0 < b)
    (hxv : i x = b • v.1) (he : 1 ≤ e)
    (hxa : i x = ∑ k, (if r k < 0 then e⁻¹ else 0) • i (n k))
    (hgv : LinearIndependent ℝ (Function.update g t v))
    (hs : (PointedCone.hull ℝ (Set.range g)).IsSimplicial)
    (hs' : (PointedCone.hull ℝ (Set.range (Function.update g t v))).IsSimplicial) :
    conePiProfile i (PointedCone.hull ℝ (Set.range (Function.update g t v))) hs' ≤
        conePiProfile i (PointedCone.hull ℝ (Set.range g)) hs ∧
      (conePiProfile i (PointedCone.hull ℝ (Set.range (Function.update g t v))) hs' =
          conePiProfile i (PointedCone.hull ℝ (Set.range g)) hs →
        (∀ s, r s = -R → s = t) ∧ r t = -R ∧
        ¬ IsPiDependent (PointedCone.hull ℝ (g '' {k | k ≠ t})) ∧
        piMultiplicity i (PointedCone.hull ℝ (g '' {k | k ≠ t})) =
          piTopMultiplicity i (PointedCone.hull ℝ (Set.range (Function.update g t v))) ∧
        IsOneSided (PointedCone.hull ℝ (Set.range (Function.update g t v)))
          (PointedCone.hull ℝ (g '' {k | k ≠ t}))) := by
  have hr0 : r ≠ 0 := fun h => hrt0 (congrFun h t)
  have hρ0 : 0 < e⁻¹ := inv_pos.2 (lt_of_lt_of_le one_pos he)
  obtain ⟨h1, h2⟩ := conePiProfile_center_update hi hg hn hβ hgn hr hrt0 hR hRe hside hx hb hxv he
    hxa hgv hs hs'
  by_cases hex : r t = -R ∧ ∀ s, r s = -R → s = t
  swap
  · exact ⟨(h1 hex).le, fun h => absurd h (h1 hex).ne⟩
  refine ⟨h2 hex, fun heq => ⟨hex.2, hex.1, not_isPiDependent_omit_of_relation hg hβ hgn hr hrt0,
    ?_, ?_⟩⟩
  · -- the omitted face has the largest multiplicity
    obtain ⟨a', ha't, hxa', ha'eq⟩ := exists_coeff_ne_zero_of_relation hr hrt0 hxa
    obtain ⟨hn', hβ', hgn', hr', hr'0⟩ := relation_update hn hβ hgn hr hr0 hx hb hxv hxa' ha't
      (r' := fun k => if k = t then -r t else a' k * r t - a' t * r k) (by simp)
      (fun k hk => by simp [hk])
    have hd : IsPiDependent (PointedCone.hull ℝ (Set.range g)) := by
      rw [← Set.image_univ]
      exact isPiDependent_omit_of_relation hg hβ hgn hr hr0 fun k _ => Set.mem_univ k
    have hd' : IsPiDependent (PointedCone.hull ℝ (Set.range (Function.update g t v))) := by
      rw [← Set.image_univ]
      exact isPiDependent_omit_of_relation hgv hβ' hgn' hr' hr'0 fun k _ => Set.mem_univ k
    rw [piTopMultiplicity_eq_of_conePiProfile_eq hs hs' hd hd' heq]
    obtain ⟨C, hC, hCr⟩ := exists_piMultiplicity_omit_eq hi hg hn hβ hgn hr hr0
    obtain ⟨hle, p, -, hptop⟩ :=
      piMultiplicity_omit_le_piTopMultiplicity_and_exists_eq hi hg hn hβ hgn hr hr0
    refine le_antisymm (hle t) ?_
    rw [← hptop]
    refine (Nat.cast_le (α := ℝ)).1 ?_
    rw [hCr p, hCr t]
    refine mul_le_mul_of_nonneg_left ((hR p).trans ?_) hC.le
    rw [hex.1, abs_neg]
    exact le_abs_self R
  · -- and is on one side
    obtain ⟨a', ha't, hxa', ha'eq⟩ := exists_coeff_ne_zero_of_relation hr hrt0 hxa
    obtain ⟨r', hr't, hr'ne⟩ : ∃ r' : ι → ℝ, r' t = -r t ∧ ∀ k, k ≠ t →
        r' k = a' k * r t - a' t * r k :=
      ⟨fun k => if k = t then -r t else a' k * r t - a' t * r k, by simp,
        fun k hk => by simp [hk]⟩
    obtain ⟨hn', hβ', hgn', hr', hr'0⟩ := relation_update hn hβ hgn hr hr0 hx hb hxv hxa' ha't
      hr't hr'ne
    refine (isOneSided_iff_of_relation hgv hβ' hgn' hr' hr'0).2 (Or.inr fun k hk => ?_)
    have hR0 : 0 < R := lt_of_lt_of_le (abs_pos.2 hrt0) (hR t)
    have hrtn : r t < 0 := by rw [hex.1]; linarith
    by_cases hkt : k = t
    · -- the new generator is not in the omitted face
      exfalso
      subst hkt
      rw [Function.update_self] at hk
      have h3 : v ∈ PointedCone.hull ℝ (Function.update g k v '' {l | l ≠ k}) := by
        have himg : Function.update g k v '' {l | l ≠ k} = g '' {l | l ≠ k} :=
          Set.image_congr fun l hl => Function.update_of_ne hl _ _
        rwa [himg]
      have h4 : Function.update g k v k ∈
          PointedCone.hull ℝ (Function.update g k v '' {l | l ≠ k}) := by
        rwa [Function.update_self]
      exact (PointedCone.apply_mem_hull_image_iff hgv).1 h4 rfl
    · rw [hr'ne k hkt, ha'eq k, ite_eq_left hrtn, hex.1]
      by_cases hk0 : r k < 0
      · rw [ite_eq_left hk0]
        have h5 := (abs_le.1 (hR k)).1
        nlinarith
      · rw [ite_eq_right hk0, zero_mul, zero_sub]
        exact neg_nonpos.2 (mul_nonneg hρ0.le (not_lt.1 hk0))

/-- The pieces of a π-dependent cone under a star subdivision at a lattice point of the half-open
parallelepiped of a face `τ` on one side. Every piece has at most the profile of the cone; if a
piece reaches it, the only face of largest π-multiplicity omits its replaced generator; and no
piece reaches it if a π-independent face of largest π-multiplicity contains `τ`. -/
theorem conePiProfile_one_sided_piece [DecidableEq ι] (hi : IsIntegralLattice i)
    (hg : LinearIndependent ℝ g) (hn : ∀ k, TauCeti.IsPrimitive (n k)) (hβ : ∀ k, 0 < β k)
    (hgn : ∀ k, i (n k) = β k • (g k).1) (hr : ∑ k, r k • i (n k) = 0) (hr0 : r ≠ 0)
    {t : ι} {v : E × ℝ} {x : N} {b : ℝ} {a : ι → ℝ} (hx : TauCeti.IsPrimitive x) (hb : 0 < b)
    (hxv : i x = b • v.1) (hxa : i x = ∑ k, a k • i (n k)) (ha0 : ∀ k, 0 ≤ a k)
    (ha1 : ∀ k, a k < 1) (hat : a t ≠ 0) {τ : PointedCone ℝ (E × ℝ)}
    (haτ : ∀ k, a k ≠ 0 → g k ∈ τ) (hτ : IsOneSided (PointedCone.hull ℝ (Set.range g)) τ)
    (hgv : LinearIndependent ℝ (Function.update g t v))
    (hs : (PointedCone.hull ℝ (Set.range g)).IsSimplicial)
    (hs' : (PointedCone.hull ℝ (Set.range (Function.update g t v))).IsSimplicial) :
    conePiProfile i (PointedCone.hull ℝ (Set.range (Function.update g t v))) hs' ≤
        conePiProfile i (PointedCone.hull ℝ (Set.range g)) hs ∧
      (conePiProfile i (PointedCone.hull ℝ (Set.range (Function.update g t v))) hs' =
          conePiProfile i (PointedCone.hull ℝ (Set.range g)) hs →
        ∀ j, piMultiplicity i (PointedCone.hull ℝ (g '' {k | k ≠ j})) =
          piTopMultiplicity i (PointedCone.hull ℝ (Set.range g)) → j = t) ∧
      ((∃ F : PointedCone ℝ (E × ℝ), F.IsFaceOf (PointedCone.hull ℝ (Set.range g)) ∧
          ¬ IsPiDependent F ∧ τ ≤ F ∧
          piMultiplicity i F = piTopMultiplicity i (PointedCone.hull ℝ (Set.range g))) →
        conePiProfile i (PointedCone.hull ℝ (Set.range (Function.update g t v))) hs' <
          conePiProfile i (PointedCone.hull ℝ (Set.range g)) hs) := by
  have hsign := (isOneSided_iff_of_relation hg hβ hgn hr hr0).1 hτ
  obtain ⟨h1, h2⟩ := conePiProfile_update_le_of_one_sign hi hg hn hβ hgn hr hr0 hx hb hxv hxa ha0
    ha1 hat (hsign.imp (fun h k hk => h k (haτ k hk)) fun h k hk => h k (haτ k hk)) hgv hs hs'
  refine ⟨h1, fun heq j hj => ?_, ?_⟩
  · by_contra hjt
    exact (h2 ⟨j, hjt, hj⟩).ne heq
  · rintro ⟨F, hF, hFi, hτF, hFtop⟩
    obtain ⟨j, hj, hjF, -⟩ := exists_le_omit_of_not_isPiDependent hg hβ hgn hr hr0 hF hFi
    refine h2 ⟨j, fun hjt => hjF (hτF (haτ j (hjt ▸ hat))), le_antisymm ?_ ?_⟩
    · exact (piMultiplicity_omit_le_piTopMultiplicity_and_exists_eq hi hg hn hβ hgn hr hr0).1 j
    · rw [← hFtop]
      exact piMultiplicity_le_omit hi hg hn hβ hgn hr hj hF hjF

/-- The pieces of a π-independent cone under a star subdivision at a lattice point of the half-open
parallelepiped of a face have smaller profile. -/
theorem conePiProfile_independent_piece [DecidableEq ι] (hi : IsIntegralLattice i)
    (hn : ∀ k, TauCeti.IsPrimitive (n k)) (hβ : ∀ k, 0 < β k)
    (hgn : ∀ k, i (n k) = β k • (g k).1) (hli : LinearIndependent ℝ fun k => i (n k))
    {t : ι} {v : E × ℝ} {x : N} {b : ℝ} {a : ι → ℝ} (hx : TauCeti.IsPrimitive x) (hb : 0 < b)
    (hxv : i x = b • v.1) (hxa : i x = ∑ k, a k • i (n k)) (ha0 : 0 ≤ a t) (ha1 : a t < 1)
    (hat : a t ≠ 0)
    (hd : ¬ IsPiDependent (PointedCone.hull ℝ (Set.range g)))
    (hd' : ¬ IsPiDependent (PointedCone.hull ℝ (Set.range (Function.update g t v))))
    (hs : (PointedCone.hull ℝ (Set.range g)).IsSimplicial)
    (hs' : (PointedCone.hull ℝ (Set.range (Function.update g t v))).IsSimplicial) :
    conePiProfile i (PointedCone.hull ℝ (Set.range (Function.update g t v))) hs' <
      conePiProfile i (PointedCone.hull ℝ (Set.range g)) hs := by
  rw [conePiProfile_of_not_isPiDependent hs hd, conePiProfile_of_not_isPiDependent hs' hd']
  refine Prod.Lex.toLex_lt_toLex.2 (Or.inl ?_)
  have h1 : piMultiplicity i (PointedCone.hull ℝ (Set.range g)) =
      coneMultiplicity i (PointedCone.hull ℝ (Set.range fun k => i (n k))) :=
    piMultiplicity_hull_range hli hβ hgn
  have h2 : piMultiplicity i (PointedCone.hull ℝ (Set.range (Function.update g t v))) =
      coneMultiplicity i (PointedCone.hull ℝ (Set.range fun k => i (Function.update n t x k))) := by
    have hli' : LinearIndependent ℝ fun k => i (Function.update n t x k) := by
      have h := linearIndependent_update_of_relInt hli hxa hat
      convert h using 1
      funext k
      by_cases hk : k = t
      · subst hk; simp only [Function.update_self]
      · simp only [Function.update_of_ne hk]
    refine piMultiplicity_hull_range hli' (β := Function.update β t b) (fun k => ?_) fun k => ?_
    · by_cases hk : k = t
      · subst hk; rwa [Function.update_self]
      · rw [Function.update_of_ne hk]; exact hβ k
    · by_cases hk : k = t
      · subst hk; simpa only [Function.update_self] using hxv
      · simpa only [Function.update_of_ne hk] using hgn k
  have h3 := coneMultiplicity_hull_range_update hi hn hli t hx hxa hat
  have h4 := coneMultiplicity_hull_range_pos hi hn hli
  rw [h1, h2]
  refine (Nat.cast_lt (α := ℝ)).1 ?_
  rw [h3, abs_of_nonneg ha0]
  exact mul_lt_of_lt_one_left (Nat.cast_pos.2 h4) ha1

end HodgeAtoms
