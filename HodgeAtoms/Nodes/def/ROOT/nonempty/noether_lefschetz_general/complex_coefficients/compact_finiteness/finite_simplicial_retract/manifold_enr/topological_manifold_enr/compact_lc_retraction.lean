module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Homotopy.LocallyContractible
public import Mathlib.Topology.CWComplex.Classical.Subcomplex
public import Mathlib.Analysis.BoxIntegral.Box.Basic
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients.compact_finiteness.finite_simplicial_retract.manifold_enr.topological_manifold_enr.compact_lc_retraction.shrinking_cw_decomposition.variable_scale_whitney_cover.whitney_cube_core.pointwise_selection.dyadic_parent_geometry
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients.compact_finiteness.finite_simplicial_retract.manifold_enr.topological_manifold_enr.compact_lc_retraction.shrinking_cw_decomposition.variable_scale_whitney_cover.whitney_cube_core.pointwise_selection.maximal_admissible_through_point
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients.compact_finiteness.finite_simplicial_retract.manifold_enr.topological_manifold_enr.compact_lc_retraction.shrinking_cw_decomposition.variable_scale_whitney_cover.whitney_cube_core.pointwise_selection.maximal_admissible_disjoint
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients.compact_finiteness.finite_simplicial_retract.manifold_enr.topological_manifold_enr.compact_lc_retraction.skeleton_by_skeleton_assembly.maximal_controlled_cell_extensions
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients.compact_finiteness.finite_simplicial_retract.manifold_enr.topological_manifold_enr.compact_lc_retraction.skeleton_by_skeleton_assembly.shrinking_cells_give_neighborhood_control
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients.compact_finiteness.finite_simplicial_retract.manifold_enr.topological_manifold_enr.compact_lc_retractionChild1
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_coefficients.compact_finiteness.finite_simplicial_retract.manifold_enr.topological_manifold_enr.compact_lc_retractionChild2

/-!
# Compact locally contractible Euclidean sets are neighborhood retracts

Hatcher, Algebraic Topology, Appendix A, Theorem A.7 constructs a CW structure on the
complement with cells shrinking toward the compact set, extends over cells skeleton by
skeleton, and uses that shrinking to prove continuity at the compact set.
-/

public section

open Set Metric Filter

namespace HodgeAtoms

@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.complex_coefficients.compact_finiteness.finite_simplicial_retract.manifold_enr.topological_manifold_enr.compact_lc_retraction.shrinking_cw_decomposition.variable_scale_whitney_cover.whitney_cube_core.pointwise_selection"]
theorem exists_whitney_pointwise_selection
    (n : ℕ) (A : Set (EuclideanSpace ℝ (Fin n))) (hA : IsCompact A)
    (hAne : A.Nonempty) (hAc : Aᶜ.Nonempty) :
    ∃ Q : ℕ → Set (EuclideanSpace ℝ (Fin n)),
      ∃ c : ℕ → EuclideanSpace ℝ (Fin n),
        ∃ r : ℕ → ℝ,
          (∀ i, IsClosed (Q i) ∧
            (Q i = ∅ ∨
              (0 < r i ∧
                Q i = {x : EuclideanSpace ℝ (Fin n) |
                  ∀ j : Fin n, |x j - c i j| ≤ r i}))) ∧
          (∀ i, Q i ⊆ Aᶜ) ∧
          (∀ x : EuclideanSpace ℝ (Fin n), x ∉ A → ∃ i, x ∈ Q i) ∧
          (∀ i j, i ≠ j → Disjoint (interior (Q i)) (interior (Q j))) ∧
          (∀ i, Q i ≠ ∅ →
            (∀ x ∈ Q i, ∀ a : A, Metric.diam (Q i) ≤ Dist.dist x a.1) ∧
            ∃ x ∈ Q i, ∃ a : A, Dist.dist x a.1 ≤ 4 * Metric.diam (Q i)) := by
  classical
  cases n with
  | zero =>
      obtain ⟨a, ha⟩ := hAne
      obtain ⟨b, hb⟩ := hAc
      have hab : a = b := by
        ext j
        exact Fin.elim0 j
      exact False.elim (hb (hab ▸ ha))
  | succ m =>
      let n := m + 1
      have hn : 0 < n := Nat.succ_pos m
      let I := ℤ × (Fin n → ℤ)
      let B : I → BoxIntegral.Box (Fin n) := fun p =>
        ⟨fun j => (p.2 j : ℝ) * (2 : ℝ) ^ p.1,
          fun j => ((p.2 j : ℝ) + 1) * (2 : ℝ) ^ p.1,
          fun j => by
            have hs : 0 < (2 : ℝ) ^ p.1 := zpow_pos (by norm_num) _
            nlinarith⟩
      have hLower : ∀ p j, (B p).lower j = (p.2 j : ℝ) * (2 : ℝ) ^ p.1 := fun _ _ => rfl
      have hUpper : ∀ p j, (B p).upper j = ((p.2 j : ℝ) + 1) * (2 : ℝ) ^ p.1 := fun _ _ => rfl
      let D : I → Set (EuclideanSpace ℝ (Fin n)) := fun p => WithLp.ofLp ⁻¹' BoxIntegral.Box.Icc (B p)
      let parent : I → I := fun p => (p.1 + 1, fun j => p.2 j / 2)
      let admissible : I → Prop := fun p => ∀ y ∈ D p, ∀ a : A, Metric.diam (D p) ≤ dist y a.1
      let good : I → Prop := fun p => admissible p ∧ ¬ admissible (parent p)
      let center : I → EuclideanSpace ℝ (Fin n) := fun p => WithLp.toLp 2 (fun j => ((p.2 j : ℝ) + 1 / 2) * (2 : ℝ) ^ p.1)
      let radius : I → ℝ := fun p => (2 : ℝ) ^ p.1 / 2
      have hGeometry : ∀ p, 0 < Metric.diam (D p) ∧ D p ⊆ D (parent p) ∧ Metric.diam (D (parent p)) = 2 * Metric.diam (D p) :=
        whitney_dyadic_parent_geometry n hn B hLower hUpper
      have hCompact (p : I) : IsCompact (D p) :=
        (PiLp.homeomorph 2 (fun _ : Fin n => ℝ)).isClosedEmbedding.isCompact_preimage (B p).isCompact_Icc
      have hShape (p : I) : D p = {x : EuclideanSpace ℝ (Fin n) | ∀ j : Fin n, |x j - center p j| ≤ radius p} := by
        ext x
        change ((B p).lower ≤ WithLp.ofLp x ∧ WithLp.ofLp x ≤ (B p).upper) ↔ _
        simp only [Pi.le_def, hLower, hUpper]
        constructor
        · rintro ⟨hl, hu⟩ j
          change |x j - ((p.2 j : ℝ) + 1 / 2) * (2 : ℝ) ^ p.1| ≤
            (2 : ℝ) ^ p.1 / 2
          rw [abs_le]
          constructor <;> linarith [hl j, hu j]
        · intro h
          constructor <;> intro j
          all_goals
            have hj := h j
            change |x j - ((p.2 j : ℝ) + 1 / 2) * (2 : ℝ) ^ p.1| ≤
              (2 : ℝ) ^ p.1 / 2 at hj
            rw [abs_le] at hj
            linarith [hj.1, hj.2]
      have hRadius (p : I) : 0 < radius p := div_pos (zpow_pos (by norm_num) _) (by norm_num)
      have hCenter (p : I) : center p ∈ D p := by
        rw [hShape]
        intro j
        simpa only [sub_self, abs_zero] using (hRadius p).le
      have hContained (p : I) (hp : good p) : D p ⊆ Aᶜ := by
        intro x hx hxa
        have h := hp.1 x hx ⟨x, hxa⟩
        simp only [dist_self] at h
        exact (not_le_of_gt (hGeometry p).1) h
      have hNear (p : I) (hp : good p) : ∃ x ∈ D p, ∃ a : A, dist x a.1 ≤ 4 * Metric.diam (D p) := by
        have hbad : ¬ ∀ y ∈ D (parent p), ∀ a : A, Metric.diam (D (parent p)) ≤ dist y a.1 := hp.2
        push Not at hbad
        obtain ⟨y, hy, a, ha⟩ := hbad
        refine ⟨center p, hCenter p, a, ?_⟩
        have hdist : dist (center p) y ≤ Metric.diam (D (parent p)) :=
          Metric.dist_le_diam_of_mem (hCompact (parent p)).isBounded
            ((hGeometry p).2.1 (hCenter p)) hy
        have htriangle := dist_triangle (center p) y a.1
        have hdouble := (hGeometry p).2.2
        linarith
      let J := {p : I // good p}
      let : Encodable J := Encodable.ofCountable J
      let Q : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun i => match Encodable.decode₂ J i with | none => ∅ | some p => D p.1
      let c : ℕ → EuclideanSpace ℝ (Fin n) := fun i => match Encodable.decode₂ J i with | none => 0 | some p => center p.1
      let r : ℕ → ℝ := fun i => match Encodable.decode₂ J i with | none => 0 | some p => radius p.1
      refine ⟨Q, c, r, ?_, ?_, ?_, ?_, ?_⟩
      · intro i
        cases he : Encodable.decode₂ J i with
        | none => simp only [Q, he, isClosed_empty, true_and, true_or]
        | some p =>
            simp only [Q, c, r, he]
            exact ⟨(hCompact p.1).isClosed, Or.inr ⟨hRadius p.1, hShape p.1⟩⟩
      · intro i
        cases he : Encodable.decode₂ J i with
        | none => simp only [Q, he, empty_subset]
        | some p => simpa only [Q, he] using hContained p.1 p.2
      · intro x hx
        obtain ⟨p, hxp, hp⟩ :=
          whitney_maximal_admissible_through_point n hn B hLower hUpper A hA.isClosed hAne x hx
        let j : J := ⟨p, hp⟩
        refine ⟨Encodable.encode j, ?_⟩
        simpa only [Q, Encodable.decode₂_encode] using hxp
      · intro i j hij
        cases hi : Encodable.decode₂ J i with
        | none => simp only [Q, hi, interior_empty, empty_disjoint]
        | some p =>
            cases hj : Encodable.decode₂ J j with
            | none => simp only [Q, hj, interior_empty, disjoint_empty]
            | some q =>
                have hpq : p.1 ≠ q.1 := by
                  intro heq
                  have heq' : p = q := Subtype.ext heq
                  have hi' := Encodable.decode₂_eq_some.mp hi
                  have hj' := Encodable.decode₂_eq_some.mp hj
                  exact hij (hi'.symm.trans (heq' ▸ hj'))
                have hd := whitney_maximal_admissible_disjoint n hn B hLower hUpper A
                  p.1 q.1 hpq p.2.1 p.2.2 q.2.1 q.2.2
                simpa only [Q, hi, hj] using hd
      · intro i hi
        cases he : Encodable.decode₂ J i with
        | none => exact False.elim (hi (by simp only [Q, he]))
        | some p =>
            simp only [Q, he]
            exact ⟨p.2.1, hNear p.1 p.2⟩

@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.complex_coefficients.compact_finiteness.finite_simplicial_retract.manifold_enr.topological_manifold_enr.compact_lc_retraction.shrinking_cw_decomposition.variable_scale_whitney_cover.whitney_cube_core"]
theorem exists_whitney_cube_core
    (n : ℕ) (A : Set (EuclideanSpace ℝ (Fin n))) (hA : IsCompact A)
    (hAne : A.Nonempty) (hAc : Aᶜ.Nonempty) :
    ∃ Q : ℕ → Set (EuclideanSpace ℝ (Fin n)),
      ∃ c : ℕ → EuclideanSpace ℝ (Fin n),
        ∃ r : ℕ → ℝ,
          (∀ i, IsClosed (Q i) ∧
            (Q i = ∅ ∨
              (0 < r i ∧
                Q i = {x : EuclideanSpace ℝ (Fin n) |
                  ∀ j : Fin n, |x j - c i j| ≤ r i}))) ∧
          (∀ i, Q i ⊆ Aᶜ) ∧
          (∀ x : EuclideanSpace ℝ (Fin n), x ∉ A → ∃ i, x ∈ Q i) ∧
          (∀ i j, i ≠ j → Disjoint (interior (Q i)) (interior (Q j))) ∧
          (∀ i, Q i ≠ ∅ →
            (∀ a : A,
              Metric.diam (Q i) ≤ 4 * (Real.sqrt n + 1) * dist (c i) a.1) ∧
            ∃ a : A,
              dist (c i) a.1 ≤ 4 * (Real.sqrt n + 1) * Metric.diam (Q i)) ∧
          (∀ i, Q i ≠ ∅ →
            (∀ x ∈ Q i, ∀ a : A, Metric.diam (Q i) ≤ dist x a.1) ∧
            ∃ x ∈ Q i, ∃ a : A, dist x a.1 ≤ 4 * Metric.diam (Q i)) := by
  classical
  cases n with
  | zero =>
      obtain ⟨a, ha⟩ := hAne
      obtain ⟨b, hb⟩ := hAc
      have hab : a = b := by
        ext j
        exact Fin.elim0 j
      exact False.elim (hb (hab ▸ ha))
  | succ n =>
      obtain ⟨Q, c, r, hShape, hContained, hCover, hDisjoint, hPointwise⟩ :=
        exists_whitney_pointwise_selection (n + 1) A hA hAne hAc
      have hFactor :
          (5 : ℝ) ≤ 4 * (Real.sqrt (Nat.succ n : ℝ) + 1) := by
        have hnNat : 1 ≤ Nat.succ n := Nat.succ_le_succ (Nat.zero_le n)
        have hn : (1 : ℝ) ≤ (Nat.succ n : ℝ) := by exact_mod_cast hnNat
        have hsqrt : (1 : ℝ) ≤ Real.sqrt (Nat.succ n : ℝ) := by
          nlinarith [Real.sq_sqrt (show 0 ≤ (Nat.succ n : ℝ) by positivity),
            Real.sqrt_nonneg (Nat.succ n : ℝ)]
        nlinarith
      have hShapeNonempty (i : ℕ) (hi : Q i ≠ ∅) :
          0 < r i ∧ Q i = {x : EuclideanSpace ℝ (Fin (n + 1)) |
            ∀ j : Fin (n + 1), |x j - c i j| ≤ r i} :=
        (hShape i).2.resolve_left hi
      have hCenter (i : ℕ) (hi : Q i ≠ ∅) : c i ∈ Q i := by
        rw [(hShapeNonempty i hi).2]
        intro j
        simpa only [sub_self, abs_zero] using (hShapeNonempty i hi).1.le
      let K : ℝ := 2 * (Real.sqrt (Nat.succ n : ℝ) + 1)
      have hPair (i : ℕ) (hi : Q i ≠ ∅)
          (u : EuclideanSpace ℝ (Fin (n + 1))) (hu : u ∈ Q i)
          (v : EuclideanSpace ℝ (Fin (n + 1))) (hv : v ∈ Q i) :
          Dist.dist u v ≤ K * r i := by
        have hr := (hShapeNonempty i hi).1
        rw [(hShapeNonempty i hi).2] at hu hv
        have hcoord (j : Fin (n + 1)) : Dist.dist (u j) (v j) ≤ 2 * r i := by
          rw [Real.dist_eq]
          calc
            |u j - v j| ≤ |u j - c i j| + |c i j - v j| := abs_sub_le _ _ _
            _ ≤ r i + r i := add_le_add (hu j) (by simpa [abs_sub_comm] using hv j)
            _ = 2 * r i := by ring
        have hsum : (∑ j : Fin (n + 1), Dist.dist (u j) (v j) ^ 2) ≤
                ((Nat.succ n : ℕ) : ℝ) * (2 * r i) ^ 2 := by
          calc
            (∑ j : Fin (n + 1), Dist.dist (u j) (v j) ^ 2) ≤
                ∑ _j : Fin (n + 1), (2 * r i) ^ 2 :=
              Finset.sum_le_sum fun j _ =>
                (sq_le_sq₀ dist_nonneg (by positivity)).2 (hcoord j)
            _ = ((Nat.succ n : ℕ) : ℝ) * (2 * r i) ^ 2 := by simp
        calc
          Dist.dist u v = Real.sqrt (∑ j : Fin (n + 1), Dist.dist (u j) (v j) ^ 2) :=
            EuclideanSpace.dist_eq u v
          _ ≤ Real.sqrt (((n + 1 : ℕ) : ℝ) * (2 * r i) ^ 2) := Real.sqrt_le_sqrt hsum
          _ = Real.sqrt (Nat.succ n : ℝ) * (2 * r i) := by
            rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
          _ ≤ K * r i := by
            dsimp [K]
            nlinarith [Real.sqrt_nonneg (n + 1 : ℝ)]
      have hBound (i : ℕ) (hi : Q i ≠ ∅) : Bornology.IsBounded (Q i) :=
        Metric.isBounded_iff.mpr ⟨K * r i, fun _ hu _ hv => hPair i hi _ hu _ hv⟩
      refine ⟨Q, c, r, hShape, hContained, hCover, hDisjoint, ?_, hPointwise⟩
      intro i hi
      rcases hPointwise i hi with ⟨hLower, hNear⟩
      constructor
      · intro a
        calc
          Metric.diam (Q i) ≤ Dist.dist (c i) a.1 := hLower (c i) (hCenter i hi) a
          _ ≤ 4 * (Real.sqrt (Nat.succ n : ℝ) + 1) * Dist.dist (c i) a.1 := by
            calc
              Dist.dist (c i) a.1 = 1 * Dist.dist (c i) a.1 := by ring
              _ ≤ 4 * (Real.sqrt (Nat.succ n : ℝ) + 1) * Dist.dist (c i) a.1 :=
                mul_le_mul_of_nonneg_right (by linarith [hFactor]) dist_nonneg
      · obtain ⟨x, hx, a, hxa⟩ := hNear
        refine ⟨a, ?_⟩
        calc
          Dist.dist (c i) a.1 ≤ Dist.dist (c i) x + Dist.dist x a.1 := dist_triangle _ _ _
          _ ≤ Metric.diam (Q i) + 4 * Metric.diam (Q i) :=
            add_le_add
              (Metric.dist_le_diam_of_mem (hBound i hi) (hCenter i hi) hx) hxa
          _ = 5 * Metric.diam (Q i) := by ring
          _ ≤ 4 * (Real.sqrt (Nat.succ n : ℝ) + 1) * Metric.diam (Q i) :=
            mul_le_mul_of_nonneg_right hFactor Metric.diam_nonneg

@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.complex_coefficients.compact_finiteness.finite_simplicial_retract.manifold_enr.topological_manifold_enr.compact_lc_retraction.shrinking_cw_decomposition.variable_scale_whitney_cover.whitney_family_local_finiteness"]
theorem whitney_family_is_locally_finite
    (n : ℕ) (A : Set (EuclideanSpace ℝ (Fin n))) (hA : IsCompact A)
    (hAne : A.Nonempty)
    (Q : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (c : ℕ → EuclideanSpace ℝ (Fin n)) (r : ℕ → ℝ)
    (hShape : ∀ i, IsClosed (Q i) ∧
      (Q i = ∅ ∨
        (0 < r i ∧
          Q i = {x : EuclideanSpace ℝ (Fin n) |
            ∀ j : Fin n, |x j - c i j| ≤ r i})))
    (hContained : ∀ i, Q i ⊆ Aᶜ)
    (hDisjoint : ∀ i j, i ≠ j → Disjoint (interior (Q i)) (interior (Q j)))
    (hSeparation : ∀ i, Q i ≠ ∅ →
      (∀ x ∈ Q i, ∀ a : A, Metric.diam (Q i) ≤ dist x a.1) ∧
      ∃ x ∈ Q i, ∃ a : A, dist x a.1 ≤ 4 * Metric.diam (Q i)) :
    LocallyFinite (fun i : ℕ => {x : ↥(Aᶜ : Set (EuclideanSpace ℝ (Fin n))) | x.1 ∈ Q i}) := by
  classical
  let K : ℝ := 2 * (Real.sqrt n + 1)
  have hK : 0 < K := by
    dsimp [K]
    positivity
  have hCube (i : ℕ) (hi : Q i ≠ ∅) :
      0 < r i ∧ Q i = {x : EuclideanSpace ℝ (Fin n) |
        ∀ j : Fin n, |x j - c i j| ≤ r i} :=
    (hShape i).2.resolve_left hi
  have hCenter (i : ℕ) (hi : Q i ≠ ∅) : c i ∈ Q i := by
    rw [(hCube i hi).2]
    intro j
    simpa using (hCube i hi).1.le
  have hPair (i : ℕ) (hi : Q i ≠ ∅)
      (u : EuclideanSpace ℝ (Fin n)) (hu : u ∈ Q i)
      (v : EuclideanSpace ℝ (Fin n)) (hv : v ∈ Q i) :
      dist u v ≤ K * r i := by
    have hr := (hCube i hi).1
    rw [(hCube i hi).2] at hu hv
    have hcoord (j : Fin n) : dist (u j) (v j) ≤ 2 * r i := by
      rw [Real.dist_eq]
      calc
        |u j - v j| ≤ |u j - c i j| + |c i j - v j| := abs_sub_le _ _ _
        _ ≤ r i + r i := add_le_add (hu j) (by simpa [abs_sub_comm] using hv j)
        _ = 2 * r i := by ring
    have hsum : (∑ j : Fin n, dist (u j) (v j) ^ 2) ≤
        (n : ℝ) * (2 * r i) ^ 2 := by
      calc
        (∑ j : Fin n, dist (u j) (v j) ^ 2) ≤
            ∑ _j : Fin n, (2 * r i) ^ 2 :=
          Finset.sum_le_sum fun j _ => (sq_le_sq₀ dist_nonneg (by positivity)).2 (hcoord j)
        _ = (n : ℝ) * (2 * r i) ^ 2 := by simp
    calc
      dist u v = Real.sqrt (∑ j : Fin n, dist (u j) (v j) ^ 2) :=
        EuclideanSpace.dist_eq u v
      _ ≤ Real.sqrt ((n : ℝ) * (2 * r i) ^ 2) := Real.sqrt_le_sqrt hsum
      _ = Real.sqrt n * (2 * r i) := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
      _ ≤ K * r i := by
        dsimp [K]
        nlinarith [Real.sqrt_nonneg (n : ℝ)]
  have hBound (i : ℕ) (hi : Q i ≠ ∅) : Bornology.IsBounded (Q i) :=
    Metric.isBounded_iff.mpr ⟨K * r i, fun _ hu _ hv => hPair i hi _ hu _ hv⟩
  have hDiam (i : ℕ) (hi : Q i ≠ ∅) : Metric.diam (Q i) ≤ K * r i :=
    Metric.diam_le_of_forall_dist_le (mul_nonneg hK.le (hCube i hi).1.le) (hPair i hi)
  have hInterior (i : ℕ) (hi : Q i ≠ ∅) :
      Metric.ball (c i) (r i) ⊆ interior (Q i) := by
    apply interior_maximal _ Metric.isOpen_ball
    intro x hx
    rw [(hCube i hi).2]
    intro j
    have hcoord : |x j - c i j| ≤ dist x (c i) := by
      simpa only [Real.dist_eq] using PiLp.dist_apply_le x (c i) j
    exact hcoord.trans (Metric.mem_ball.mp hx).le
  intro y
  obtain ⟨δ, hδ, hδA⟩ := Metric.isOpen_iff.mp hA.isClosed.isOpen_compl y.1 y.2
  have hFar (a : A) : δ ≤ dist y.1 a.1 := by
    by_contra h
    have haBall : a.1 ∈ Metric.ball y.1 δ := by
      rw [Metric.mem_ball, dist_comm]
      exact lt_of_not_ge h
    exact hδA haBall a.2
  let S : Set ℕ := {i | (Q i ∩ Metric.ball y.1 (δ / 2)).Nonempty}
  let ρ : ℝ := δ / (10 * K)
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  obtain ⟨a₀, ha₀⟩ := hAne
  let R : ℝ := 2 * δ + dist y.1 a₀
  have hGeometry (i : ℕ) (hi : i ∈ S) :
      Q i ≠ ∅ ∧ ρ ≤ r i ∧ c i ∈ Metric.closedBall y.1 R := by
    obtain ⟨z, hzQ, hzB⟩ := hi
    have hne : Q i ≠ ∅ := by
      intro he
      rw [he] at hzQ
      exact hzQ
    have hz : dist y.1 z < δ / 2 := by
      simpa only [Metric.mem_ball, dist_comm] using hzB
    obtain ⟨x, hxQ, a, hxa⟩ := (hSeparation i hne).2
    have hzx : dist z x ≤ Metric.diam (Q i) :=
      Metric.dist_le_diam_of_mem (hBound i hne) hzQ hxQ
    have htri : dist y.1 a.1 ≤ dist y.1 z + dist z x + dist x a.1 :=
      (dist_triangle y.1 z a.1).trans (by linarith [dist_triangle z x a.1])
    have hrad : ρ ≤ r i := by
      dsimp [ρ]
      apply (div_le_iff₀ (by positivity : 0 < 10 * K)).2
      nlinarith [hFar a, hDiam i hne]
    have hcz : dist (c i) z ≤ Metric.diam (Q i) :=
      Metric.dist_le_diam_of_mem (hBound i hne) (hCenter i hne) hzQ
    have hda : Metric.diam (Q i) ≤ dist z a₀ :=
      (hSeparation i hne).1 z hzQ ⟨a₀, ha₀⟩
    have hza : dist z a₀ ≤ dist z y.1 + dist y.1 a₀ := dist_triangle _ _ _
    have hcy : dist (c i) y.1 ≤ dist (c i) z + dist z y.1 := dist_triangle _ _ _
    refine ⟨hne, hrad, ?_⟩
    rw [Metric.mem_closedBall]
    dsimp [R]
    rw [dist_comm z y.1] at hza hcy
    linarith
  have hSeparated (i : ℕ) (hi : i ∈ S) (j : ℕ) (hj : j ∈ S)
      (hij : i ≠ j) : ρ ≤ dist (c i) (c j) := by
    by_contra hdist
    have hlt : dist (c j) (c i) < r i := by
      rw [dist_comm]
      exact (lt_of_not_ge hdist).trans_le (hGeometry i hi).2.1
    have hji : c j ∈ interior (Q i) :=
      hInterior i (hGeometry i hi).1 (Metric.mem_ball.mpr hlt)
    have hjj : c j ∈ interior (Q j) :=
      hInterior j (hGeometry j hj).1 (Metric.mem_ball_self (hCube j (hGeometry j hj).1).1)
    exact Set.disjoint_left.mp (hDisjoint i j hij) hji hjj
  obtain ⟨t, htFinite, htCover⟩ :=
    Metric.totallyBounded_iff.mp (isCompact_closedBall y.1 R).totallyBounded
      (ρ / 2) (by positivity)
  have hFinite : S.Finite := by
    have hfib (p : EuclideanSpace ℝ (Fin n)) :
        {i ∈ S | c i ∈ Metric.ball p (ρ / 2)}.Finite := by
      apply Set.Subsingleton.finite
      intro i hi j hj
      by_contra hij
      have hci : dist (c i) p < ρ / 2 := Metric.mem_ball.mp hi.2
      have hcj : dist p (c j) < ρ / 2 := by
        simpa only [Metric.mem_ball, dist_comm] using hj.2
      have hdist := dist_triangle (c i) p (c j)
      have hsep := hSeparated i hi.1 j hj.1 hij
      linarith
    apply (htFinite.biUnion fun p _ => hfib p).subset
    intro i hi
    obtain ⟨p, hp, hcp⟩ := Set.mem_iUnion₂.mp (htCover (hGeometry i hi).2.2)
    exact Set.mem_iUnion₂.mpr ⟨p, hp, hi, hcp⟩
  refine ⟨{x : ↥(Aᶜ : Set (EuclideanSpace ℝ (Fin n))) |
    x.1 ∈ Metric.ball y.1 (δ / 2)}, ?_, hFinite.subset ?_⟩
  · exact (Metric.isOpen_ball.preimage continuous_subtype_val).mem_nhds
      (Metric.mem_ball_self (by positivity))
  · intro i hi
    obtain ⟨x, hxQ, hxB⟩ := hi
    exact ⟨(⟨x.1, hContained i hxQ⟩ : ↥(Aᶜ)).1, hxQ, hxB⟩

@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.complex_coefficients.compact_finiteness.finite_simplicial_retract.manifold_enr.topological_manifold_enr.compact_lc_retraction.shrinking_cw_decomposition.variable_scale_whitney_cover"]
theorem exists_variable_scale_whitney_cover
    (n : ℕ) (A : Set (EuclideanSpace ℝ (Fin n))) (hA : IsCompact A)
    (hAne : A.Nonempty) :
    ∃ Q : ℕ → Set (EuclideanSpace ℝ (Fin n)),
      ∃ c : ℕ → EuclideanSpace ℝ (Fin n),
        ∃ r : ℕ → ℝ,
          (∀ i, IsClosed (Q i) ∧
            (Q i = ∅ ∨
              (0 < r i ∧
                Q i = {x : EuclideanSpace ℝ (Fin n) |
                  ∀ j : Fin n, |x j - c i j| ≤ r i}))) ∧
          (∀ i, Q i ⊆ Aᶜ) ∧
          (∀ x : EuclideanSpace ℝ (Fin n), x ∉ A → ∃ i, x ∈ Q i) ∧
          (∀ i j, i ≠ j → Disjoint (interior (Q i)) (interior (Q j))) ∧
          (∀ i, Q i ≠ ∅ →
            (∀ a : A,
              Metric.diam (Q i) ≤ 4 * (Real.sqrt n + 1) * dist (c i) a.1) ∧
            ∃ a : A,
              dist (c i) a.1 ≤ 4 * (Real.sqrt n + 1) * Metric.diam (Q i)) ∧
          (∀ y : EuclideanSpace ℝ (Fin n), y ∉ A →
            ∃ V : Set (EuclideanSpace ℝ (Fin n)),
              IsOpen V ∧ y ∈ V ∧
                {i : ℕ | (Q i ∩ V).Nonempty}.Finite) ∧
          (∀ ε : ℝ, 0 < ε → ∀ a : A,
            ∃ V : Set (EuclideanSpace ℝ (Fin n)),
              IsOpen V ∧ a.1 ∈ V ∧
                ∀ i, (Q i ∩ V).Nonempty → Metric.diam (Q i) < ε) := by
  by_cases hAc : Aᶜ.Nonempty
  · obtain ⟨Q, c, r, hShape, hContained, hCover, hDisjoint, hMetric, hSeparation⟩ :=
      exists_whitney_cube_core n A hA hAne hAc
    have hLocalSub :
        LocallyFinite
          (fun i : ℕ => {x : ↥(Aᶜ : Set (EuclideanSpace ℝ (Fin n))) | x.1 ∈ Q i}) :=
      whitney_family_is_locally_finite n A hA hAne Q c r hShape hContained hDisjoint
        hSeparation
    have hLocal : ∀ y : EuclideanSpace ℝ (Fin n), y ∉ A →
        ∃ V : Set (EuclideanSpace ℝ (Fin n)),
          IsOpen V ∧ y ∈ V ∧ {i : ℕ | (Q i ∩ V).Nonempty}.Finite := by
      intro y hy
      let y' : ↥(Aᶜ : Set (EuclideanSpace ℝ (Fin n))) := ⟨y, hy⟩
      obtain ⟨t, ht, hfinite⟩ := hLocalSub y'
      have himage : Subtype.val '' t ∈ nhdsWithin y Aᶜ :=
        mem_nhds_subtype_iff_nhdsWithin.mp ht
      have hU : Subtype.val '' t ∈ nhds y :=
        hA.isClosed.isOpen_compl.nhdsWithin_eq hy ▸ himage
      rcases _root_.mem_nhds_iff.mp hU with ⟨V, hVsub, hVopen, hyV⟩
      refine ⟨V, hVopen, hyV, hfinite.subset ?_⟩
      intro i hi
      rcases hi with ⟨x, hxQ, hxV⟩
      have hxAc : x ∈ Aᶜ := hContained i hxQ
      rcases hVsub hxV with ⟨z, hzt, hzval⟩
      have hz : z = (⟨x, hxAc⟩ : ↥(Aᶜ : Set (EuclideanSpace ℝ (Fin n)))) :=
        Subtype.ext hzval
      have hxT : (⟨x, hxAc⟩ : ↥(Aᶜ : Set (EuclideanSpace ℝ (Fin n)))) ∈ t := hz ▸ hzt
      exact ⟨⟨x, hxAc⟩, ⟨hxQ, hxT⟩⟩
    refine ⟨Q, c, r, hShape, hContained, hCover, hDisjoint, hMetric, hLocal, ?_⟩
    intro ε hε a
    refine ⟨Metric.ball a.1 ε, Metric.isOpen_ball, Metric.mem_ball_self hε, ?_⟩
    intro i hi
    rcases hi with ⟨x, hxQ, hxV⟩
    have hQne : Q i ≠ ∅ := by
      intro hEmpty
      rw [hEmpty] at hxQ
      exact hxQ
    exact lt_of_le_of_lt ((hSeparation i hQne).1 x hxQ a) (Metric.mem_ball.mp hxV)
  · refine ⟨fun _ => ∅, fun _ => 0, fun _ => 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      exact ⟨isClosed_empty, Or.inl rfl⟩
    · intro i x hx
      exact hx.elim
    · intro x hx
      exact (hAc ⟨x, hx⟩).elim
    · intro i j hij
      simp
    · intro i hi
      exact (hi rfl).elim
    · intro y hy
      exact (hAc ⟨y, hy⟩).elim
    · intro ε hε a
      refine ⟨Set.univ, isOpen_univ, Set.mem_univ _, ?_⟩
      intro i hi
      rcases hi with ⟨x, hxQ, hxV⟩
      change x ∈ (∅ : Set (EuclideanSpace ℝ (Fin n))) at hxQ
      exact hxQ.elim


@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.complex_coefficients.compact_finiteness.finite_simplicial_retract.manifold_enr.topological_manifold_enr.compact_lc_retraction.shrinking_cw_decomposition.cubical_face_cw_structure"]
theorem cubical_faces_give_mathlib_cw
    (n : ℕ) (A : Set (EuclideanSpace ℝ (Fin n))) (hA : IsClosed A)
    (Q : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (c : ℕ → EuclideanSpace ℝ (Fin n)) (r : ℕ → ℝ)
    (hShape : ∀ i, IsClosed (Q i) ∧
      (Q i = ∅ ∨
        (0 < r i ∧
          Q i = {x : EuclideanSpace ℝ (Fin n) |
            ∀ j : Fin n, |x j - c i j| ≤ r i})))
    (hContained : ∀ i, Q i ⊆ Aᶜ)
    (hCover : ∀ x : EuclideanSpace ℝ (Fin n), x ∉ A → ∃ i, x ∈ Q i)
    (hDisjoint : ∀ i j, i ≠ j → Disjoint (interior (Q i)) (interior (Q j)))
    (hLocal : ∀ y : EuclideanSpace ℝ (Fin n), y ∉ A →
      ∃ V : Set (EuclideanSpace ℝ (Fin n)),
        IsOpen V ∧ y ∈ V ∧ {i : ℕ | (Q i ∩ V).Nonempty}.Finite) :
    ∃ hCW : Topology.CWComplex (Set.univ : Set (↥(Aᶜ))),
      (∀ k : ℕ, n < k → IsEmpty (hCW.cell k)) ∧
      (∀ y : ↥(Aᶜ), ∃ V : Set (↥(Aᶜ)), V ∈ nhds y ∧
        {j : Σ k, hCW.cell k |
          (((hCW.map j.1 j.2) '' Metric.closedBall (0 : Fin j.1 → ℝ) 1) ∩ V).Nonempty}.Finite) ∧
      (∀ k : ℕ, ∀ i : hCW.cell k, ∃ j : ℕ,
        Subtype.val '' ((hCW.map k i) '' Metric.closedBall (0 : Fin k → ℝ) 1) ⊆ Q j) ∧
      (∀ i : hCW.cell n, ∃ j : ℕ,
        Subtype.val '' ((hCW.map n i) '' Metric.closedBall (0 : Fin n → ℝ) 1) = Q j ∧
          (hCW.map n i 0).1 = c j) := by
  classical
  let E := EuclideanSpace ℝ (Fin n)
  have hCube : ∀ i, Q i ≠ ∅ →
      0 < r i ∧ Q i = {x : E | ∀ d : Fin n, |x d - c i d| ≤ r i} :=
    fun i hi => (hShape i).2.resolve_left hi
  have hCubeMem : ∀ i x, x ∈ Q i →
      0 < r i ∧ ∀ d : Fin n, c i d - r i ≤ x d ∧ x d ≤ c i d + r i := by
    intro i x hx
    have hne : Q i ≠ ∅ := fun h => by rw [h] at hx; exact hx
    obtain ⟨hr, hQeq⟩ := hCube i hne
    refine ⟨hr, fun d => ?_⟩
    rw [hQeq] at hx
    have h := abs_le.mp (hx d)
    constructor <;> linarith
  have hMemCube : ∀ i, Q i ≠ ∅ → ∀ y : E,
      (∀ d : Fin n, c i d - r i ≤ y d ∧ y d ≤ c i d + r i) → y ∈ Q i := by
    intro i hne y hy
    rw [(hCube i hne).2]
    intro d
    rw [abs_le]
    constructor <;> linarith [(hy d).1, (hy d).2]
  have hOpenInt : ∀ i, Q i ≠ ∅ →
      {y : E | ∀ d : Fin n, c i d - r i < y d ∧ y d < c i d + r i} ⊆ interior (Q i) := by
    intro i hne
    have hopen : IsOpen {y : E | ∀ d : Fin n, c i d - r i < y d ∧ y d < c i d + r i} := by
      have heq : {y : E | ∀ d : Fin n, c i d - r i < y d ∧ y d < c i d + r i} =
          ⋂ d : Fin n, {y : E | c i d - r i < y d} ∩ {y : E | y d < c i d + r i} := by
        ext y; simp
      rw [heq]
      refine isOpen_iInter_of_finite fun d => IsOpen.inter ?_ ?_
      · exact isOpen_lt continuous_const (PiLp.continuous_apply 2 _ d)
      · exact isOpen_lt (PiLp.continuous_apply 2 _ d) continuous_const
    refine interior_maximal (fun y hy => hMemCube i hne y fun d => ⟨(hy d).1.le, (hy d).2.le⟩) hopen
  -- Cubical face definitions
  let J : E → Set ℕ := fun x => {i : ℕ | x ∈ Q i}
  let lSide : ℕ → E → Fin n → ℝ := fun i x d =>
    if x d = c i d + r i then x d else c i d - r i
  let uSide : ℕ → E → Fin n → ℝ := fun i x d =>
    if x d = c i d - r i then x d else c i d + r i
  let lo : E → Fin n → ℝ := fun x d => sSup ((fun i => lSide i x d) '' J x)
  let hi : E → Fin n → ℝ := fun x d => sInf ((fun i => uSide i x d) '' J x)
  let Box : E → Set E := fun x => {y : E | ∀ d : Fin n, lo x d ≤ y d ∧ y d ≤ hi x d}
  let free : E → Finset (Fin n) := fun x => Finset.univ.filter (fun d => lo x d < hi x d)
  let strictInt : E → Set E := fun x =>
    {y : E | y ∈ Box x ∧ ∀ d ∈ free x, lo x d < y d ∧ y d < hi x d}
  -- Step 1: Finiteness & nonemptiness of J x, attainment of lo / hi, Box properties
  have hJne : ∀ x, x ∉ A → (J x).Nonempty := fun x hx => hCover x hx
  have hJfin : ∀ x, x ∉ A → (J x).Finite := by
    intro x hx
    obtain ⟨V, _, hxV, hVfin⟩ := hLocal x hx
    exact hVfin.subset fun i hi => ⟨x, hi, hxV⟩
  have hlo_ge : ∀ x, x ∉ A → ∀ i ∈ J x, ∀ d, lSide i x d ≤ lo x d := by
    intro x hx i hiJ d
    exact le_csSup ((hJfin x hx).image _).bddAbove ⟨i, hiJ, rfl⟩
  have hlo_att : ∀ x, x ∉ A → ∀ d, ∃ i ∈ J x, lo x d = lSide i x d := by
    intro x hx d
    have hne : ((fun i => lSide i x d) '' J x).Nonempty := (hJne x hx).image _
    have hfin : ((fun i => lSide i x d) '' J x).Finite := (hJfin x hx).image _
    obtain ⟨v, hv, hvmax⟩ := hfin.exists_maximal hne
    have hvEq : lo x d = v := by
      refine le_antisymm ?_ (le_csSup hfin.bddAbove hv)
      refine csSup_le hne fun w hw => ?_
      exact le_of_not_gt fun hlt => not_le_of_gt hlt (hvmax hw hlt.le)
    rcases hv with ⟨i, hiJ, rfl⟩
    exact ⟨i, hiJ, hvEq⟩
  have hhi_le : ∀ x, x ∉ A → ∀ i ∈ J x, ∀ d, hi x d ≤ uSide i x d := by
    intro x hx i hiJ d
    exact csInf_le ((hJfin x hx).image _).bddBelow ⟨i, hiJ, rfl⟩
  have hhi_att : ∀ x, x ∉ A → ∀ d, ∃ i ∈ J x, hi x d = uSide i x d := by
    intro x hx d
    have hne : ((fun i => uSide i x d) '' J x).Nonempty := (hJne x hx).image _
    have hfin : ((fun i => uSide i x d) '' J x).Finite := (hJfin x hx).image _
    obtain ⟨v, hv, hvmin⟩ := hfin.exists_minimal hne
    have hvEq : hi x d = v := by
      refine le_antisymm (csInf_le hfin.bddBelow hv) ?_
      refine le_csInf hne fun w hw => ?_
      exact le_of_not_gt fun hlt => not_le_of_gt hlt (hvmin hw hlt.le)
    rcases hv with ⟨i, hiJ, rfl⟩
    exact ⟨i, hiJ, hvEq⟩
  have hlSide_le : ∀ x, ∀ i ∈ J x, ∀ d, lSide i x d ≤ x d := by
    intro x i hiJ d
    obtain ⟨_, hbd⟩ := hCubeMem i x hiJ
    dsimp [lSide]
    split_ifs
    · exact le_rfl
    · exact (hbd d).1
  have huSide_ge : ∀ x, ∀ i ∈ J x, ∀ d, x d ≤ uSide i x d := by
    intro x i hiJ d
    obtain ⟨_, hbd⟩ := hCubeMem i x hiJ
    dsimp [uSide]
    split_ifs
    · exact le_rfl
    · exact (hbd d).2
  have hlo_le_x : ∀ x, x ∉ A → ∀ d, lo x d ≤ x d := by
    intro x hx d
    obtain ⟨i, hiJ, heq⟩ := hlo_att x hx d
    rw [heq]
    exact hlSide_le x i hiJ d
  have hx_le_hi : ∀ x, x ∉ A → ∀ d, x d ≤ hi x d := by
    intro x hx d
    obtain ⟨i, hiJ, heq⟩ := hhi_att x hx d
    rw [heq]
    exact huSide_ge x i hiJ d
  have hx_mem_Box : ∀ x, x ∉ A → x ∈ Box x :=
    fun x hx d => ⟨hlo_le_x x hx d, hx_le_hi x hx d⟩
  have hBox_sub_Q : ∀ x, x ∉ A → ∀ i ∈ J x, Box x ⊆ Q i := by
    intro x hx i hiJ y hy
    have hne : Q i ≠ ∅ := fun h => by
      have : x ∈ Q i := hiJ
      rw [h] at this; exact this
    obtain ⟨hr, hbd⟩ := hCubeMem i x hiJ
    refine hMemCube i hne y fun d => ?_
    have h1 : c i d - r i ≤ lSide i x d := by
      dsimp [lSide]; split_ifs with h
      · linarith
      · exact le_rfl
    have h2 : uSide i x d ≤ c i d + r i := by
      dsimp [uSide]; split_ifs with h
      · linarith
      · exact le_rfl
    exact ⟨h1.trans ((hlo_ge x hx i hiJ d).trans (hy d).1),
      (hy d).2.trans ((hhi_le x hx i hiJ d).trans h2)⟩
  have hBox_sub_Ac : ∀ x, x ∉ A → Box x ⊆ Aᶜ := by
    intro x hx
    obtain ⟨i, hiJ⟩ := hJne x hx
    exact (hBox_sub_Q x hx i hiJ).trans (hContained i)
  have hnonfree_eq : ∀ x, x ∉ A → ∀ d, d ∉ free x → lo x d = x d ∧ hi x d = x d := by
    intro x hx d hd
    have hnot : ¬ lo x d < hi x d := by
      simpa [free] using hd
    have h1 := hlo_le_x x hx d
    have h2 := hx_le_hi x hx d
    constructor <;> linarith
  have hx_mem_strictInt : ∀ x, x ∉ A → x ∈ strictInt x := by
    intro x hx
    refine ⟨hx_mem_Box x hx, fun d hd => ?_⟩
    have hlt : lo x d < hi x d := (Finset.mem_filter.mp hd).2
    constructor
    · refine lt_of_le_of_ne (hlo_le_x x hx d) fun heq => ?_
      obtain ⟨i, hiJ, hloEq⟩ := hlo_att x hx d
      obtain ⟨hr, _⟩ := hCubeMem i x hiJ
      have hxEq : x d = lSide i x d := heq.symm.trans hloEq
      have hhi_le_u := hhi_le x hx i hiJ d
      dsimp [lSide] at hxEq
      dsimp [uSide] at hhi_le_u
      split_ifs at hxEq hhi_le_u <;> linarith
    · refine lt_of_le_of_ne (hx_le_hi x hx d) fun heq => ?_
      obtain ⟨i, hiJ, hhiEq⟩ := hhi_att x hx d
      obtain ⟨hr, _⟩ := hCubeMem i x hiJ
      have hxEq : x d = uSide i x d := heq.trans hhiEq
      have hlo_ge_l := hlo_ge x hx i hiJ d
      dsimp [uSide] at hxEq
      dsimp [lSide] at hlo_ge_l
      split_ifs at hxEq hlo_ge_l <;> linarith
  have hBox_eq_imp : ∀ x₁, x₁ ∉ A → ∀ x₂, x₂ ∉ A → Box x₁ = Box x₂ →
      lo x₁ = lo x₂ ∧ hi x₁ = hi x₂ ∧ free x₁ = free x₂ := by
    intro x₁ hx₁ x₂ hx₂ hEq
    have hloEq : lo x₁ = lo x₂ := by
      funext d
      have hle : ∀ u, u ∉ A → ∀ v, v ∉ A → Box u = Box v → lo v d ≤ lo u d := by
        intro u hu v hv hB
        let y : E := WithLp.toLp 2 (Function.update (fun d' => u d') d (lo u d))
        have hyu : y ∈ Box u := by
          intro d'
          change lo u d' ≤ Function.update (fun d' => u d') d (lo u d) d' ∧
            Function.update (fun d' => u d') d (lo u d) d' ≤ hi u d'
          by_cases hd : d' = d
          · subst hd; simp only [Function.update_self]
            exact ⟨le_rfl, (hlo_le_x u hu d').trans (hx_le_hi u hu d')⟩
          · simp only [Function.update_of_ne hd]
            exact hx_mem_Box u hu d'
        rw [hB] at hyu
        have h := (hyu d).1
        simpa [y] using h
      exact le_antisymm (hle x₂ hx₂ x₁ hx₁ hEq.symm) (hle x₁ hx₁ x₂ hx₂ hEq)
    have hhiEq : hi x₁ = hi x₂ := by
      funext d
      have hle : ∀ u, u ∉ A → ∀ v, v ∉ A → Box u = Box v → hi u d ≤ hi v d := by
        intro u hu v hv hB
        let y : E := WithLp.toLp 2 (Function.update (fun d' => u d') d (hi u d))
        have hyu : y ∈ Box u := by
          intro d'
          change lo u d' ≤ Function.update (fun d' => u d') d (hi u d) d' ∧
            Function.update (fun d' => u d') d (hi u d) d' ≤ hi u d'
          by_cases hd : d' = d
          · subst hd; simp only [Function.update_self]
            exact ⟨(hlo_le_x u hu d').trans (hx_le_hi u hu d'), le_rfl⟩
          · simp only [Function.update_of_ne hd]
            exact hx_mem_Box u hu d'
        rw [hB] at hyu
        have h := (hyu d).2
        simpa [y] using h
      exact le_antisymm (hle x₁ hx₁ x₂ hx₂ hEq) (hle x₂ hx₂ x₁ hx₁ hEq.symm)
    refine ⟨hloEq, hhiEq, ?_⟩
    ext d
    simp [free, hloEq, hhiEq]
  -- Step 2: strictInt invariance
  have hStrictInt_Box : ∀ x, x ∉ A → ∀ y ∈ strictInt x, Box y = Box x := by
    intro x hx y hy
    have hyA : y ∉ A := hBox_sub_Ac x hx hy.1
    have hJxy : J x = J y := by
      ext k
      constructor
      · intro hk
        exact hBox_sub_Q x hx k hk hy.1
      · intro hk
        obtain ⟨hrk, hbd_k⟩ := hCubeMem k y hk
        have hkne : Q k ≠ ∅ := fun h => by
          have : y ∈ Q k := hk
          rw [h] at this; exact this
        let σ : Fin n → ℝ := fun d => if y d < c k d + r k then 1 else -1
        have hσ_abs : ∀ d, |σ d| = 1 := fun d => by
          dsimp [σ]; split_ifs <;> norm_num
        obtain ⟨V, hVopen, hxV, hVfin⟩ := hLocal x hx
        have hWopen : IsOpen (Aᶜ ∩ V) := hA.isOpen_compl.inter hVopen
        have hxW : x ∈ Aᶜ ∩ V := ⟨hx, hxV⟩
        obtain ⟨ρ, hρ, hballW⟩ := Metric.isOpen_iff.mp hWopen x hxW
        let ε : ℕ → ℝ := fun m => ρ / ((m + 2 : ℝ) * ((n : ℝ) + 1))
        have hε_pos : ∀ m, 0 < ε m := fun m => by dsimp [ε]; positivity
        let p : ℕ → E := fun m => WithLp.toLp 2 fun d =>
          if d ∈ free x then x d else x d + ε m * σ d
        have hp_dist : ∀ m, dist (p m) x < ρ := by
          intro m
          have hcoord : ∀ d : Fin n, dist (p m d) (x d) ≤ ε m := by
            intro d
            change |((if d ∈ free x then x d else x d + ε m * σ d) - x d)| ≤ ε m
            split_ifs
            · simp [(hε_pos m).le]
            · rw [add_sub_cancel_left, abs_mul, hσ_abs, mul_one, abs_of_pos (hε_pos m)]
          have hsum : (∑ d : Fin n, dist (p m d) (x d) ^ 2) ≤ (n : ℝ) * (ε m) ^ 2 := by
            calc
              (∑ d : Fin n, dist (p m d) (x d) ^ 2) ≤ ∑ _d : Fin n, (ε m) ^ 2 :=
                Finset.sum_le_sum fun d _ => (sq_le_sq₀ dist_nonneg (hε_pos m).le).2 (hcoord d)
              _ = (n : ℝ) * (ε m) ^ 2 := by simp
          calc
            dist (p m) x = Real.sqrt (∑ d : Fin n, dist (p m d) (x d) ^ 2) :=
              EuclideanSpace.dist_eq (p m) x
            _ ≤ Real.sqrt ((n : ℝ) * (ε m) ^ 2) := Real.sqrt_le_sqrt hsum
            _ = Real.sqrt n * ε m := by
              rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq (hε_pos m).le]
            _ ≤ ((n : ℝ) + 1) * ε m := by
              have hsq : Real.sqrt n ≤ (n : ℝ) + 1 := by
                nlinarith [Real.sq_sqrt (Nat.cast_nonneg n), Real.sqrt_nonneg (n : ℝ)]
              exact mul_le_mul_of_nonneg_right hsq (hε_pos m).le
            _ = ρ / (m + 2 : ℝ) := by
              dsimp [ε]
              have hne : ((n : ℝ) + 1) ≠ 0 := by positivity
              field_simp [hne]
            _ < ρ := by
              rw [div_lt_iff₀ (by positivity : (0 : ℝ) < m + 2)]
              nlinarith
        have hp_memW : ∀ m, p m ∈ Aᶜ ∩ V := fun m => hballW (Metric.mem_ball.mpr (hp_dist m))
        choose idx hidx using fun m => hCover (p m) (hp_memW m).1
        have hidx_mem : ∀ m, idx m ∈ {i : ℕ | (Q i ∩ V).Nonempty} :=
          fun m => ⟨p m, hidx m, (hp_memW m).2⟩
        let F := {i : ℕ | (Q i ∩ V).Nonempty}
        have hFfin : F.Finite := hVfin
        let fF : ℕ → F := fun m => ⟨idx m, hidx_mem m⟩
        have : Finite F := hFfin.to_subtype
        obtain ⟨⟨j, hjF⟩, hjInf⟩ := Finite.exists_infinite_fiber fF
        have hinf : {m : ℕ | idx m = j}.Infinite := by
          have hset : (fF ⁻¹' ({⟨j, hjF⟩} : Set F)).Infinite := Set.infinite_coe_iff.mp hjInf
          exact hset.mono fun m hm => congrArg Subtype.val hm
        obtain ⟨m₀, hm₀⟩ := hinf.nonempty
        have hjne : Q j ≠ ∅ := fun h => by
          have : p m₀ ∈ Q j := hm₀ ▸ hidx m₀
          rw [h] at this; exact this
        have hxj : x ∈ Q j := by
          refine hMemCube j hjne x fun d => ?_
          have habs : |x d - c j d| ≤ r j := by
            by_contra hgt
            push Not at hgt
            set δ := |x d - c j d| - r j
            have hδ : 0 < δ := by linarith
            obtain ⟨M, hM⟩ := exists_nat_gt (ρ / δ)
            obtain ⟨m, hm, hmM⟩ := hinf.exists_gt M
            have hpm : p m ∈ Q j := hm ▸ hidx m
            have hpm_bd : |p m d - c j d| ≤ r j := by
              rw [(hCube j hjne).2] at hpm
              exact hpm d
            have hdiff : |x d - p m d| ≤ ε m := by
              change |x d - (if d ∈ free x then x d else x d + ε m * σ d)| ≤ ε m
              split_ifs
              · simp [(hε_pos m).le]
              · rw [sub_add_cancel_left, abs_neg, abs_mul, hσ_abs, mul_one, abs_of_pos (hε_pos m)]
            have hε_lt : ε m < δ := by
              have hm_cast : (M : ℝ) < (m : ℝ) := by exact_mod_cast hmM
              have h1 : ρ / δ < (m + 2 : ℝ) * ((n : ℝ) + 1) := by
                have h2 : (M : ℝ) < (m + 2 : ℝ) := by linarith
                have h3 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
                nlinarith
              dsimp [ε]
              rw [div_lt_iff₀ (by positivity)]
              have := (div_lt_iff₀ hδ).mp h1
              linarith
            have htri := abs_sub_le (x d) (p m d) (c j d)
            linarith
          have := abs_le.mp habs
          constructor <;> linarith
        have hj_dir : ∀ d : Fin n,
            (σ d = 1 → c j d - r j ≤ y d ∧ y d < c j d + r j) ∧
            (σ d = -1 → c j d - r j < y d ∧ y d ≤ c j d + r j) := by
          intro d
          have hyj : y ∈ Q j := hBox_sub_Q x hx j hxj hy.1
          obtain ⟨hrj, hbd_jy⟩ := hCubeMem j y hyj
          by_cases hdf : d ∈ free x
          · have hlt_lo : c j d - r j ≤ lSide j x d := by
              dsimp [lSide]; split_ifs
              · linarith
              · exact le_rfl
            have hlt_hi : uSide j x d ≤ c j d + r j := by
              dsimp [uSide]; split_ifs
              · linarith
              · exact le_rfl
            have hyfree := hy.2 d hdf
            have h1 : c j d - r j < y d :=
              lt_of_le_of_lt (hlt_lo.trans (hlo_ge x hx j hxj d)) hyfree.1
            have h2 : y d < c j d + r j :=
              lt_of_lt_of_le hyfree.2 ((hhi_le x hx j hxj d).trans hlt_hi)
            exact ⟨fun _ => ⟨h1.le, h2⟩, fun _ => ⟨h1, h2.le⟩⟩
          · have hyx : y d = x d := by
              have hnf := hnonfree_eq x hx d hdf
              have hyb := hy.1 d
              linarith
            have hpm0 : p m₀ ∈ Q j := hm₀ ▸ hidx m₀
            obtain ⟨_, hbd_pm0⟩ := hCubeMem j (p m₀) hpm0
            have hpm0_d : p m₀ d = x d + ε m₀ * σ d := by
              change (if d ∈ free x then x d else x d + ε m₀ * σ d) = _
              rw [if_neg hdf]
            have hbd0 := hbd_pm0 d
            rw [hpm0_d] at hbd0
            have hε0 := hε_pos m₀
            constructor
            · intro hσ1
              rw [hσ1, mul_one] at hbd0
              exact ⟨(hbd_jy d).1, by linarith⟩
            · intro hσm1
              rw [hσm1, mul_neg, mul_one] at hbd0
              exact ⟨by linarith, (hbd_jy d).2⟩
        let gap : Fin n → ℝ := fun d =>
          if σ d = 1 then min (c k d + r k - y d) (c j d + r j - y d)
          else min (y d - (c k d - r k)) (y d - (c j d - r j))
        have hσ_ne_one : ∀ d, σ d ≠ 1 → σ d = -1 := by
          intro d hσ1
          dsimp [σ] at hσ1 ⊢
          by_cases hlt : y d < c k d + r k
          · rw [if_pos hlt] at hσ1
            exact False.elim (hσ1 rfl)
          · rw [if_neg hlt]
        have hgap_pos : ∀ d : Fin n, 0 < gap d := by
          intro d
          dsimp [gap]
          split_ifs with hσ1
          · have hk1 : y d < c k d + r k := by
              by_contra hnot
              have : σ d = -1 := by dsimp [σ]; rw [if_neg hnot]
              linarith
            have hj1 := ((hj_dir d).1 hσ1).2
            exact lt_min (by linarith) (by linarith)
          · have hσm1 : σ d = -1 := hσ_ne_one d hσ1
            have hk2 : c k d - r k < y d := by
              have hnot : ¬ y d < c k d + r k := by
                intro hlt
                have : σ d = 1 := by dsimp [σ]; rw [if_pos hlt]
                exact hσ1 this
              linarith [(hbd_k d).1, (hbd_k d).2]
            have hj2 := ((hj_dir d).2 hσm1).1
            exact lt_min (by linarith) (by linarith)
        obtain ⟨t, ht_pos, ht_lt⟩ : ∃ t : ℝ, 0 < t ∧ ∀ d : Fin n, t < gap d := by
          by_cases hne_n : (Finset.univ : Finset (Fin n)).Nonempty
          · refine ⟨(Finset.univ.inf' hne_n gap) / 2, ?_, ?_⟩
            · have : 0 < Finset.univ.inf' hne_n gap :=
                (Finset.lt_inf'_iff hne_n).mpr fun d _ => hgap_pos d
              linarith
            · intro d
              have hle : Finset.univ.inf' hne_n gap ≤ gap d :=
                Finset.inf'_le gap (Finset.mem_univ d)
              have hpos : 0 < Finset.univ.inf' hne_n gap :=
                (Finset.lt_inf'_iff hne_n).mpr fun d' _ => hgap_pos d'
              linarith
          · exact ⟨1, zero_lt_one, fun d => False.elim (hne_n ⟨d, Finset.mem_univ d⟩)⟩
        let z : E := WithLp.toLp 2 fun d => y d + t * σ d
        have hzk : z ∈ interior (Q k) := by
          apply hOpenInt k hkne
          intro d
          change c k d - r k < y d + t * σ d ∧ y d + t * σ d < c k d + r k
          have htd := ht_lt d
          dsimp [gap] at htd
          by_cases hσ1 : σ d = 1
          · rw [if_pos hσ1] at htd
            rw [hσ1, mul_one]
            have h1 := lt_of_lt_of_le htd (min_le_left _ _)
            exact ⟨by linarith [(hbd_k d).1], by linarith⟩
          · have hσm1 : σ d = -1 := hσ_ne_one d hσ1
            rw [if_neg hσ1] at htd
            rw [hσm1, mul_neg, mul_one]
            have h1 := lt_of_lt_of_le htd (min_le_left _ _)
            exact ⟨by linarith, by linarith [(hbd_k d).2]⟩
        have hzj : z ∈ interior (Q j) := by
          apply hOpenInt j hjne
          intro d
          change c j d - r j < y d + t * σ d ∧ y d + t * σ d < c j d + r j
          have htd := ht_lt d
          dsimp [gap] at htd
          by_cases hσ1 : σ d = 1
          · rw [if_pos hσ1] at htd
            rw [hσ1, mul_one]
            have h1 := lt_of_lt_of_le htd (min_le_right _ _)
            have hj1 := (hj_dir d).1 hσ1
            exact ⟨by linarith, by linarith⟩
          · have hσm1 : σ d = -1 := hσ_ne_one d hσ1
            rw [if_neg hσ1] at htd
            rw [hσm1, mul_neg, mul_one]
            have h1 := lt_of_lt_of_le htd (min_le_right _ _)
            have hj2 := (hj_dir d).2 hσm1
            exact ⟨by linarith, by linarith⟩
        have hjk : j = k := by
          by_contra hne
          exact Set.disjoint_left.mp (hDisjoint j k hne) hzj hzk
        exact hjk ▸ hxj
    have hsideEq : ∀ j ∈ J x, ∀ d : Fin n,
        lSide j y d = lSide j x d ∧ uSide j y d = uSide j x d := by
      intro j hj d
      obtain ⟨hrj, _⟩ := hCubeMem j x hj
      by_cases hdf : d ∈ free x
      · have hlt : lo x d < hi x d := (Finset.mem_filter.mp hdf).2
        have hlo_ge_j := hlo_ge x hx j hj d
        have hhi_le_j := hhi_le x hx j hj d
        have hybd := hy.2 d hdf
        have hx_ne_hi : x d ≠ c j d + r j := by
          intro heq
          have h1 : lSide j x d = x d := by dsimp [lSide]; rw [if_pos heq]
          have h2 : uSide j x d = c j d + r j := by
            dsimp [uSide]; rw [if_neg (by linarith)]
          linarith
        have hx_ne_lo : x d ≠ c j d - r j := by
          intro heq
          have h1 : uSide j x d = x d := by dsimp [uSide]; rw [if_pos heq]
          have h2 : lSide j x d = c j d - r j := by
            dsimp [lSide]; rw [if_neg (by linarith)]
          linarith
        have hy_ne_hi : y d ≠ c j d + r j := by
          have : uSide j x d = c j d + r j := by dsimp [uSide]; rw [if_neg hx_ne_lo]
          linarith
        have hy_ne_lo : y d ≠ c j d - r j := by
          have : lSide j x d = c j d - r j := by dsimp [lSide]; rw [if_neg hx_ne_hi]
          linarith
        dsimp [lSide, uSide]
        rw [if_neg hy_ne_hi, if_neg hx_ne_hi, if_neg hy_ne_lo, if_neg hx_ne_lo]
        exact ⟨rfl, rfl⟩
      · have hyx : y d = x d := by
          have hnf := hnonfree_eq x hx d hdf
          have hyb := hy.1 d
          linarith
        simp [lSide, uSide, hyx]
    have hloEq : lo y = lo x := by
      funext d
      dsimp [lo]
      rw [← hJxy]
      congr 1
      ext v
      constructor
      · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, (hsideEq j hj d).1.symm⟩
      · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, (hsideEq j hj d).1⟩
    have hhiEq : hi y = hi x := by
      funext d
      dsimp [hi]
      rw [← hJxy]
      congr 1
      ext v
      constructor
      · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, (hsideEq j hj d).2.symm⟩
      · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, (hsideEq j hj d).2⟩
    ext w
    simp [Box, hloEq, hhiEq]
  -- Step 3: cell local finiteness (every Q j meets finitely many Box y)
  have hCellLocFin : ∀ j : ℕ, {B : Set E | ∃ y, y ∉ A ∧ B = Box y ∧ (B ∩ Q j).Nonempty}.Finite := by
    intro j
    by_cases hjEmpty : Q j = ∅
    · have : {B : Set E | ∃ y, y ∉ A ∧ B = Box y ∧ (B ∩ Q j).Nonempty} = ∅ := by
        ext B; simp [hjEmpty]
      rw [this]; exact Set.finite_empty
    · obtain ⟨hrj, hQjeq⟩ := hCube j hjEmpty
      have hQjCompact : IsCompact (Q j) := by
        have hIcc : Q j = WithLp.ofLp ⁻¹' Set.Icc (fun d => c j d - r j) (fun d => c j d + r j) := by
          ext x
          rw [hQjeq]
          simp only [Set.mem_preimage, Set.mem_Icc, Pi.le_def]
          constructor
          · intro h
            exact ⟨fun d => by linarith [(abs_le.mp (h d)).1],
              fun d => by linarith [(abs_le.mp (h d)).2]⟩
          · rintro ⟨hl, hu⟩ d
            rw [abs_le]; constructor <;> linarith [hl d, hu d]
        rw [hIcc]
        exact (PiLp.homeomorph 2 (fun _ : Fin n => ℝ)).isClosedEmbedding.isCompact_preimage
          isCompact_Icc
      choose V hVopen hzV hVfin using fun z : ↥(Q j) => hLocal z.1 (hContained j z.2)
      have hcoverQj : Q j ⊆ ⋃ z : ↥(Q j), V z :=
        fun z hz => Set.mem_iUnion.mpr ⟨⟨z, hz⟩, hzV ⟨z, hz⟩⟩
      obtain ⟨t, ht⟩ := hQjCompact.elim_finite_subcover V hVopen hcoverQj
      let Kj : Set ℕ := {i : ℕ | (Q i ∩ Q j).Nonempty}
      have hKjFin : Kj.Finite := by
        have hsub : Kj ⊆ ⋃ z ∈ t, {i : ℕ | (Q i ∩ V z).Nonempty} := by
          intro i ⟨w, hwi, hwj⟩
          obtain ⟨z, hzt, hwVz⟩ := Set.mem_iUnion₂.mp (ht hwj)
          exact Set.mem_iUnion₂.mpr ⟨z, hzt, w, hwi, hwVz⟩
        exact (t.finite_toSet.biUnion fun z _ => hVfin z).subset hsub
      let Evals : Fin n → Set ℝ := fun d =>
        ⋃ i ∈ Kj, ({c i d - r i, c i d + r i} : Set ℝ)
      have hEvalsFin : ∀ d, (Evals d).Finite := fun d =>
        hKjFin.biUnion fun i _ => (Set.finite_singleton _).insert _
      let Pset : Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
        (Set.pi Set.univ Evals) ×ˢ (Set.pi Set.univ Evals)
      have hPsetFin : Pset.Finite :=
        (Set.Finite.pi fun d => hEvalsFin d).prod (Set.Finite.pi fun d => hEvalsFin d)
      let mkBox : (Fin n → ℝ) × (Fin n → ℝ) → Set E :=
        fun p => {w : E | ∀ d : Fin n, p.1 d ≤ w d ∧ w d ≤ p.2 d}
      refine (hPsetFin.image mkBox).subset ?_
      rintro B ⟨y, hyA, rfl, w, hwBox, hwQj⟩
      refine ⟨(lo y, hi y), ⟨?_, ?_⟩, rfl⟩
      · intro d _
        obtain ⟨i, hiJ, hloEq⟩ := hlo_att y hyA d
        have hiKj : i ∈ Kj := ⟨w, hBox_sub_Q y hyA i hiJ hwBox, hwQj⟩
        refine Set.mem_iUnion₂.mpr ⟨i, hiKj, ?_⟩
        dsimp only []
        rw [hloEq]; dsimp [lSide]
        split_ifs with h
        · rw [h]; right; rfl
        · left; rfl
      · intro d _
        obtain ⟨i, hiJ, hhiEq⟩ := hhi_att y hyA d
        have hiKj : i ∈ Kj := ⟨w, hBox_sub_Q y hyA i hiJ hwBox, hwQj⟩
        refine Set.mem_iUnion₂.mpr ⟨i, hiKj, ?_⟩
        dsimp only []
        rw [hhiEq]; dsimp [uSide]
        split_ifs with h
        · rw [h]; left; rfl
        · right; rfl
  -- Step 4: frontier cells have strictly smaller free.card
  have hFrontier : ∀ x, x ∉ A → ∀ y ∈ Box x \ strictInt x,
      y ∉ A ∧ (free y).card < (free x).card := by
    intro x hx y ⟨hyBox, hyNotInt⟩
    have hyA : y ∉ A := hBox_sub_Ac x hx hyBox
    have hlo_le : ∀ d : Fin n, lo x d ≤ lo y d := by
      intro d
      obtain ⟨i, hiJ, hloEq⟩ := hlo_att x hx d
      have hiJy : i ∈ J y := hBox_sub_Q x hx i hiJ hyBox
      obtain ⟨hri, hbd_y⟩ := hCubeMem i y hiJy
      have hstep : lSide i x d ≤ lSide i y d := by
        dsimp [lSide]
        by_cases h1 : x d = c i d + r i <;> by_cases h2 : y d = c i d + r i
        · rw [if_pos h1, if_pos h2]; linarith
        · exfalso
          have hge : lo x d ≤ y d := (hyBox d).1
          have hle : y d ≤ c i d + r i := (hbd_y d).2
          have hl : lSide i x d = c i d + r i := by dsimp [lSide]; rw [if_pos h1, h1]
          have hlo_ge_i := hlo_ge x hx i hiJ d
          exact h2 (by linarith)
        · rw [if_neg h1, if_pos h2]; linarith
        · rw [if_neg h1, if_neg h2]
      rw [hloEq]
      exact hstep.trans (hlo_ge y hyA i hiJy d)
    have hhi_le' : ∀ d : Fin n, hi y d ≤ hi x d := by
      intro d
      obtain ⟨i, hiJ, hhiEq⟩ := hhi_att x hx d
      have hiJy : i ∈ J y := hBox_sub_Q x hx i hiJ hyBox
      obtain ⟨hri, hbd_y⟩ := hCubeMem i y hiJy
      have hstep : uSide i y d ≤ uSide i x d := by
        dsimp [uSide]
        by_cases h1 : y d = c i d - r i <;> by_cases h2 : x d = c i d - r i
        · rw [if_pos h1, if_pos h2]; linarith
        · rw [if_pos h1, if_neg h2]; linarith
        · exfalso
          have hle : y d ≤ hi x d := (hyBox d).2
          have hge : c i d - r i ≤ y d := (hbd_y d).1
          have hu : uSide i x d = c i d - r i := by dsimp [uSide]; rw [if_pos h2, h2]
          have hhi_le_i := hhi_le x hx i hiJ d
          exact h1 (by linarith)
        · rw [if_neg h1, if_neg h2]
      rw [hhiEq]
      exact (hhi_le y hyA i hiJy d).trans hstep
    have hsub : free y ⊆ free x := by
      intro d hd
      have hlt : lo y d < hi y d := (Finset.mem_filter.mp hd).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ d,
        lt_of_le_of_lt (hlo_le d) (lt_of_lt_of_le hlt (hhi_le' d))⟩
    have hssub : free y ⊂ free x := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun hEq => ?_⟩
      have hnot : ¬ ∀ d ∈ free x, lo x d < y d ∧ y d < hi x d :=
        fun h => hyNotInt ⟨hyBox, h⟩
      push Not at hnot
      obtain ⟨d, hd, hbad⟩ := hnot
      have hdy : d ∈ free y := hEq ▸ hd
      have hyint := (hx_mem_strictInt y hyA).2 d hdy
      have h1 := hlo_le d
      have h2 := hhi_le' d
      have h3 := hyBox d
      by_cases hlt : lo x d < y d
      · have := hbad hlt
        linarith
      · linarith
    exact ⟨hyA, Finset.card_lt_card hssub⟩
  -- Step 5: top cells equal unique Q j with center c j
  have hTopBox : ∀ x, x ∉ A → (free x).card = n →
      ∃ j : ℕ, Box x = Q j ∧ ∀ d : Fin n, (lo x d + hi x d) / 2 = c j d := by
    intro x hx hcard
    have hfreeUniv : free x = Finset.univ :=
      Finset.eq_univ_of_card (free x) (by simpa using hcard)
    have hmemInt : ∀ j ∈ J x, x ∈ interior (Q j) := by
      intro j hj
      have hjne : Q j ≠ ∅ := fun h => by
        have : x ∈ Q j := hj
        rw [h] at this; exact this
      obtain ⟨hrj, hbd⟩ := hCubeMem j x hj
      apply hOpenInt j hjne
      intro d
      have hdf : d ∈ free x := hfreeUniv ▸ Finset.mem_univ d
      have hlt : lo x d < hi x d := (Finset.mem_filter.mp hdf).2
      have hlo_ge_j := hlo_ge x hx j hj d
      have hhi_le_j := hhi_le x hx j hj d
      have hne_lo : x d ≠ c j d - r j := by
        intro heq
        have hu : uSide j x d = x d := by dsimp [uSide]; rw [if_pos heq]
        have hl : lSide j x d = c j d - r j := by dsimp [lSide]; rw [if_neg (by linarith)]
        linarith
      have hne_hi : x d ≠ c j d + r j := by
        intro heq
        have hl : lSide j x d = x d := by dsimp [lSide]; rw [if_pos heq]
        have hu : uSide j x d = c j d + r j := by dsimp [uSide]; rw [if_neg (by linarith)]
        linarith
      exact ⟨lt_of_le_of_ne (hbd d).1 hne_lo.symm, lt_of_le_of_ne (hbd d).2 hne_hi⟩
    obtain ⟨j, hj⟩ := hJne x hx
    have hJeq : J x = {j} := by
      ext i
      constructor
      · intro hi
        by_contra hne
        exact Set.disjoint_left.mp (hDisjoint i j hne) (hmemInt i hi) (hmemInt j hj)
      · intro hi
        rw [Set.mem_singleton_iff] at hi
        exact hi ▸ hj
    have hjne : Q j ≠ ∅ := fun h => by
      have : x ∈ Q j := hj
      rw [h] at this; exact this
    obtain ⟨hrj, hbd⟩ := hCubeMem j x hj
    have hlo_j : ∀ d : Fin n, lo x d = c j d - r j := by
      intro d
      obtain ⟨i, hiJ, hloEq⟩ := hlo_att x hx d
      have hij : i = j := Set.mem_singleton_iff.mp (hJeq ▸ hiJ)
      subst hij
      have hdf : d ∈ free x := hfreeUniv ▸ Finset.mem_univ d
      have hlt : lo x d < hi x d := (Finset.mem_filter.mp hdf).2
      have hhi_le_j := hhi_le x hx i hiJ d
      by_cases h : x d = c i d + r i
      · exfalso
        have hlo_val : lo x d = x d := by rw [hloEq]; dsimp [lSide]; rw [if_pos h]
        have hu : uSide i x d = c i d + r i := by dsimp [uSide]; rw [if_neg (by linarith)]
        linarith
      · rw [hloEq]; dsimp [lSide]; rw [if_neg h]
    have hhi_j : ∀ d : Fin n, hi x d = c j d + r j := by
      intro d
      obtain ⟨i, hiJ, hhiEq⟩ := hhi_att x hx d
      have hij : i = j := Set.mem_singleton_iff.mp (hJeq ▸ hiJ)
      subst hij
      have hdf : d ∈ free x := hfreeUniv ▸ Finset.mem_univ d
      have hlt : lo x d < hi x d := (Finset.mem_filter.mp hdf).2
      have hlo_ge_j := hlo_ge x hx i hiJ d
      by_cases h : x d = c i d - r i
      · exfalso
        have hhi_val : hi x d = x d := by rw [hhiEq]; dsimp [uSide]; rw [if_pos h]
        have hl : lSide i x d = c i d - r i := by dsimp [lSide]; rw [if_neg (by linarith)]
        linarith
      · rw [hhiEq]; dsimp [uSide]; rw [if_neg h]
    refine ⟨j, ?_, fun d => by rw [hlo_j d, hhi_j d]; ring⟩
    ext y
    constructor
    · intro hy
      exact hBox_sub_Q x hx j hj hy
    · intro hy d
      obtain ⟨_, hby⟩ := hCubeMem j y hy
      rw [hlo_j d, hhi_j d]
      exact hby d
  -- Step 6: assemble CWComplex
  let Cell : ℕ → Type := fun k =>
    {B : Set E // ∃ x : E, x ∉ A ∧ B = Box x ∧ (free x).card = k}
  let clamp : ℝ → ℝ := fun u => max (-1) (min 1 u)
  have hclamp_bd : ∀ u, -1 ≤ clamp u ∧ clamp u ≤ 1 := fun u =>
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hclamp_eq : ∀ u, |u| ≤ 1 → clamp u = u := by
    intro u hu
    rw [abs_le] at hu
    dsimp [clamp]
    rw [min_eq_right hu.2, max_eq_right hu.1]
  have hclamp_cont : Continuous clamp := by
    dsimp [clamp]; fun_prop
  let charEquiv : ∀ (k : ℕ) (C : Cell k), PartialEquiv (Fin k → ℝ) (↥(Aᶜ)) := fun k C =>
    let x := Classical.choose C.2
    let hxA : x ∉ A := (Classical.choose_spec C.2).1
    let hcard : (free x).card = k := (Classical.choose_spec C.2).2.2
    let e : Fin k ≃ free x := (Finset.equivFinOfCardEq hcard).symm
    let rawMap : (Fin k → ℝ) → E := fun t =>
      WithLp.toLp 2 fun d =>
        if h : d ∈ free x then
          (lo x d + hi x d) / 2 + clamp (t (e.symm ⟨d, h⟩)) * ((hi x d - lo x d) / 2)
        else lo x d
    have hraw_box : ∀ t, rawMap t ∈ Box x := by
      intro t d
      change lo x d ≤ (if h : d ∈ free x then _ else _) ∧
        (if h : d ∈ free x then _ else _) ≤ hi x d
      split_ifs with h
      · have hlt : lo x d < hi x d := (Finset.mem_filter.mp h).2
        have hc := hclamp_bd (t (e.symm ⟨d, h⟩))
        constructor <;> nlinarith
      · have hnf := hnonfree_eq x hxA d h
        constructor <;> linarith
    { toFun := fun t => ⟨rawMap t, hBox_sub_Ac x hxA (hraw_box t)⟩
      invFun := fun y i =>
        let d := (e i).1
        (y.1 d - (lo x d + hi x d) / 2) / ((hi x d - lo x d) / 2)
      source := Metric.ball (0 : Fin k → ℝ) 1
      target := {y : ↥(Aᶜ) | y.1 ∈ strictInt x}
      map_source' := by
        intro t ht
        change rawMap t ∈ strictInt x
        refine ⟨hraw_box t, fun d hd => ?_⟩
        have hlt : lo x d < hi x d := (Finset.mem_filter.mp hd).2
        have ht' : ∀ i : Fin k, |t i| < 1 := by
          intro i
          have := (dist_pi_lt_iff zero_lt_one).mp (Metric.mem_ball.mp ht) i
          simpa [Real.dist_eq] using this
        have hti := ht' (e.symm ⟨d, hd⟩)
        have hcl : clamp (t (e.symm ⟨d, hd⟩)) = t (e.symm ⟨d, hd⟩) := hclamp_eq _ hti.le
        have hbd := abs_lt.mp hti
        change lo x d < (if h : d ∈ free x then _ else _) ∧
          (if h : d ∈ free x then _ else _) < hi x d
        simp only [hd, ↓reduceDIte, hcl]
        constructor <;> nlinarith
      map_target' := by
        intro y hy
        rw [Metric.mem_ball, dist_pi_lt_iff zero_lt_one]
        intro i
        have hd : (e i).1 ∈ free x := (e i).2
        have hlt : lo x (e i).1 < hi x (e i).1 := (Finset.mem_filter.mp hd).2
        have hybd := hy.2 (e i).1 hd
        simp only [Pi.zero_apply, Real.dist_eq, sub_zero, abs_lt]
        have hpos : 0 < (hi x (e i).1 - lo x (e i).1) / 2 := by linarith
        constructor
        · rw [lt_div_iff₀ hpos]; linarith
        · rw [div_lt_iff₀ hpos]; linarith
      left_inv' := by
        intro t ht
        funext i
        have hd : (e i).1 ∈ free x := (e i).2
        have hlt : lo x (e i).1 < hi x (e i).1 := (Finset.mem_filter.mp hd).2
        have ht' : |t i| < 1 := by
          have := (dist_pi_lt_iff zero_lt_one).mp (Metric.mem_ball.mp ht) i
          simpa [Real.dist_eq] using this
        have hcl : clamp (t i) = t i := hclamp_eq _ ht'.le
        dsimp only []
        change ((if h : (e i).1 ∈ free x then _ else _) - _) / _ = t i
        simp only [hd, ↓reduceDIte]
        have heq : e.symm ⟨(e i).1, hd⟩ = i := by simp
        rw [heq, hcl]
        have hne : (hi x (e i).1 - lo x (e i).1) / 2 ≠ 0 := by linarith
        field_simp [hne]
        ring
      right_inv' := by
        intro y hy
        apply Subtype.ext
        ext d
        change (if h : d ∈ free x then _ else _) = y.1 d
        split_ifs with h
        · have hlt : lo x d < hi x d := (Finset.mem_filter.mp h).2
          have hybd := hy.2 d h
          set i := e.symm ⟨d, h⟩
          have hei : (e i).1 = d := by
            have := e.apply_symm_apply ⟨d, h⟩
            exact congrArg Subtype.val this
          have hpos : 0 < (hi x d - lo x d) / 2 := by linarith
          have hval_lt : |(y.1 d - (lo x d + hi x d) / 2) / ((hi x d - lo x d) / 2)| < 1 := by
            rw [abs_lt]
            constructor
            · rw [lt_div_iff₀ hpos]; linarith
            · rw [div_lt_iff₀ hpos]; linarith
          dsimp only []
          rw [hei, hclamp_eq _ hval_lt.le]
          have hne : (hi x d - lo x d) / 2 ≠ 0 := hpos.ne'
          field_simp [hne]
          ring
        · have hnf := hnonfree_eq x hxA d h
          have hyb := hy.1 d
          linarith }
  have hchar_closedBall : ∀ k (C : Cell k),
      (charEquiv k C) '' Metric.closedBall (0 : Fin k → ℝ) 1 = {y : ↥(Aᶜ) | y.1 ∈ C.1} := by
    intro k C
    set x := Classical.choose C.2
    have hxA : x ∉ A := (Classical.choose_spec C.2).1
    have hCeq : C.1 = Box x := (Classical.choose_spec C.2).2.1
    have hcard : (free x).card = k := (Classical.choose_spec C.2).2.2
    let e : Fin k ≃ free x := (Finset.equivFinOfCardEq hcard).symm
    ext y
    constructor
    · rintro ⟨t, _, rfl⟩
      rw [hCeq]
      intro d
      change lo x d ≤ (if h : d ∈ free x then _ else _) ∧
        (if h : d ∈ free x then _ else _) ≤ hi x d
      split_ifs with h
      · have hlt : lo x d < hi x d := (Finset.mem_filter.mp h).2
        have hc := hclamp_bd (t (e.symm ⟨d, h⟩))
        constructor <;> nlinarith
      · have hnf := hnonfree_eq x hxA d h
        constructor <;> linarith
    · intro hy
      rw [hCeq] at hy
      refine ⟨(charEquiv k C).invFun y, ?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_pi_le_iff zero_le_one]
        intro i
        have hd : (e i).1 ∈ free x := (e i).2
        have hlt : lo x (e i).1 < hi x (e i).1 := (Finset.mem_filter.mp hd).2
        have hyb := hy (e i).1
        change |((y.1 (e i).1 - (lo x (e i).1 + hi x (e i).1) / 2) /
          ((hi x (e i).1 - lo x (e i).1) / 2)) - 0| ≤ 1
        rw [sub_zero, abs_le]
        have hpos : 0 < (hi x (e i).1 - lo x (e i).1) / 2 := by linarith
        constructor
        · rw [le_div_iff₀ hpos]; linarith
        · rw [div_le_iff₀ hpos]; linarith
      · apply Subtype.ext
        ext d
        change (if h : d ∈ free x then _ else _) = y.1 d
        split_ifs with h
        · have hlt : lo x d < hi x d := (Finset.mem_filter.mp h).2
          have hyb := hy d
          set i := e.symm ⟨d, h⟩
          have hei : (e i).1 = d := congrArg Subtype.val (e.apply_symm_apply ⟨d, h⟩)
          have hpos : 0 < (hi x d - lo x d) / 2 := by linarith
          have hval_le : |(y.1 d - (lo x d + hi x d) / 2) / ((hi x d - lo x d) / 2)| ≤ 1 := by
            rw [abs_le]
            constructor
            · rw [le_div_iff₀ hpos]; linarith
            · rw [div_le_iff₀ hpos]; linarith
          dsimp only [charEquiv]
          rw [hei, hclamp_eq _ hval_le]
          have hne : (hi x d - lo x d) / 2 ≠ 0 := hpos.ne'
          field_simp [hne]
          ring
        · have hnf := hnonfree_eq x hxA d h
          have hyb := hy d
          linarith
  have hchar_val_closedBall : ∀ k (C : Cell k),
      Subtype.val '' ((charEquiv k C) '' Metric.closedBall (0 : Fin k → ℝ) 1) = C.1 := by
    intro k C
    rw [hchar_closedBall]
    set x := Classical.choose C.2
    have hxA : x ∉ A := (Classical.choose_spec C.2).1
    have hCeq : C.1 = Box x := (Classical.choose_spec C.2).2.1
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩; exact hy
    · intro hz
      have hzA : z ∉ A := hBox_sub_Ac x hxA (hCeq ▸ hz)
      exact ⟨⟨z, hzA⟩, hz, rfl⟩
  have hchar_left_closedBall : ∀ k (C : Cell k) (t : Fin k → ℝ),
      t ∈ Metric.closedBall (0 : Fin k → ℝ) 1 → (charEquiv k C).invFun (charEquiv k C t) = t := by
    intro k C t ht
    set x := Classical.choose C.2
    have hcard : (free x).card = k := (Classical.choose_spec C.2).2.2
    let e : Fin k ≃ free x := (Finset.equivFinOfCardEq hcard).symm
    funext i
    have hd : (e i).1 ∈ free x := (e i).2
    have hlt : lo x (e i).1 < hi x (e i).1 := (Finset.mem_filter.mp hd).2
    have ht' : |t i| ≤ 1 := by
      have := (dist_pi_le_iff zero_le_one).mp (Metric.mem_closedBall.mp ht) i
      simpa [Real.dist_eq] using this
    have hcl : clamp (t i) = t i := hclamp_eq _ ht'
    dsimp only [charEquiv]
    change ((if h : (e i).1 ∈ free x then _ else _) - _) / _ = t i
    simp only [hd, ↓reduceDIte]
    have heq : e.symm ⟨(e i).1, hd⟩ = i := by simp
    rw [heq, hcl]
    have hne : (hi x (e i).1 - lo x (e i).1) / 2 ≠ 0 := by linarith
    change ((lo x (e i).1 + hi x (e i).1) / 2 + t i * ((hi x (e i).1 - lo x (e i).1) / 2) -
      (lo x (e i).1 + hi x (e i).1) / 2) / ((hi x (e i).1 - lo x (e i).1) / 2) = t i
    rw [add_sub_cancel_left, mul_div_cancel_right₀ _ hne]
  have hCell_inj : Function.Injective (fun j : Σ k, Cell k => j.2.1) := by
    rintro ⟨k₁, C₁⟩ ⟨k₂, C₂⟩ hEq
    dsimp only at hEq
    set x₁ := Classical.choose C₁.2
    set x₂ := Classical.choose C₂.2
    have hx₁ : x₁ ∉ A := (Classical.choose_spec C₁.2).1
    have hB₁ : C₁.1 = Box x₁ := (Classical.choose_spec C₁.2).2.1
    have hc₁ : (free x₁).card = k₁ := (Classical.choose_spec C₁.2).2.2
    have hx₂ : x₂ ∉ A := (Classical.choose_spec C₂.2).1
    have hB₂ : C₂.1 = Box x₂ := (Classical.choose_spec C₂.2).2.1
    have hc₂ : (free x₂).card = k₂ := (Classical.choose_spec C₂.2).2.2
    have hfreeEq : free x₁ = free x₂ := (hBox_eq_imp x₁ hx₁ x₂ hx₂ (hB₁.symm.trans (hEq.trans hB₂))).2.2
    have hkEq : k₁ = k₂ := by rw [← hc₁, ← hc₂, hfreeEq]
    subst hkEq
    congr 1
    exact Subtype.ext hEq
  have hLocFin_cells : ∀ y : ↥(Aᶜ), ∃ V : Set (↥(Aᶜ)), V ∈ nhds y ∧
      {j : Σ k, Cell k |
        (((charEquiv j.1 j.2) '' Metric.closedBall (0 : Fin j.1 → ℝ) 1) ∩ V).Nonempty}.Finite := by
    intro y
    obtain ⟨W, hWopen, hyW, hWfin⟩ := hLocal y.1 y.2
    let V : Set (↥(Aᶜ)) := Subtype.val ⁻¹' W
    refine ⟨V, (hWopen.preimage continuous_subtypeVal).mem_nhds hyW, ?_⟩
    let F : Set ℕ := {i : ℕ | (Q i ∩ W).Nonempty}
    let Bset : Set (Set E) := ⋃ i ∈ F, {B : Set E | ∃ z, z ∉ A ∧ B = Box z ∧ (B ∩ Q i).Nonempty}
    have hBfin : Bset.Finite := hWfin.biUnion fun i _ => hCellLocFin i
    refine (hBfin.preimage hCell_inj.injOn).subset ?_
    rintro ⟨k, C⟩ ⟨w, hwCell, hwV⟩
    rw [hchar_closedBall] at hwCell
    obtain ⟨i, hiw⟩ := hCover w.1 w.2
    have hiF : i ∈ F := ⟨w.1, hiw, hwV⟩
    set x := Classical.choose C.2
    have hxA : x ∉ A := (Classical.choose_spec C.2).1
    have hCeq : C.1 = Box x := (Classical.choose_spec C.2).2.1
    exact Set.mem_iUnion₂.mpr ⟨i, hiF, x, hxA, hCeq, w.1, hwCell, hiw⟩
  have hUnion_cells : ⋃ (k : ℕ) (C : Cell k), (charEquiv k C) '' Metric.closedBall 0 1 = Set.univ := by
    ext y
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    let C : Cell (free y.1).card := ⟨Box y.1, y.1, y.2, rfl, rfl⟩
    refine ⟨(free y.1).card, C, ?_⟩
    rw [hchar_closedBall]
    exact hx_mem_Box y.1 y.2
  let hCW : Topology.CWComplex (Set.univ : Set (↥(Aᶜ))) :=
    { cell := Cell
      map := charEquiv
      source_eq := fun _ _ => rfl
      continuousOn := fun k C => by
        refine Continuous.continuousOn ?_
        apply Continuous.subtype_mk
        refine (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).comp (continuous_pi fun d => ?_)
        dsimp only [charEquiv]
        split_ifs with h
        · exact continuous_const.add
            ((hclamp_cont.comp (continuous_apply _)).mul continuous_const)
        · exact continuous_const
      continuousOn_symm := fun k C => by
        refine Continuous.continuousOn ?_
        refine continuous_pi fun i => ?_
        exact (((PiLp.continuous_apply 2 _ _).comp continuous_subtypeVal).sub continuous_const).div_const _
      pairwiseDisjoint' := by
        rintro ⟨k₁, C₁⟩ _ ⟨k₂, C₂⟩ _ hne
        change Disjoint _ _
        rw [Set.disjoint_left]
        intro y hy₁ hy₂
        have ht₁ : y ∈ (charEquiv k₁ C₁).target := by
          rwa [← (charEquiv k₁ C₁).image_source_eq_target]
        have ht₂ : y ∈ (charEquiv k₂ C₂).target := by
          rwa [← (charEquiv k₂ C₂).image_source_eq_target]
        set x₁ := Classical.choose C₁.2
        set x₂ := Classical.choose C₂.2
        have hx₁ : x₁ ∉ A := (Classical.choose_spec C₁.2).1
        have hB₁ : C₁.1 = Box x₁ := (Classical.choose_spec C₁.2).2.1
        have hx₂ : x₂ ∉ A := (Classical.choose_spec C₂.2).1
        have hB₂ : C₂.1 = Box x₂ := (Classical.choose_spec C₂.2).2.1
        have hEq₁ : Box y.1 = Box x₁ := hStrictInt_Box x₁ hx₁ y.1 ht₁
        have hEq₂ : Box y.1 = Box x₂ := hStrictInt_Box x₂ hx₂ y.1 ht₂
        have hCEq : C₁.1 = C₂.1 := hB₁.trans (hEq₁.symm.trans (hEq₂.trans hB₂.symm))
        exact hne (hCell_inj hCEq)
      mapsTo' := fun k C => by
        set x := Classical.choose C.2
        have hxA : x ∉ A := (Classical.choose_spec C.2).1
        have hCeq : C.1 = Box x := (Classical.choose_spec C.2).2.1
        have hcard : (free x).card = k := (Classical.choose_spec C.2).2.2
        obtain ⟨j₀, hj₀⟩ := hJne x hxA
        have hBfin : {B : Set E | ∃ z, z ∉ A ∧ B = Box z ∧ (B ∩ Q j₀).Nonempty}.Finite :=
          hCellLocFin j₀
        let Im : ∀ m : ℕ, Set (Cell m) := fun m =>
          {D : Cell m | D.1 ∈ {B : Set E | ∃ z, z ∉ A ∧ B = Box z ∧ (B ∩ Q j₀).Nonempty}}
        have hImFin : ∀ m, (Im m).Finite := fun m =>
          hBfin.preimage (fun D₁ _ D₂ _ h => Subtype.ext h)
        refine ⟨fun m => (hImFin m).toFinset, ?_⟩
        intro t ht
        have htCB : t ∈ Metric.closedBall (0 : Fin k → ℝ) 1 := Metric.sphere_subset_closedBall ht
        have hyBox : (charEquiv k C t).1 ∈ Box x := by
          have : charEquiv k C t ∈ (charEquiv k C) '' Metric.closedBall 0 1 := ⟨t, htCB, rfl⟩
          rw [hchar_closedBall, hCeq] at this
          exact this
        have hyNotInt : (charEquiv k C t).1 ∉ strictInt x := by
          intro hyInt
          have hmemB : (charEquiv k C).invFun (charEquiv k C t) ∈ Metric.ball (0 : Fin k → ℝ) 1 :=
            (charEquiv k C).map_target' hyInt
          rw [hchar_left_closedBall k C t htCB] at hmemB
          have hlt : dist t 0 < 1 := Metric.mem_ball.mp hmemB
          have heq : dist t 0 = 1 := Metric.mem_sphere.mp ht
          linarith
        obtain ⟨hyA, hcardLt⟩ := hFrontier x hxA (charEquiv k C t).1 ⟨hyBox, hyNotInt⟩
        set y := (charEquiv k C t).1
        let m := (free y).card
        let D : Cell m := ⟨Box y, y, hyA, rfl, rfl⟩
        have hmLt : m < k := hcard ▸ hcardLt
        have hDmem : D ∈ (hImFin m).toFinset := by
          rw [Set.Finite.mem_toFinset]
          exact ⟨y, hyA, rfl, y, hx_mem_Box y hyA, hBox_sub_Q x hxA j₀ hj₀ hyBox⟩
        refine Set.mem_iUnion₂.mpr ⟨m, hmLt, Set.mem_iUnion₂.mpr ⟨D, hDmem, ?_⟩⟩
        rw [hchar_closedBall]
        exact hx_mem_Box y hyA
      closed' := fun S _ hS => by
        have hLF : LocallyFinite (fun j : Σ k, Cell k =>
            (charEquiv j.1 j.2) '' Metric.closedBall (0 : Fin j.1 → ℝ) 1) := hLocFin_cells
        have hLF_S : LocallyFinite (fun j : Σ k, Cell k =>
            S ∩ (charEquiv j.1 j.2) '' Metric.closedBall (0 : Fin j.1 → ℝ) 1) :=
          hLF.subset fun _ => Set.inter_subset_right
        have hClosedUnion : IsClosed (⋃ j : Σ k, Cell k,
            S ∩ (charEquiv j.1 j.2) '' Metric.closedBall (0 : Fin j.1 → ℝ) 1) :=
          hLF_S.isClosed_iUnion fun j => hS j.1 j.2
        have hEqS : (⋃ j : Σ k, Cell k,
            S ∩ (charEquiv j.1 j.2) '' Metric.closedBall (0 : Fin j.1 → ℝ) 1) = S := by
          ext y
          simp only [Set.mem_iUnion, Set.mem_inter_iff]
          constructor
          · rintro ⟨_, hyS, _⟩; exact hyS
          · intro hyS
            have : y ∈ ⋃ (k : ℕ) (C : Cell k), (charEquiv k C) '' Metric.closedBall 0 1 := by
              rw [hUnion_cells]; trivial
            rcases Set.mem_iUnion₂.mp this with ⟨k, C, hyC⟩
            exact ⟨⟨k, C⟩, hyS, hyC⟩
        rwa [hEqS] at hClosedUnion
      union' := hUnion_cells }
  refine ⟨hCW, ?_, hLocFin_cells, ?_, ?_⟩
  · intro k hk
    refine ⟨fun C => ?_⟩
    obtain ⟨x, _, _, hcard⟩ := C.2
    have hle : (free x).card ≤ n := by
      simpa using Finset.card_le_univ (free x)
    omega
  · intro k C
    change ∃ j : ℕ, Subtype.val '' ((charEquiv k C) '' Metric.closedBall (0 : Fin k → ℝ) 1) ⊆ Q j
    rw [hchar_val_closedBall]
    set x := Classical.choose C.2
    have hxA : x ∉ A := (Classical.choose_spec C.2).1
    have hCeq : C.1 = Box x := (Classical.choose_spec C.2).2.1
    obtain ⟨j, hj⟩ := hJne x hxA
    exact ⟨j, hCeq ▸ hBox_sub_Q x hxA j hj⟩
  · intro C
    change ∃ j : ℕ, Subtype.val '' ((charEquiv n C) '' Metric.closedBall (0 : Fin n → ℝ) 1) = Q j ∧
      (charEquiv n C 0).1 = c j
    rw [hchar_val_closedBall]
    set x := Classical.choose C.2
    have hxA : x ∉ A := (Classical.choose_spec C.2).1
    have hCeq : C.1 = Box x := (Classical.choose_spec C.2).2.1
    have hcard : (free x).card = n := (Classical.choose_spec C.2).2.2
    obtain ⟨j, hBoxQ, hMid⟩ := hTopBox x hxA hcard
    refine ⟨j, hCeq.trans hBoxQ, ?_⟩
    have hfreeUniv : free x = Finset.univ :=
      Finset.eq_univ_of_card (free x) (by simpa using hcard)
    ext d
    have hd : d ∈ free x := hfreeUniv ▸ Finset.mem_univ d
    change (if h : d ∈ free x then _ else _) = c j d
    simp only [hd, ↓reduceDIte]
    have hcl0 : clamp (0 : ℝ) = 0 := hclamp_eq 0 (by norm_num)
    simp only [Pi.zero_apply, hcl0, zero_mul, add_zero]
    exact hMid d


@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.complex_coefficients.compact_finiteness.finite_simplicial_retract.manifold_enr.topological_manifold_enr.compact_lc_retraction.shrinking_cw_decomposition.cell_estimate_transport"]
theorem transfer_whitney_cell_geometry
    (n : ℕ) (A : Set (EuclideanSpace ℝ (Fin n)))
    (Q : ℕ → Set (EuclideanSpace ℝ (Fin n)))
    (c : ℕ → EuclideanSpace ℝ (Fin n))
    (hBounded : ∀ i, Bornology.IsBounded (Q i))
    (hMetric : ∀ i, Q i ≠ ∅ →
      (∀ a : A,
        Metric.diam (Q i) ≤ 4 * (Real.sqrt n + 1) * dist (c i) a.1) ∧
      ∃ a : A,
        dist (c i) a.1 ≤ 4 * (Real.sqrt n + 1) * Metric.diam (Q i))
    (hShrink : ∀ ε : ℝ, 0 < ε → ∀ a : A,
      ∃ V : Set (EuclideanSpace ℝ (Fin n)),
        IsOpen V ∧ a.1 ∈ V ∧
          ∀ i, (Q i ∩ V).Nonempty → Metric.diam (Q i) < ε)
    (hCW : Topology.CWComplex (Set.univ : Set (↥(Aᶜ))))
    (hCellSubset : ∀ k : ℕ, ∀ i : hCW.cell k, ∃ j : ℕ,
      Subtype.val ''
        (@Topology.RelCWComplex.closedCell _ _ (Set.univ : Set (↥(Aᶜ))) ∅
          (@Topology.CWComplex.instRelCWComplex _ _ _ hCW) k i) ⊆ Q j)
    (hTopCell : ∀ i : hCW.cell n, ∃ j : ℕ,
      Subtype.val ''
        (@Topology.RelCWComplex.closedCell _ _ (Set.univ : Set (↥(Aᶜ))) ∅
          (@Topology.CWComplex.instRelCWComplex _ _ _ hCW) n i) = Q j ∧
        (hCW.map n i 0).1 = c j) :
    (∀ i : hCW.cell n,
      (∀ a : A,
        Metric.diam
          (Subtype.val ''
            (@Topology.RelCWComplex.closedCell _ _ (Set.univ : Set (↥(Aᶜ))) ∅
              (@Topology.CWComplex.instRelCWComplex _ _ _ hCW) n i)) ≤
            4 * (Real.sqrt n + 1) * dist ((hCW.map n i) 0).1 a.1) ∧
      ∃ a : A,
        dist ((hCW.map n i) 0).1 a.1 ≤
          4 * (Real.sqrt n + 1) *
            Metric.diam
              (Subtype.val ''
                (@Topology.RelCWComplex.closedCell _ _ (Set.univ : Set (↥(Aᶜ))) ∅
                  (@Topology.CWComplex.instRelCWComplex _ _ _ hCW) n i))) ∧
    (∀ ε : ℝ, 0 < ε → ∀ a : A, ∃ V : Set (EuclideanSpace ℝ (Fin n)),
      IsOpen V ∧ a.1 ∈ V ∧
        ∀ k : ℕ, ∀ i : hCW.cell k,
          ((Subtype.val ''
              (@Topology.RelCWComplex.closedCell _ _ (Set.univ : Set (↥(Aᶜ))) ∅
                (@Topology.CWComplex.instRelCWComplex _ _ _ hCW) k i)) ∩ V).Nonempty →
            Metric.diam
              (Subtype.val ''
                (@Topology.RelCWComplex.closedCell _ _ (Set.univ : Set (↥(Aᶜ))) ∅
                  (@Topology.CWComplex.instRelCWComplex _ _ _ hCW) k i)) < ε) := by
  refine ⟨?_, ?_⟩
  · intro i
    obtain ⟨j, hjEq, hj0⟩ := hTopCell i
    have hImgNe :
        (Subtype.val ''
          (@Topology.RelCWComplex.closedCell _ _ (Set.univ : Set (↥(Aᶜ))) ∅
            (@Topology.CWComplex.instRelCWComplex _ _ _ hCW) n i)).Nonempty := by
      refine ⟨(hCW.map n i 0).1, ?_⟩
      exact ⟨hCW.map n i 0, ⟨0, Metric.mem_closedBall_self zero_le_one, rfl⟩, rfl⟩
    have hQne : Q j ≠ ∅ := by
      intro hQ
      exact hImgNe.ne_empty (hjEq.trans hQ)
    obtain ⟨hUpper, hLower⟩ := hMetric j hQne
    refine ⟨?_, ?_⟩
    · intro a
      rw [hjEq, hj0]
      exact hUpper a
    · obtain ⟨a, ha⟩ := hLower
      refine ⟨a, ?_⟩
      rw [hjEq, hj0]
      exact ha
  · intro ε hε a
    obtain ⟨V, hV, haV, hdiamV⟩ := hShrink ε hε a
    refine ⟨V, hV, haV, ?_⟩
    intro k i hinter
    obtain ⟨j, hjSub⟩ := hCellSubset k i
    have hQinter : (Q j ∩ V).Nonempty := by
      rcases hinter with ⟨x, hxCell, hxV⟩
      exact ⟨x, hjSub hxCell, hxV⟩
    have hdiamQ : Metric.diam (Q j) < ε := hdiamV j hQinter
    exact lt_of_le_of_lt (Metric.diam_mono hjSub (hBounded j)) hdiamQ

@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.complex_coefficients.compact_finiteness.finite_simplicial_retract.manifold_enr.topological_manifold_enr.compact_lc_retraction.shrinking_cw_decomposition"]
theorem exists_shrinking_cw_decomposition
    (n : ℕ) (A : Set (EuclideanSpace ℝ (Fin n))) (hA : IsCompact A)
    (hAne : A.Nonempty) :
    ∃ hCW : Topology.CWComplex (Set.univ : Set (↥(Aᶜ))),
      (∀ k : ℕ, n < k → IsEmpty (hCW.cell k)) ∧
      (∀ y : ↥(Aᶜ), ∃ V : Set (↥(Aᶜ)), V ∈ nhds y ∧
        {j : Σ k, hCW.cell k |
          (((hCW.map j.1 j.2) '' Metric.closedBall (0 : Fin j.1 → ℝ) 1) ∩ V).Nonempty}.Finite) ∧
      (∀ i : hCW.cell n,
        (∀ a : A,
          Metric.diam
            (Subtype.val '' ((hCW.map n i) '' Metric.closedBall (0 : Fin n → ℝ) 1)) ≤
              4 * (Real.sqrt n + 1) * dist ((hCW.map n i) 0).1 a.1) ∧
        ∃ a : A,
          dist ((hCW.map n i) 0).1 a.1 ≤
            4 * (Real.sqrt n + 1) *
              Metric.diam
                (Subtype.val '' ((hCW.map n i) '' Metric.closedBall (0 : Fin n → ℝ) 1))) ∧
      (∀ ε : ℝ, 0 < ε → ∀ a : A, ∃ V : Set (EuclideanSpace ℝ (Fin n)),
        IsOpen V ∧ a.1 ∈ V ∧
          ∀ k : ℕ, ∀ i : hCW.cell k,
            ((Subtype.val ''
                ((hCW.map k i) '' Metric.closedBall (0 : Fin k → ℝ) 1)) ∩ V).Nonempty →
              Metric.diam
                (Subtype.val '' ((hCW.map k i) '' Metric.closedBall (0 : Fin k → ℝ) 1)) < ε) := by
  obtain ⟨Q, c, r, hShape, hContained, hCover, hDisjoint, hMetric, hLocal, hShrink⟩ :=
    exists_variable_scale_whitney_cover n A hA hAne
  obtain ⟨hCW, hDim, hLocFin, hCellSubset, hTopCell⟩ :=
    cubical_faces_give_mathlib_cw n A hA.isClosed Q c r hShape hContained hCover hDisjoint hLocal
  have hBounded : ∀ i, Bornology.IsBounded (Q i) := by
    intro i
    rcases (hShape i).2 with hEmpty | ⟨_, hEq⟩
    · rw [hEmpty]
      exact Bornology.isBounded_empty
    · have hIcc : Q i = WithLp.ofLp ⁻¹' Set.Icc (fun d => c i d - r i) (fun d => c i d + r i) := by
        ext x
        rw [hEq]
        simp only [Set.mem_preimage, Set.mem_Icc, Pi.le_def]
        constructor
        · intro h
          exact ⟨fun d => by linarith [(abs_le.mp (h d)).1],
            fun d => by linarith [(abs_le.mp (h d)).2]⟩
        · rintro ⟨hl, hu⟩ d
          rw [abs_le]; constructor <;> linarith [hl d, hu d]
      rw [hIcc]
      exact ((PiLp.homeomorph 2 (fun _ : Fin n => ℝ)).isClosedEmbedding.isCompact_preimage
        isCompact_Icc).isBounded
  obtain ⟨hComparable, hCellShrink⟩ :=
    transfer_whitney_cell_geometry n A Q c hBounded hMetric hShrink hCW hCellSubset hTopCell
  exact ⟨hCW, hDim, hLocFin, hComparable, hCellShrink⟩

/- Compactness makes the weak local contractibility condition uniform in the point and
in the finitely many cell dimensions.  Nullhomotopic inclusions fill sufficiently small
boundary maps while keeping the image in a prescribed small metric neighborhood. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.complex_coefficients.compact_finiteness.finite_simplicial_retract.manifold_enr.topological_manifold_enr.compact_lc_retraction.uniform_controlled_cell_extension.compact_uniform_nullhomotopic_neighborhood_control"]
theorem compact_uniform_nullhomotopic_neighborhood_control
    (n : ℕ) (A : Set (EuclideanSpace ℝ (Fin n))) (hA : IsCompact A)
    (hLC : LocallyContractibleSpace A) (hAne : A.Nonempty) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ S : Set A, S.Nonempty →
        (∀ x ∈ S, ∀ y ∈ S, dist x.1 y.1 < δ) →
        ∃ a : A, ∃ U V : Set A, ∃ hVU : V ⊆ U,
          V ∈ nhds a ∧ ContinuousMap.Nullhomotopic (ContinuousMap.inclusion hVU) ∧
            S ⊆ V ∧ U ⊆ Metric.ball a (ε / 3) := by
  classical
  intro ε hε
  let W : A → Set A := fun a => Metric.ball a (ε / 3)
  have hW (a : A) : W a ∈ nhds a := Metric.ball_mem_nhds _ (by positivity)
  choose V hVU hVnhds hVNull using fun a => hLC a (W a) (hW a)
  choose r hr hball using fun a => Metric.mem_nhds_iff.mp (hVnhds a)
  have hcover : A ⊆ ⋃ a : A, Metric.ball a.1 (r a / 2) := by
    intro x hx
    let a : A := ⟨x, hx⟩
    have hpos : 0 < r a / 2 := div_pos (hr a) (by norm_num)
    exact Set.mem_iUnion.mpr ⟨a, Metric.mem_ball.mpr (by simpa [a] using hpos)⟩
  obtain ⟨t, ht⟩ := hA.elim_finite_subcover
    (fun a : A => Metric.ball a.1 (r a / 2)) (fun _ => isOpen_ball) hcover
  have htne : t.Nonempty := by
    obtain ⟨x, hx⟩ := hAne
    obtain ⟨a, ha, _⟩ := Set.mem_iUnion₂.mp (ht hx)
    exact ⟨a, ha⟩
  let radii : Finset ℝ := t.image (fun a => r a / 2)
  have hradii : radii.Nonempty := t.image_nonempty.mpr htne
  let δ : ℝ := radii.min' hradii
  have hδ : 0 < δ := by
    change 0 < radii.min' hradii
    obtain ⟨a, ha, haδ⟩ := Finset.mem_image.mp (Finset.min'_mem radii hradii)
    rw [← haδ]
    exact div_pos (hr a) (by norm_num)
  have hδle (a : A) (ha : a ∈ t) : δ ≤ r a / 2 := by
    change radii.min' hradii ≤ r a / 2
    exact Finset.min'_le radii (r a / 2) (Finset.mem_image.mpr ⟨a, ha, rfl⟩)
  refine ⟨δ, hδ, ?_⟩
  intro S hSne hSdiam
  obtain ⟨x, hx⟩ := hSne
  obtain ⟨a, ha, hxa⟩ := Set.mem_iUnion₂.mp (ht x.2)
  refine ⟨a, W a, V a, hVU a, hVnhds a, hVNull a, ?_, ?_⟩
  · intro y hy
    apply hball a
    have hya : dist y a < r a := by
      calc
        dist y a ≤ dist y x + dist x a := dist_triangle y x a
        _ < δ + r a / 2 := add_lt_add (hSdiam y hy x hx) (Metric.mem_ball.mp hxa)
        _ ≤ r a / 2 + r a / 2 := add_le_add (hδle a ha) le_rfl
        _ = r a := by ring
    exact Metric.mem_ball.mpr hya
  · exact Set.Subset.rfl

@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.complex_coefficients.compact_finiteness.finite_simplicial_retract.manifold_enr.topological_manifold_enr.compact_lc_retraction.uniform_controlled_cell_extension.nullhomotopic_sphere_map_extends_to_closed_ball"]
theorem nullhomotopic_sphere_map_extends_to_closed_ball
    (n k : ℕ) (hk : 0 < k) (A : Set (EuclideanSpace ℝ (Fin n)))
    (f : ↥(Metric.sphere (0 : Fin k → ℝ) 1) → A) (hf : Continuous f)
    (U V : Set A) (hVU : V ⊆ U)
    (hNull : ContinuousMap.Nullhomotopic (ContinuousMap.inclusion hVU)) (hfV : ∀ x, f x ∈ V) :
    ∃ F : ↥(Metric.closedBall (0 : Fin k → ℝ) 1) → A,
      Continuous F ∧
        (∀ x : ↥(Metric.sphere (0 : Fin k → ℝ) 1),
          F ⟨x.1, Metric.sphere_subset_closedBall x.2⟩ = f x) ∧
          ∀ x, F x ∈ U := by
  classical
  let S := ↥(Metric.sphere (0 : Fin k → ℝ) 1)
  let B := ↥(Metric.closedBall (0 : Fin k → ℝ) 1)
  let J := ↥(Set.Icc (0 : ℝ) 1)
  let zero : J := ⟨0, by norm_num⟩
  let one : J := ⟨1, by norm_num⟩
  have hsphere : Nonempty S := by
    let i₀ : Fin k := ⟨0, hk⟩
    have hne : (0 : Fin k → ℝ) ≠ Pi.single i₀ (1 : ℝ) := by
      intro h
      have hval := congrFun h i₀
      simp at hval
    let hnt : Nontrivial (Fin k → ℝ) := ⟨⟨0, Pi.single i₀ (1 : ℝ), hne⟩⟩
    have htop : NontrivialTopology (Fin k → ℝ) :=
      (nontrivial_iff_nontrivialTopology).mp hnt
    have hs : (Metric.sphere (0 : Fin k → ℝ) 1).Nonempty :=
      (@NormedSpace.sphere_nonempty (Fin k → ℝ) inferInstance inferInstance htop 0 1).mpr
        (by norm_num)
    rcases hs with ⟨x, hx⟩
    exact ⟨⟨x, hx⟩⟩
  let q : S × J → B := fun p =>
    ⟨(1 - (p.2 : ℝ)) • p.1.1, by
      have hp : ‖p.1.1‖ = 1 := by
        have hp' : dist p.1.1 (0 : Fin k → ℝ) = 1 := p.1.2
        rw [dist_zero_right] at hp'
        exact hp'
      have ht0 : 0 ≤ (p.2 : ℝ) := p.2.2.1
      have ht1 : (p.2 : ℝ) ≤ 1 := p.2.2.2
      change dist ((1 - (p.2 : ℝ)) • p.1.1) (0 : Fin k → ℝ) ≤ (1 : ℝ)
      rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
      rw [hp, mul_one]
      linarith⟩
  have hqcont : Continuous q := by
    dsimp [q, S, J]
    fun_prop
  have hqsurj : Function.Surjective q := by
    intro y
    have hyNorm : ‖y.1‖ ≤ 1 := by
      have hy : dist y.1 (0 : Fin k → ℝ) ≤ (1 : ℝ) := y.2
      simpa [dist_zero_right] using hy
    by_cases hy0 : y.1 = 0
    · obtain ⟨x⟩ := hsphere
      refine ⟨(x, one), ?_⟩
      apply Subtype.ext
      change (1 - (1 : ℝ)) • x.1 = y.1
      rw [hy0]
      norm_num
    · have hypos : 0 < ‖y.1‖ := norm_pos_iff.mpr hy0
      have hxnorm : ‖‖y.1‖⁻¹ • y.1‖ = 1 := by
        calc
          ‖‖y.1‖⁻¹ • y.1‖ = ‖‖y.1‖⁻¹‖ * ‖y.1‖ := norm_smul _ _
          _ = ‖y.1‖⁻¹ * ‖y.1‖ := by
            rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
          _ = 1 := inv_mul_cancel₀ hypos.ne'
      have hx' : dist (‖y.1‖⁻¹ • y.1) (0 : Fin k → ℝ) = 1 := by
        rw [dist_zero_right]
        exact hxnorm
      let x : S := ⟨‖y.1‖⁻¹ • y.1, hx'⟩
      let t : J := ⟨1 - ‖y.1‖, by constructor <;> linarith [norm_nonneg y.1, hyNorm]⟩
      refine ⟨(x, t), ?_⟩
      apply Subtype.ext
      change (1 - (1 - ‖y.1‖)) • (‖y.1‖⁻¹ • y.1) = y.1
      rw [show 1 - (1 - ‖y.1‖) = ‖y.1‖ by ring]
      rw [smul_smul, mul_inv_cancel₀ hypos.ne', one_smul]
  have hqquot : Topology.IsQuotientMap q :=
    Topology.IsQuotientMap.of_surjective_continuous hqsurj hqcont
  let fv : C(S, ↥V) :=
    ⟨fun x => ⟨f x, hfV x⟩, Continuous.subtype_mk hf _⟩
  let fU : C(S, ↥U) := (ContinuousMap.inclusion hVU).comp fv
  have hnull : fU.Nullhomotopic := hNull.comp_left fv
  obtain ⟨u, hu⟩ := hnull
  obtain ⟨H⟩ := hu
  let g : S × J → ↥U := fun p => H (p.2, p.1)
  have hgcont : Continuous g := by
    exact H.continuous_toFun.comp (continuous_snd.prodMk continuous_fst)
  have hgzero (x : S) : g (x, zero) = fU x := by
    simp [g, zero]
  have hgone (x : S) : g (x, one) = u := by
    simp [g, one]
  have hqnorm (p : S × J) : ‖(q p).1‖ = 1 - (p.2 : ℝ) := by
    have hp : ‖p.1.1‖ = 1 := by
      have hp' : dist p.1.1 (0 : Fin k → ℝ) = 1 := p.1.2
      rw [dist_zero_right] at hp'
      exact hp'
    have ht0 : 0 ≤ (p.2 : ℝ) := p.2.2.1
    have ht1 : (p.2 : ℝ) ≤ 1 := p.2.2.2
    dsimp [q]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith), hp, mul_one]
  have hg_fiber : ∀ p p' : S × J, q p = q p' → g p = g p' := by
    rintro ⟨x, t⟩ ⟨y, s⟩ h
    have hv := congrArg Subtype.val h
    have hrs : (t : ℝ) = s := by
      have hn := congrArg norm hv
      rw [hqnorm (x, t), hqnorm (y, s)] at hn
      linarith
    have hts : t = s := Subtype.ext hrs
    subst s
    by_cases ht : t = one
    · subst t
      rw [hgone x, hgone y]
    · have htpos : 0 < 1 - (t : ℝ) := by
        have ht1 : (t : ℝ) ≤ 1 := t.2.2
        have htn : (t : ℝ) ≠ 1 := fun h => ht (Subtype.ext h)
        exact sub_pos.mpr (lt_of_le_of_ne ht1 htn)
      have hxy : x = y := by
        apply Subtype.ext
        apply smul_right_injective _ (ne_of_gt htpos)
        exact hv
      subst y
      rfl
  let F : B → ↥U := fun y => g (Classical.choose (hqsurj y))
  have hFq (p : S × J) : F (q p) = g p := by
    apply hg_fiber
    exact Classical.choose_spec (hqsurj (q p))
  have hFcont : Continuous F := by
    apply hqquot.continuous_iff.mpr
    have hFqfun : F ∘ q = g := by
      funext p
      exact hFq p
    rw [hFqfun]
    exact hgcont
  refine ⟨fun x => (F x).1, continuous_subtype_val.comp hFcont, ?_, ?_⟩
  · intro x
    have hqbound : q (x, zero) = ⟨x.1, Metric.sphere_subset_closedBall x.2⟩ := by
      apply Subtype.ext
      change (1 - (zero : ℝ)) • x.1 = x.1
      simp [zero]
    have hFx := hFq (x, zero)
    rw [hqbound] at hFx
    apply Subtype.ext
    change ((F ⟨x.1, Metric.sphere_subset_closedBall x.2⟩).1 : EuclideanSpace ℝ (Fin n)) = f x
    have h' : ((F ⟨x.1, Metric.sphere_subset_closedBall x.2⟩).1 : EuclideanSpace ℝ (Fin n)) =
        (f x : EuclideanSpace ℝ (Fin n)) := by
      simpa [g, fU, fv, zero] using congrArg (fun a : ↥U => (a.1 : EuclideanSpace ℝ (Fin n))) hFx
    exact h'
  · intro x
    exact (F x).2

@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.complex_coefficients.compact_finiteness.finite_simplicial_retract.manifold_enr.topological_manifold_enr.compact_lc_retraction.uniform_controlled_cell_extension"]
theorem compact_locallyContractible_uniform_cell_extension
    (n : ℕ) (A : Set (EuclideanSpace ℝ (Fin n))) (hA : IsCompact A)
    (hLC : LocallyContractibleSpace A) (hAne : A.Nonempty) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ k : ℕ, 0 < k → k ≤ n →
        ∀ f : ↥(Metric.sphere (0 : Fin k → ℝ) 1) → A, Continuous f →
          (∀ x y : ↥(Metric.sphere (0 : Fin k → ℝ) 1),
            dist (f x).1 (f y).1 < δ) →
          ∃ F : ↥(Metric.closedBall (0 : Fin k → ℝ) 1) → A,
            Continuous F ∧
              (∀ x : ↥(Metric.sphere (0 : Fin k → ℝ) 1),
                F ⟨x.1, Metric.sphere_subset_closedBall x.2⟩ = f x) ∧
                (∀ x y : ↥(Metric.closedBall (0 : Fin k → ℝ) 1),
                  dist (F x).1 (F y).1 < ε) := by
  classical
  intro ε hε
  obtain ⟨δ, hδ, hcontrol⟩ :=
    compact_uniform_nullhomotopic_neighborhood_control n A hA hLC hAne ε hε
  refine ⟨δ, hδ, ?_⟩
  intro k hk hkn f hf hsmall
  let S : Set A := Set.range f
  have hSne : S.Nonempty := by
    have hSphere : Nonempty (↥(Metric.sphere (0 : Fin k → ℝ) 1)) := by
      let i₀ : Fin k := ⟨0, hk⟩
      have hne : (0 : Fin k → ℝ) ≠ Pi.single i₀ (1 : ℝ) := by
        intro h
        have hval := congrFun h i₀
        simp at hval
      let hnt : Nontrivial (Fin k → ℝ) := ⟨⟨0, Pi.single i₀ (1 : ℝ), hne⟩⟩
      have htop : NontrivialTopology (Fin k → ℝ) :=
        (nontrivial_iff_nontrivialTopology).mp hnt
      have hs : (Metric.sphere (0 : Fin k → ℝ) 1).Nonempty :=
        (@NormedSpace.sphere_nonempty (Fin k → ℝ) inferInstance inferInstance htop 0 1).mpr
          (by norm_num)
      rcases hs with ⟨x, hx⟩
      exact ⟨⟨x, hx⟩⟩
    obtain ⟨i⟩ := hSphere
    exact ⟨f i, Set.mem_range_self i⟩
  have hSdiam : ∀ x ∈ S, ∀ y ∈ S, dist x.1 y.1 < δ := by
    intro x hx y hy
    rcases hx with ⟨x', rfl⟩
    rcases hy with ⟨y', rfl⟩
    exact hsmall x' y'
  obtain ⟨a, U, V, hVU, _hVnhds, hVnull, hSV, hUball⟩ :=
    hcontrol S hSne hSdiam
  have hfV : ∀ x, f x ∈ V := fun x => hSV (Set.mem_range_self x)
  obtain ⟨F, hF, hboundary, hFU⟩ :=
    nullhomotopic_sphere_map_extends_to_closed_ball n k hk A f hf U V hVU hVnull hfV
  refine ⟨F, hF, hboundary, ?_⟩
  intro x y
  have hxa : dist (F x).1 a.1 < ε / 3 := hUball (hFU x)
  have hya : dist (F y).1 a.1 < ε / 3 := hUball (hFU y)
  calc
    dist (F x).1 (F y).1 ≤ dist (F x).1 a.1 + dist a.1 (F y).1 := dist_triangle _ _ _
    _ < ε / 3 + ε / 3 := by rw [dist_comm a.1 (F y).1]; exact add_lt_add hxa hya
    _ < ε := by linarith

/- The finite-dimensional inductive cell extension in Hatcher's proof selects a subcomplex
Z of the complement cells and a map on A ∪ Z.  The local size bounds give continuity at A. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.complex_coefficients.compact_finiteness.finite_simplicial_retract.manifold_enr.topological_manifold_enr.compact_lc_retraction.skeleton_by_skeleton_assembly"]
theorem skeleton_by_skeleton_assembly
    (n : ℕ) (A : Set (EuclideanSpace ℝ (Fin n))) (hA : IsCompact A)
    (hAne : A.Nonempty)
    [hCW : Topology.CWComplex (Set.univ : Set (↥(Aᶜ)))]
    (hDim : ∀ k : ℕ, n < k → IsEmpty (hCW.cell k))
    (hLocFin : ∀ y : ↥(Aᶜ), ∃ V : Set (↥(Aᶜ)), V ∈ nhds y ∧
      {j : Σ k, hCW.cell k |
        (((hCW.map j.1 j.2) '' Metric.closedBall (0 : Fin j.1 → ℝ) 1) ∩ V).Nonempty}.Finite)
    (hComparable : ∀ i : hCW.cell n,
      (∀ a : A,
        Metric.diam
          (Subtype.val '' ((hCW.map n i) '' Metric.closedBall (0 : Fin n → ℝ) 1)) ≤
            4 * (Real.sqrt n + 1) * dist ((hCW.map n i) 0).1 a.1) ∧
      ∃ a : A,
        dist ((hCW.map n i) 0).1 a.1 ≤
          4 * (Real.sqrt n + 1) *
            Metric.diam
              (Subtype.val '' ((hCW.map n i) '' Metric.closedBall (0 : Fin n → ℝ) 1)))
    (hShrink : ∀ ε : ℝ, 0 < ε → ∀ a : A, ∃ V : Set (EuclideanSpace ℝ (Fin n)),
      IsOpen V ∧ a.1 ∈ V ∧
        ∀ k : ℕ, ∀ i : hCW.cell k,
          ((Subtype.val ''
              ((hCW.map k i) '' Metric.closedBall (0 : Fin k → ℝ) 1)) ∩ V).Nonempty →
            Metric.diam
              (Subtype.val '' ((hCW.map k i) '' Metric.closedBall (0 : Fin k → ℝ) 1)) < ε)
    (hExtend : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ k : ℕ, 0 < k → k ≤ n →
        ∀ f : ↥(Metric.sphere (0 : Fin k → ℝ) 1) → A, Continuous f →
          (∀ x y : ↥(Metric.sphere (0 : Fin k → ℝ) 1),
            dist (f x).1 (f y).1 < δ) →
          ∃ F : ↥(Metric.closedBall (0 : Fin k → ℝ) 1) → A,
            Continuous F ∧
              (∀ x : ↥(Metric.sphere (0 : Fin k → ℝ) 1),
                F ⟨x.1, Metric.sphere_subset_closedBall x.2⟩ = f x) ∧
                (∀ x y : ↥(Metric.closedBall (0 : Fin k → ℝ) 1),
                  dist (F x).1 (F y).1 < ε)) :
    ∃ Z : Topology.CWComplex.Subcomplex (Set.univ : Set (↥(Aᶜ))),
      A ⊆ interior (A ∪ Subtype.val '' (Z : Set (↥(Aᶜ)))) ∧
      ∃ r : {x : EuclideanSpace ℝ (Fin n) //
          x ∈ A ∪ Subtype.val '' (Z : Set (↥(Aᶜ)))} → A,
          Continuous r ∧ ∀ x : A, r ⟨x.1, Or.inl x.2⟩ = x := by
  cases n with
  | zero =>
      exact skeleton_by_skeleton_assembly_zero_dimensional A hAne
  | succ m =>
      let n := m + 1
      have hn : 0 < n := Nat.succ_pos m
      obtain ⟨Z, r, hfix, hOutside, hZero, hMaximal⟩ :=
        maximal_controlled_cell_extensions n hn A hA hAne
      obtain ⟨hNear, hApproach⟩ :=
        shrinking_cells_give_neighborhood_control n hn A hA hAne hDim hLocFin
          hComparable hShrink hExtend Z r hOutside hZero hMaximal
      refine ⟨Z, hNear, r, ?_, hfix⟩
      exact assembled_retraction_continuous n A Z r hfix hOutside hApproach

/- Hatcher, Algebraic Topology, Appendix A, Theorem A.7. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.complex_coefficients.compact_finiteness.finite_simplicial_retract.manifold_enr.topological_manifold_enr.compact_lc_retraction"]
theorem compact_locallyContractible_neighborhoodRetract
    (n : ℕ) (A : Set (EuclideanSpace ℝ (Fin n))) (hA : IsCompact A)
    (hLC : LocallyContractibleSpace A) :
    ∃ U : Set (EuclideanSpace ℝ (Fin n)),
      IsOpen U ∧
        ∃ hAU : A ⊆ U,
          ∃ q : U → A, Continuous q ∧ ∀ x : A, q ⟨x.1, hAU x.2⟩ = x := by
  by_cases hAne : A.Nonempty
  · obtain ⟨hCW, hDim, hLocFin, hComparable, hShrink⟩ :=
      exists_shrinking_cw_decomposition n A hA hAne
    obtain ⟨Z, hNear, r, hr, hFix⟩ :=
      skeleton_by_skeleton_assembly (hCW := hCW) n A hA hAne hDim hLocFin hComparable hShrink
        (compact_locallyContractible_uniform_cell_extension n A hA hLC hAne)
    let N : Set (EuclideanSpace ℝ (Fin n)) := A ∪ Subtype.val '' (Z : Set (↥(Aᶜ)))
    let U : Set (EuclideanSpace ℝ (Fin n)) := interior N
    let j : U → {x : EuclideanSpace ℝ (Fin n) // x ∈ N} :=
      fun x => ⟨x.1, interior_subset x.2⟩
    have hj : Continuous j := Continuous.subtype_mk continuous_subtype_val
      (fun x => interior_subset x.2)
    have hFix' (x : A) : j ⟨x.1, hNear x.2⟩ = ⟨x.1, Or.inl x.2⟩ := by
      apply Subtype.ext
      rfl
    refine ⟨U, isOpen_interior, hNear, r ∘ j, hr.comp hj, ?_⟩
    intro x
    change r (j ⟨x.1, hNear x.2⟩) = x
    rw [hFix' x]
    exact hFix x
  · have hAempty : A = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx => hAne ⟨x, hx⟩
    subst A
    refine ⟨∅, isOpen_empty, ?_, fun x => x.2.elim, ?_, ?_⟩
    · simp
    · apply continuous_def.mpr
      intro s hs
      have hpre : ((fun x : (∅ : Set (EuclideanSpace ℝ (Fin n))) => x.2.elim) ⁻¹' s) = ∅ := by
        ext x
        exact x.2.elim
      rw [hpre]
      exact isOpen_empty
    · intro x
      exact x.2.elim

end HodgeAtoms
