module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Topology.CWComplex.Classical.Subcomplex
public import Mathlib.Topology.MetricSpace.Bounded

public section

open Set

@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.complex_coefficients.compact_finiteness.finite_simplicial_retract.manifold_enr.topological_manifold_enr.compact_lc_retraction.skeleton_by_skeleton_assembly.shrinking_cells_give_neighborhood_control.small_cell_epsilon_control"]
theorem small_cell_epsilon_control
    (n : ℕ) (A : Set (EuclideanSpace ℝ (Fin n)))
    [hCW : Topology.CWComplex (Set.univ : Set (↥(Aᶜ)))]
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
                  dist (F x).1 (F y).1 < ε))
    (Z : Topology.CWComplex.Subcomplex (Set.univ : Set (↥(Aᶜ))))
    (r : {x : EuclideanSpace ℝ (Fin n) //
          x ∈ A ∪ Subtype.val '' (Z : Set (↥(Aᶜ)))} → A)
    (hOutside : ∀ x, x.1 ∉ A → ContinuousAt r x)
    (hMaximal : ∀ k : ℕ, 0 < k → k ≤ n → ∀ i : hCW.cell k,
            ∀ hb : ∀ x : ↥(Metric.sphere (0 : Fin k → ℝ) 1),
              (hCW.map k i) x.1 ∈ (Z : Set (↥(Aᶜ))),
            ∀ F : ↥(Metric.closedBall (0 : Fin k → ℝ) 1) → A,
              Continuous F →
              (∀ x : ↥(Metric.sphere (0 : Fin k → ℝ) 1),
                F ⟨x.1, Metric.sphere_subset_closedBall x.2⟩ =
                  r ⟨((hCW.map k i) x.1).1, Or.inr ⟨_, hb x, rfl⟩⟩) →
              ∃ hi : ∀ x : ↥(Metric.closedBall (0 : Fin k → ℝ) 1),
                (hCW.map k i) x.1 ∈ (Z : Set (↥(Aᶜ))),
                ∀ x y : ↥(Metric.closedBall (0 : Fin k → ℝ) 1),
                  dist
                    (r ⟨((hCW.map k i) x.1).1, Or.inr ⟨_, hi x, rfl⟩⟩).1
                    (r ⟨((hCW.map k i) y.1).1, Or.inr ⟨_, hi y, rfl⟩⟩).1 ≤
                    2 * Metric.diam (Subtype.val '' Set.range F))
    (a : A) (ε : ℝ) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ η ≤ ε / 4 ∧
      ∀ k : ℕ, 0 < k → k ≤ n → ∀ i : hCW.cell k,
        ∀ hb : ∀ x : ↥(Metric.sphere (0 : Fin k → ℝ) 1),
          (hCW.map k i) x.1 ∈ (Z : Set (↥(Aᶜ))),
        (∀ x : ↥(Metric.sphere (0 : Fin k → ℝ) 1),
          dist (r ⟨((hCW.map k i) x.1).1, Or.inr ⟨_, hb x, rfl⟩⟩).1 a.1 < η) →
        ∃ hi : ∀ x : ↥(Metric.closedBall (0 : Fin k → ℝ) 1),
          (hCW.map k i) x.1 ∈ (Z : Set (↥(Aᶜ))),
          ∀ x : ↥(Metric.closedBall (0 : Fin k → ℝ) 1),
            dist (r ⟨((hCW.map k i) x.1).1, Or.inr ⟨_, hi x, rfl⟩⟩).1 a.1 < ε := by
  obtain ⟨δ, hδ, hext⟩ := hExtend (ε / 4) (by positivity)
  refine ⟨min (δ / 4) (ε / 4), lt_min (by positivity) (by positivity),
    min_le_right _ _, ?_⟩
  intro k hk hkn i hb hnear
  let f : ↥(Metric.sphere (0 : Fin k → ℝ) 1) → A := fun x =>
    r ⟨((hCW.map k i) x.1).1, Or.inr ⟨_, hb x, rfl⟩⟩
  have hc : Continuous (fun x : ↥(Metric.sphere (0 : Fin k → ℝ) 1) =>
      (hCW.map k i) x.1) :=
    continuousOn_iff_continuous_domRestrict.mp
      ((hCW.continuousOn k i).mono Metric.sphere_subset_closedBall)
  have hf : Continuous f := by
    apply continuous_iff_continuousAt.mpr
    intro x
    exact (hOutside _ ((hCW.map k i) x.1).2).comp
      (hc.subtype_val.subtype_mk (fun y => Or.inr ⟨_, hb y, rfl⟩)).continuousAt
  have hpair : ∀ x y, dist (f x).1 (f y).1 < δ := by
    intro x y
    have hx := (hnear x).trans_le (min_le_left _ _)
    have hy := (hnear y).trans_le (min_le_left _ _)
    have ht := dist_triangle (f x).1 a.1 (f y).1
    rw [dist_comm a.1] at ht
    dsimp [f] at ht ⊢
    linarith
  obtain ⟨F, hF, hboundary, hsmall⟩ := hext k hk hkn f hf hpair
  obtain ⟨hi, hdiam⟩ := hMaximal k hk hkn i hb F hF hboundary
  have hFd : Metric.diam (Subtype.val '' Set.range F) ≤ ε / 4 := by
    apply Metric.diam_le_of_forall_dist_le (by positivity)
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩ _ ⟨_, ⟨y, rfl⟩, rfl⟩
    exact (hsmall x y).le
  obtain ⟨z, hz⟩ := Topology.CWComplex.nonempty_cellFrontier
    (C := (Set.univ : Set (↥(Aᶜ)))) (Nat.ne_of_gt hk) i
  obtain ⟨y, hy, _⟩ := hz
  let b : ↥(Metric.sphere (0 : Fin k → ℝ) 1) := ⟨y, hy⟩
  refine ⟨hi, fun x => ?_⟩
  have hd := hdiam x ⟨b.1, Metric.sphere_subset_closedBall b.2⟩
  have hbnear := (hnear b).trans_le (min_le_right _ _)
  have ht := dist_triangle
    (r ⟨((hCW.map k i) x.1).1, Or.inr ⟨_, hi x, rfl⟩⟩).1
    (r ⟨((hCW.map k i) b.1).1,
      Or.inr ⟨_, hi ⟨b.1, Metric.sphere_subset_closedBall b.2⟩, rfl⟩⟩).1 a.1
  linarith

@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.complex_coefficients.compact_finiteness.finite_simplicial_retract.manifold_enr.topological_manifold_enr.compact_lc_retraction.skeleton_by_skeleton_assembly.shrinking_cells_give_neighborhood_control.maximal_extension_neighborhood_coverage"]
theorem maximal_extension_neighborhood_coverage
    (n : ℕ) (A : Set (EuclideanSpace ℝ (Fin n)))
    [hCW : Topology.CWComplex (Set.univ : Set (↥(Aᶜ)))]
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
                  dist (F x).1 (F y).1 < ε))
    (Z : Topology.CWComplex.Subcomplex (Set.univ : Set (↥(Aᶜ))))
    (r : {x : EuclideanSpace ℝ (Fin n) //
          x ∈ A ∪ Subtype.val '' (Z : Set (↥(Aᶜ)))} → A)
    (hOutside : ∀ x, x.1 ∉ A → ContinuousAt r x)
    (hZero : ∀ i : hCW.cell 0, ∃ hi : (hCW.map 0 i) 0 ∈ (Z : Set (↥(Aᶜ))),
            ∀ a : A, dist ((hCW.map 0 i) 0).1
              (r ⟨((hCW.map 0 i) 0).1, Or.inr ⟨_, hi, rfl⟩⟩).1 ≤
                dist ((hCW.map 0 i) 0).1 a.1)
    (hMaximal : ∀ k : ℕ, 0 < k → k ≤ n → ∀ i : hCW.cell k,
            ∀ hb : ∀ x : ↥(Metric.sphere (0 : Fin k → ℝ) 1),
              (hCW.map k i) x.1 ∈ (Z : Set (↥(Aᶜ))),
            ∀ F : ↥(Metric.closedBall (0 : Fin k → ℝ) 1) → A,
              Continuous F →
              (∀ x : ↥(Metric.sphere (0 : Fin k → ℝ) 1),
                F ⟨x.1, Metric.sphere_subset_closedBall x.2⟩ =
                  r ⟨((hCW.map k i) x.1).1, Or.inr ⟨_, hb x, rfl⟩⟩) →
              ∃ hi : ∀ x : ↥(Metric.closedBall (0 : Fin k → ℝ) 1),
                (hCW.map k i) x.1 ∈ (Z : Set (↥(Aᶜ))),
                ∀ x y : ↥(Metric.closedBall (0 : Fin k → ℝ) 1),
                  dist
                    (r ⟨((hCW.map k i) x.1).1, Or.inr ⟨_, hi x, rfl⟩⟩).1
                    (r ⟨((hCW.map k i) y.1).1, Or.inr ⟨_, hi y, rfl⟩⟩).1 ≤
                    2 * Metric.diam (Subtype.val '' Set.range F))
    (a : A) :
    ∀ m : ℕ, m ≤ n → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ k : ℕ, k ≤ m → ∀ i : hCW.cell k,
        ((Subtype.val '' ((hCW.map k i) '' Metric.closedBall (0 : Fin k → ℝ) 1)) ∩
          Metric.ball a.1 δ).Nonempty →
        ∃ hi : ∀ x : ↥(Metric.closedBall (0 : Fin k → ℝ) 1),
          (hCW.map k i) x.1 ∈ (Z : Set (↥(Aᶜ))),
          ∀ x : ↥(Metric.closedBall (0 : Fin k → ℝ) 1),
            dist (r ⟨((hCW.map k i) x.1).1, Or.inr ⟨_, hi x, rfl⟩⟩).1 a.1 < ε := by
  intro m
  induction m with
  | zero =>
    intro _ ε hε
    refine ⟨ε / 2, by positivity, ?_⟩
    intro k hk i hmeet
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
    subst k
    have heq : ∀ x : Fin 0 → ℝ, (hCW.map 0 i) x = (hCW.map 0 i) 0 :=
      fun x => congrArg (hCW.map 0 i) (Subsingleton.elim x 0)
    obtain ⟨hi, hmin⟩ := hZero i
    obtain ⟨p, ⟨_, ⟨x, _, rfl⟩, rfl⟩, hp⟩ := hmeet
    have hp0 : dist ((hCW.map 0 i) 0).1 a.1 < ε / 2 := by
      simpa only [Metric.mem_ball, heq x] using hp
    have hi' : ∀ x : ↥(Metric.closedBall (0 : Fin 0 → ℝ) 1),
        (hCW.map 0 i) x.1 ∈ (Z : Set (↥(Aᶜ))) := by
      intro x
      simpa only [heq x.1] using hi
    refine ⟨hi', fun x => ?_⟩
    have hmin' := hmin a
    have ht := dist_triangle
      (r ⟨((hCW.map 0 i) 0).1, Or.inr ⟨_, hi, rfl⟩⟩).1
      ((hCW.map 0 i) 0).1 a.1
    rw [dist_comm ((hCW.map 0 i) 0).1 (r _).1] at hmin'
    simp only [heq x.1]
    linarith
  | succ m ih =>
    intro hm ε hε
    obtain ⟨η, hη, hηε, hstep⟩ :=
      small_cell_epsilon_control n A hExtend Z r hOutside hMaximal a ε hε
    obtain ⟨ρ, hρ, hprev⟩ := ih (Nat.le_of_succ_le hm) η hη
    obtain ⟨V, hV, haV, hsmall⟩ := hShrink (ρ / 2) (by positivity) a
    obtain ⟨σ, hσ, hσV⟩ := Metric.isOpen_iff.mp hV a.1 haV
    refine ⟨min (ρ / 2) σ, lt_min (by positivity) hσ, ?_⟩
    intro k hkm i hmeet
    by_cases hkm' : k ≤ m
    · have hmeetBig :
          ((Subtype.val '' ((hCW.map k i) '' Metric.closedBall (0 : Fin k → ℝ) 1)) ∩
            Metric.ball a.1 ρ).Nonempty := by
        rcases hmeet with ⟨p, hp, hpa⟩
        change dist p a.1 < min (ρ / 2) σ at hpa
        exact ⟨p, hp, (hpa.trans_le (min_le_left _ _)).trans (by linarith)⟩
      obtain ⟨hi, hri⟩ := hprev k hkm' i hmeetBig
      exact ⟨hi, fun x => (hri x).trans_le (hηε.trans (by linarith))⟩
    · have hk : 0 < k := by omega
      obtain ⟨p, hp, hpa⟩ := hmeet
      change dist p a.1 < min (ρ / 2) σ at hpa
      have hdiam : Metric.diam
          (Subtype.val '' ((hCW.map k i) '' Metric.closedBall (0 : Fin k → ℝ) 1)) <
          ρ / 2 :=
        hsmall k i ⟨p, hp, hσV (Metric.mem_ball.mpr (hpa.trans_le (min_le_right _ _)))⟩
      have hbounded : Bornology.IsBounded
          (Subtype.val '' ((hCW.map k i) '' Metric.closedBall (0 : Fin k → ℝ) 1)) :=
        (Topology.CWComplex.isCompact_closedCell
          (C := (Set.univ : Set (↥(Aᶜ)))) (n := k) (i := i)).image
            continuous_subtype_val |>.isBounded
      have hboundary : ∀ x : ↥(Metric.sphere (0 : Fin k → ℝ) 1),
          ∃ hx : (hCW.map k i) x.1 ∈ (Z : Set (↥(Aᶜ))),
            dist (r ⟨((hCW.map k i) x.1).1, Or.inr ⟨_, hx, rfl⟩⟩).1 a.1 < η := by
        intro x
        have hxc : ((hCW.map k i) x.1).1 ∈
            Subtype.val '' ((hCW.map k i) '' Metric.closedBall (0 : Fin k → ℝ) 1) :=
          ⟨_, ⟨x.1, Metric.sphere_subset_closedBall x.2, rfl⟩, rfl⟩
        have hxa : dist ((hCW.map k i) x.1).1 a.1 < ρ := by
          have hd := Metric.dist_le_diam_of_mem hbounded hxc hp
          have hpa' := hpa.trans_le (min_le_left _ _)
          have ht := dist_triangle ((hCW.map k i) x.1).1 p a.1
          linarith
        obtain ⟨I, hI⟩ := Topology.CWComplex.cellFrontier_subset_finite_closedCell
          (C := (Set.univ : Set (↥(Aᶜ)))) k i
        have hxI := hI ⟨x.1, x.2, rfl⟩
        simp only [Set.mem_iUnion] at hxI
        obtain ⟨l, hl, j, _, hxj⟩ := hxI
        obtain ⟨hj, hrj⟩ := hprev l (by omega) j
          ⟨((hCW.map k i) x.1).1, ⟨_, hxj, rfl⟩, hxa⟩
        obtain ⟨y, hy, hyeq⟩ := hxj
        change (hCW.map l j) y = (hCW.map k i) x.1 at hyeq
        have hx : (hCW.map k i) x.1 ∈ (Z : Set (↥(Aᶜ))) := by
          simpa only [hyeq] using hj ⟨y, hy⟩
        refine ⟨hx, ?_⟩
        simpa only [hyeq] using hrj ⟨y, hy⟩
      choose hb hnear using hboundary
      exact hstep k hk (hkm.trans hm) i hb hnear

@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.complex_coefficients.compact_finiteness.finite_simplicial_retract.manifold_enr.topological_manifold_enr.compact_lc_retraction.skeleton_by_skeleton_assembly.shrinking_cells_give_neighborhood_control"]
theorem shrinking_cells_give_neighborhood_control
    (n : ℕ) (hn : 0 < n) (A : Set (EuclideanSpace ℝ (Fin n))) (hA : IsCompact A)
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
                  dist (F x).1 (F y).1 < ε))
    (Z : Topology.CWComplex.Subcomplex (Set.univ : Set (↥(Aᶜ))))
    (r : {x : EuclideanSpace ℝ (Fin n) //
          x ∈ A ∪ Subtype.val '' (Z : Set (↥(Aᶜ)))} → A)
    (hOutside : ∀ x, x.1 ∉ A → ContinuousAt r x)
    (hZero : ∀ i : hCW.cell 0, ∃ hi : (hCW.map 0 i) 0 ∈ (Z : Set (↥(Aᶜ))),
            ∀ a : A, dist ((hCW.map 0 i) 0).1
              (r ⟨((hCW.map 0 i) 0).1, Or.inr ⟨_, hi, rfl⟩⟩).1 ≤
                dist ((hCW.map 0 i) 0).1 a.1)
    (hMaximal : ∀ k : ℕ, 0 < k → k ≤ n → ∀ i : hCW.cell k,
            ∀ hb : ∀ x : ↥(Metric.sphere (0 : Fin k → ℝ) 1),
              (hCW.map k i) x.1 ∈ (Z : Set (↥(Aᶜ))),
            ∀ F : ↥(Metric.closedBall (0 : Fin k → ℝ) 1) → A,
              Continuous F →
              (∀ x : ↥(Metric.sphere (0 : Fin k → ℝ) 1),
                F ⟨x.1, Metric.sphere_subset_closedBall x.2⟩ =
                  r ⟨((hCW.map k i) x.1).1, Or.inr ⟨_, hb x, rfl⟩⟩) →
              ∃ hi : ∀ x : ↥(Metric.closedBall (0 : Fin k → ℝ) 1),
                (hCW.map k i) x.1 ∈ (Z : Set (↥(Aᶜ))),
                ∀ x y : ↥(Metric.closedBall (0 : Fin k → ℝ) 1),
                  dist
                    (r ⟨((hCW.map k i) x.1).1, Or.inr ⟨_, hi x, rfl⟩⟩).1
                    (r ⟨((hCW.map k i) y.1).1, Or.inr ⟨_, hi y, rfl⟩⟩).1 ≤
                    2 * Metric.diam (Subtype.val '' Set.range F)) :
    A ⊆ interior (A ∪ Subtype.val '' (Z : Set (↥(Aᶜ)))) ∧
      (∀ a : A, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
        ∀ x, x.1 ∉ A → dist x.1 a.1 < δ → dist (r x).1 a.1 < ε) := by
  have _ := hn
  have _ := hA
  have _ := hAne
  have _ := hLocFin
  have _ := hComparable
  have hcell : ∀ y : ↥(Aᶜ), ∃ k : ℕ, k ≤ n ∧ ∃ i : hCW.cell k,
      ∃ x : Fin k → ℝ, x ∈ Metric.closedBall 0 1 ∧ (hCW.map k i) x = y := by
    intro y
    have hy : y ∈ ⋃ (k : ℕ) (i : hCW.cell k), Topology.CWComplex.closedCell
        (C := (Set.univ : Set (↥(Aᶜ)))) k i := by
      have hy := Set.mem_univ y
      rw [← Topology.CWComplex.union (C := (Set.univ : Set (↥(Aᶜ))))] at hy
      exact hy
    simp only [Set.mem_iUnion] at hy
    obtain ⟨k, i, hy⟩ := hy
    have hkn : k ≤ n := by
      by_contra hkn
      exact (hDim k (by omega)).false i
    obtain ⟨x, hx, hxy⟩ := hy
    exact ⟨k, hkn, i, x, hx, hxy⟩
  have hpoint : ∀ a : A, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ y : ↥(Aᶜ), dist y.1 a.1 < δ → ∃ hy : y ∈ (Z : Set (↥(Aᶜ))),
        dist (r ⟨y.1, Or.inr ⟨y, hy, rfl⟩⟩).1 a.1 < ε := by
    intro a ε hε
    obtain ⟨δ, hδ, hcontrol⟩ := maximal_extension_neighborhood_coverage
      n A hShrink hExtend Z r hOutside hZero hMaximal a n le_rfl ε hε
    refine ⟨δ, hδ, ?_⟩
    intro y hynear
    obtain ⟨k, hkn, i, x, hx, hxy⟩ := hcell y
    have hmeet :
        ((Subtype.val '' ((hCW.map k i) '' Metric.closedBall (0 : Fin k → ℝ) 1)) ∩
          Metric.ball a.1 δ).Nonempty :=
      ⟨y.1, ⟨y, ⟨x, hx, hxy⟩, rfl⟩, hynear⟩
    obtain ⟨hi, hri⟩ := hcontrol k hkn i hmeet
    have hy : y ∈ (Z : Set (↥(Aᶜ))) := by
      simpa only [hxy] using hi ⟨x, hx⟩
    refine ⟨hy, ?_⟩
    simpa only [hxy] using hri ⟨x, hx⟩
  constructor
  · intro a ha
    obtain ⟨δ, hδ, hcontrol⟩ := hpoint ⟨a, ha⟩ 1 zero_lt_one
    apply mem_interior_iff_mem_nhds.mpr
    apply Filter.mem_of_superset (Metric.ball_mem_nhds a hδ)
    intro x hx
    by_cases hxA : x ∈ A
    · exact Or.inl hxA
    · obtain ⟨hz, _⟩ := hcontrol ⟨x, hxA⟩ hx
      exact Or.inr ⟨⟨x, hxA⟩, hz, rfl⟩
  · intro a ε hε
    obtain ⟨δ, hδ, hcontrol⟩ := hpoint a ε hε
    refine ⟨δ, hδ, ?_⟩
    intro x hx hxa
    obtain ⟨hy, hynear⟩ := hcontrol ⟨x.1, hx⟩ hxa
    exact hynear
