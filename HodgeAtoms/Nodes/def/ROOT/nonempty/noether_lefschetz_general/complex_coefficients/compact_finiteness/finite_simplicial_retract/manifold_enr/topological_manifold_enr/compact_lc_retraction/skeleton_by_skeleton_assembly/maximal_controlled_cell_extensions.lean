module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Topology.CWComplex.Classical.Subcomplex
public import Mathlib.Topology.MetricSpace.Bounded

@[expose] public section

open Set

@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.complex_coefficients.compact_finiteness.finite_simplicial_retract.manifold_enr.topological_manifold_enr.compact_lc_retraction.skeleton_by_skeleton_assembly.maximal_controlled_cell_extensions"]
theorem maximal_controlled_cell_extensions
    (n : ℕ) (hn : 0 < n) (A : Set (EuclideanSpace ℝ (Fin n))) (hA : IsCompact A)
    (hAne : A.Nonempty)
    [hCW : Topology.CWComplex (Set.univ : Set (↥(Aᶜ)))] :
    ∃ Z : Topology.CWComplex.Subcomplex (Set.univ : Set (↥(Aᶜ))),
      ∃ r : {x : EuclideanSpace ℝ (Fin n) //
          x ∈ A ∪ Subtype.val '' (Z : Set (↥(Aᶜ)))} → A,
        (∀ x : A, r ⟨x.1, Or.inl x.2⟩ = x) ∧
        (∀ x, x.1 ∉ A → ContinuousAt r x) ∧
        (∀ i : hCW.cell 0, ∃ hi : (hCW.map 0 i) 0 ∈ (Z : Set (↥(Aᶜ))),
            ∀ a : A, dist ((hCW.map 0 i) 0).1
              (r ⟨((hCW.map 0 i) 0).1, Or.inr ⟨_, hi, rfl⟩⟩).1 ≤
                dist ((hCW.map 0 i) 0).1 a.1) ∧
        (∀ k : ℕ, 0 < k → k ≤ n → ∀ i : hCW.cell k,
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
                    2 * Metric.diam (Subtype.val '' Set.range F)) := by
  classical
  let X := ↥(Aᶜ)
  let C : Set X := Set.univ
  obtain ⟨a₀, ha₀⟩ := hAne
  let aDefault : A := ⟨a₀, ha₀⟩
  have nearest : ∀ y : X, ∃ a : A, ∀ b : A, dist y.1 a.1 ≤ dist y.1 b.1 := by
    intro y
    obtain ⟨a, ha, hmin⟩ := hA.exists_isMinOn ⟨a₀, ha₀⟩
      (continuous_const.dist continuous_id).continuousOn
    exact ⟨⟨a, ha⟩, fun b ↦ hmin b.2⟩
  have boundedImage : ∀ {k : ℕ} (F : ↥(Metric.closedBall (0 : Fin k → ℝ) 1) → A),
      Bornology.IsBounded (Subtype.val '' Set.range F) := by
    intro k F
    exact hA.isBounded.subset (by rintro _ ⟨a, _, rfl⟩; exact a.2)
  have select : ∀ (k : ℕ) (i : hCW.cell k) (g : X → A),
      (∃ F : ↥(Metric.closedBall (0 : Fin k → ℝ) 1) → A,
        Continuous F ∧ ∀ x : ↥(Metric.sphere (0 : Fin k → ℝ) 1),
          F ⟨x.1, Metric.sphere_subset_closedBall x.2⟩ = g (hCW.map k i x.1)) →
      ∃ F : ↥(Metric.closedBall (0 : Fin k → ℝ) 1) → A,
        Continuous F ∧
        (∀ x : ↥(Metric.sphere (0 : Fin k → ℝ) 1),
          F ⟨x.1, Metric.sphere_subset_closedBall x.2⟩ = g (hCW.map k i x.1)) ∧
        (∀ G : ↥(Metric.closedBall (0 : Fin k → ℝ) 1) → A,
          Continuous G →
          (∀ x : ↥(Metric.sphere (0 : Fin k → ℝ) 1),
            G ⟨x.1, Metric.sphere_subset_closedBall x.2⟩ = g (hCW.map k i x.1)) →
          ∀ x y, dist (F x).1 (F y).1 ≤ 2 * Metric.diam (Subtype.val '' Set.range G)) ∧
        (k = 0 → ∀ b : A,
          dist (hCW.map k i 0).1 (F ⟨0, by simp⟩).1 ≤ dist (hCW.map k i 0).1 b.1) := by
    intro k i g hnonempty
    by_cases hk : k = 0
    · subst k
      obtain ⟨a, ha⟩ := nearest (hCW.map 0 i 0)
      refine ⟨fun _ ↦ a, continuous_const, ?_, ?_, ?_⟩
      · intro x
        have : (Metric.sphere (0 : Fin 0 → ℝ) 1) = ∅ :=
          Metric.sphere_eq_empty_of_subsingleton (by norm_num)
        have hx : x.1 ∈ (∅ : Set (Fin 0 → ℝ)) := this ▸ x.2
        exact hx.elim
      · intro G hG hb x y
        simpa using mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) Metric.diam_nonneg
      · exact fun _ ↦ ha
    · by_cases hconst : ∃ a : A, ∀ x : ↥(Metric.sphere (0 : Fin k → ℝ) 1),
          g (hCW.map k i x.1) = a
      · obtain ⟨a, ha⟩ := hconst
        refine ⟨fun _ ↦ a, continuous_const, fun x ↦ (ha x).symm, ?_, ?_⟩
        · intro G hG hb x y
          simpa using mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) Metric.diam_nonneg
        · exact fun h ↦ (hk h).elim
      · have hx : ∃ x : ↥(Metric.sphere (0 : Fin k → ℝ) 1),
            g (hCW.map k i x.1) ≠ aDefault := by
          by_contra h
          exact hconst ⟨aDefault, by simpa using h⟩
        obtain ⟨x, _⟩ := hx
        have hy : ∃ y : ↥(Metric.sphere (0 : Fin k → ℝ) 1),
            g (hCW.map k i y.1) ≠ g (hCW.map k i x.1) := by
          by_contra h
          exact hconst ⟨g (hCW.map k i x.1), by simpa using h⟩
        obtain ⟨y, hy⟩ := hy
        let T : Set ℝ := {d | ∃ F : ↥(Metric.closedBall (0 : Fin k → ℝ) 1) → A,
          Continuous F ∧
          (∀ z : ↥(Metric.sphere (0 : Fin k → ℝ) 1),
            F ⟨z.1, Metric.sphere_subset_closedBall z.2⟩ = g (hCW.map k i z.1)) ∧
          d = Metric.diam (Subtype.val '' Set.range F)}
        have hT : T.Nonempty := by
          obtain ⟨F, hF, hb⟩ := hnonempty
          exact ⟨_, F, hF, hb, rfl⟩
        have hbound : BddBelow T := ⟨0, by rintro d ⟨F, _, _, rfl⟩; exact Metric.diam_nonneg⟩
        have hpositive : 0 < sInf T := by
          have hd : 0 < dist (g (hCW.map k i y.1)).1 (g (hCW.map k i x.1)).1 :=
            dist_pos.mpr (fun h ↦ hy (Subtype.ext h))
          apply hd.trans_le
          apply le_csInf hT
          rintro d ⟨F, hF, hb, rfl⟩
          rw [← hb y, ← hb x]
          exact Metric.dist_le_diam_of_mem (boundedImage F)
            ⟨_, ⟨_, rfl⟩, rfl⟩ ⟨_, ⟨_, rfl⟩, rfl⟩
        obtain ⟨d, ⟨F, hF, hb, hd⟩, hdlt⟩ :=
          exists_lt_of_csInf_lt hT (show sInf T < 2 * sInf T by linarith)
        refine ⟨F, hF, hb, ?_, fun h ↦ (hk h).elim⟩
        intro G hG hGb u v
        have hlow : sInf T ≤ Metric.diam (Subtype.val '' Set.range G) :=
          csInf_le hbound ⟨G, hG, hGb, rfl⟩
        have hp := Metric.dist_le_diam_of_mem (boundedImage F)
          (show (F u).1 ∈ Subtype.val '' Set.range F from ⟨_, ⟨u, rfl⟩, rfl⟩)
          (show (F v).1 ∈ Subtype.val '' Set.range F from ⟨_, ⟨v, rfl⟩, rfl⟩)
        linarith
  have cellContinuous : ∀ (k : ℕ) (i : hCW.cell k) (g : X → A),
      Continuous (fun x : ↥(Metric.closedBall (0 : Fin k → ℝ) 1) ↦ g (hCW.map k i x.1)) →
      ContinuousOn g (Topology.CWComplex.closedCell (C := C) k i) := by
    intro k i g hg
    let q : ↥(Metric.closedBall (0 : Fin k → ℝ) 1) →
        ↥(Topology.CWComplex.closedCell (C := C) k i) :=
      fun x ↦ ⟨hCW.map k i x.1, ⟨x.1, x.2, rfl⟩⟩
    have hq : Continuous q :=
      (hCW.continuousOn k i).domRestrict.subtype_mk _
    have hsurj : Function.Surjective q := by
      rintro ⟨_, x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
    exact continuousOn_iff_continuous_domRestrict.mpr
      ((Topology.IsQuotientMap.of_surjective_continuous hsurj hq).continuous_iff.mpr hg)
  have weakContinuous : ∀ (Z : Topology.CWComplex.Subcomplex C) (g : X → A),
      (∀ k (i : Z.I k), Continuous
        (fun x : ↥(Metric.closedBall (0 : Fin k → ℝ) 1) ↦ g (hCW.map k i.1 x.1))) →
      ContinuousOn g Z := by
    intro Z g hg
    apply continuousOn_iff_isClosed.mpr
    intro t ht
    have hc : IsClosed ((Z : Set X) ∩ g ⁻¹' t) := by
      apply (Topology.CWComplex.closed (Z : Set X) _ inter_subset_left).mpr
      intro k i
      have hsub := Z.closedCell_subset_of_mem i.2
      have heq : ((Z : Set X) ∩ g ⁻¹' t) ∩
          Topology.CWComplex.closedCell (C := (Z : Set X)) k i =
          Topology.CWComplex.closedCell (C := C) k i.1 ∩ g ⁻¹' t := by
        ext x
        change (x ∈ Z ∧ g x ∈ t) ∧ x ∈ Topology.CWComplex.closedCell (C := C) k i.1 ↔ _
        exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨hsub h.1, h.2⟩, h.1⟩⟩
      rw [heq]
      exact (cellContinuous k i.1 g (hg k i)).preimage_isClosed_of_isClosed
        Topology.CWComplex.isClosed_closedCell ht
    refine ⟨_, hc, ?_⟩
    ext x
    simp only [mem_inter_iff, mem_preimage]
    tauto
  have construction : ∀ d : ℕ,
      ∃ Z : Topology.CWComplex.Subcomplex C, ∃ g : X → A,
        ((Z : Set X) ⊆ Topology.CWComplex.skeletonLT C d) ∧
        ContinuousOn g Z ∧
        (0 < d → ∀ i : hCW.cell 0,
          hCW.map 0 i 0 ∈ (Z : Set X) ∧
          ∀ a : A, dist (hCW.map 0 i 0).1 (g (hCW.map 0 i 0)).1 ≤
            dist (hCW.map 0 i 0).1 a.1) ∧
        (∀ k : ℕ, 0 < k → k < d → ∀ i : hCW.cell k,
          (∀ x : ↥(Metric.sphere (0 : Fin k → ℝ) 1), hCW.map k i x.1 ∈ (Z : Set X)) →
          ∀ F : ↥(Metric.closedBall (0 : Fin k → ℝ) 1) → A,
            Continuous F →
            (∀ x : ↥(Metric.sphere (0 : Fin k → ℝ) 1),
              F ⟨x.1, Metric.sphere_subset_closedBall x.2⟩ = g (hCW.map k i x.1)) →
            (∀ x : ↥(Metric.closedBall (0 : Fin k → ℝ) 1), hCW.map k i x.1 ∈ (Z : Set X)) ∧
            ∀ x y : ↥(Metric.closedBall (0 : Fin k → ℝ) 1),
              dist (g (hCW.map k i x.1)).1 (g (hCW.map k i y.1)).1 ≤
                2 * Metric.diam (Subtype.val '' Set.range F)) := by
    intro d
    induction d with
    | zero =>
      refine ⟨Topology.CWComplex.skeletonLT C 0, fun _ ↦ aDefault, subset_rfl,
        continuousOn_const, ?_, ?_⟩
      · omega
      · intro k hk hkd
        omega
    | succ d ih =>
      obtain ⟨Z, g, hZsk, hg, hnear, hmax⟩ := ih
      let S : Set (hCW.cell d) := {i |
        (∀ x : ↥(Metric.sphere (0 : Fin d → ℝ) 1), hCW.map d i x.1 ∈ (Z : Set X)) ∧
        ∃ F : ↥(Metric.closedBall (0 : Fin d → ℝ) 1) → A,
          Continuous F ∧ ∀ x : ↥(Metric.sphere (0 : Fin d → ℝ) 1),
            F ⟨x.1, Metric.sphere_subset_closedBall x.2⟩ = g (hCW.map d i x.1)}
      have hsel : ∀ i : S, ∃ F : ↥(Metric.closedBall (0 : Fin d → ℝ) 1) → A,
          Continuous F ∧
          (∀ x : ↥(Metric.sphere (0 : Fin d → ℝ) 1),
            F ⟨x.1, Metric.sphere_subset_closedBall x.2⟩ = g (hCW.map d i.1 x.1)) ∧
          (∀ G : ↥(Metric.closedBall (0 : Fin d → ℝ) 1) → A, Continuous G →
            (∀ x : ↥(Metric.sphere (0 : Fin d → ℝ) 1),
              G ⟨x.1, Metric.sphere_subset_closedBall x.2⟩ = g (hCW.map d i.1 x.1)) →
            ∀ x y, dist (F x).1 (F y).1 ≤ 2 * Metric.diam (Subtype.val '' Set.range G)) ∧
          (d = 0 → ∀ b : A,
            dist (hCW.map d i.1 0).1 (F ⟨0, by simp⟩).1 ≤ dist (hCW.map d i.1 0).1 b.1) :=
        fun i ↦ select d i.1 g i.2.2
      choose F hF hFb hFbound hFnear using hsel
      let E : Set X := (Z : Set X) ∪ ⋃ i : S, Topology.CWComplex.openCell (C := C) d i.1
      let I : ∀ k, Set (hCW.cell k) := fun k ↦ {i | i ∈ Z.I k ∨
        ∃ j : S, (⟨k, i⟩ : Σ k, hCW.cell k) = ⟨d, j.1⟩}
      have hsigopen : ∀ (k : ℕ) (i : hCW.cell k) (j : S),
          (⟨k, i⟩ : Σ k, hCW.cell k) = ⟨d, j.1⟩ →
          Topology.CWComplex.openCell (C := C) k i =
            Topology.CWComplex.openCell (C := C) d j.1 := by
        intro k i j h
        exact congrArg (fun z : Σ k, hCW.cell k ↦
          Topology.CWComplex.openCell (C := C) z.1 z.2) h
      have hsigclosed : ∀ (k : ℕ) (i : hCW.cell k) (j : S),
          (⟨k, i⟩ : Σ k, hCW.cell k) = ⟨d, j.1⟩ →
          Topology.CWComplex.closedCell (C := C) k i =
            Topology.CWComplex.closedCell (C := C) d j.1 := by
        intro k i j h
        exact congrArg (fun z : Σ k, hCW.cell k ↦
          Topology.CWComplex.closedCell (C := C) z.1 z.2) h
      have hnewclosed : ∀ j : S, Topology.CWComplex.closedCell (C := C) d j.1 ⊆ E := by
        intro j
        rw [← Topology.CWComplex.cellFrontier_union_openCell_eq_closedCell]
        apply union_subset
        · rintro _ ⟨x, hx, rfl⟩
          exact Or.inl (j.2.1 ⟨x, hx⟩)
        · exact fun x hx ↦ Or.inr (mem_iUnion.mpr ⟨j, hx⟩)
      have hclosed : ∀ k (i : I k), Topology.CWComplex.closedCell (C := C) k i.1 ⊆ E := by
        rintro k ⟨i, hi⟩
        rcases hi with hi | ⟨j, hj⟩
        · exact fun x hx ↦ Or.inl (Z.closedCell_subset_of_mem hi hx)
        · rw [hsigclosed k i j hj]
          exact hnewclosed j
      have hunion : (⋃ (k : ℕ) (i : I k), Topology.CWComplex.openCell (C := C) k i.1) = E := by
        ext x
        constructor
        · intro hx
          obtain ⟨k, hx⟩ := mem_iUnion.mp hx
          obtain ⟨i, hx⟩ := mem_iUnion.mp hx
          rcases i.2 with hi | ⟨j, hj⟩
          · exact Or.inl (Z.openCell_subset_of_mem hi hx)
          · exact Or.inr (mem_iUnion.mpr ⟨j, (hsigopen k i.1 j hj) ▸ hx⟩)
        · rintro (hx | hx)
          · rw [← Topology.CWComplex.Subcomplex.union] at hx
            obtain ⟨k, hx⟩ := mem_iUnion.mp hx
            obtain ⟨i, hx⟩ := mem_iUnion.mp hx
            exact mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨⟨i.1, Or.inl i.2⟩, hx⟩⟩
          · obtain ⟨j, hx⟩ := mem_iUnion.mp hx
            exact mem_iUnion.mpr ⟨d, mem_iUnion.mpr ⟨⟨j.1, Or.inr ⟨j, rfl⟩⟩, hx⟩⟩
      let Z' : Topology.CWComplex.Subcomplex C :=
        Topology.CWComplex.Subcomplex.mk' C E I hclosed hunion
      have hZZ' : (Z : Set X) ⊆ Z' := fun _ hx ↦ Or.inl hx
      have hZ'sk : (Z' : Set X) ⊆ Topology.CWComplex.skeletonLT C (d + 1) := by
        rintro x (hx | hx)
        · exact Topology.CWComplex.skeletonLT_mono (by norm_cast; omega) (hZsk hx)
        · obtain ⟨j, hx⟩ := mem_iUnion.mp hx
          exact Topology.CWComplex.openCell_subset_skeletonLT d j.1 hx
      have hold : ∀ x ∈ (Z' : Set X),
          x ∈ (Topology.CWComplex.skeletonLT C d : Set X) → x ∈ (Z : Set X) := by
        rintro x (hx | hx) hsk
        · exact hx
        · obtain ⟨j, hx⟩ := mem_iUnion.mp hx
          exact False.elim ((Topology.CWComplex.disjoint_skeletonLT_openCell
            (C := C) (n := (d : ℕ∞)) (m := d) (j := j.1) le_rfl).notMem_of_mem_left hsk hx)
      have hinverse : ∀ (j : S) (x : X),
          x ∈ Topology.CWComplex.openCell (C := C) d j.1 →
          (hCW.map d j.1).symm x ∈ Metric.closedBall (0 : Fin d → ℝ) 1 := by
        rintro j _ ⟨x, hx, rfl⟩
        have hs : x ∈ (hCW.map d j.1).source := (hCW.source_eq d j.1).symm ▸ hx
        change (hCW.map d j.1).symm (hCW.map d j.1 x) ∈ Metric.closedBall (0 : Fin d → ℝ) 1
        rw [(hCW.map d j.1).left_inv hs]
        exact Metric.ball_subset_closedBall hx
      let g' : X → A := fun x ↦
        if h : ∃ j : S, x ∈ Topology.CWComplex.openCell (C := C) d j.1 then
          F h.choose ⟨(hCW.map d h.choose.1).symm x, hinverse h.choose x h.choose_spec⟩
        else g x
      have heq : ∀ x ∈ (Z : Set X), g' x = g x := by
        intro x hx
        have hnot : ¬∃ j : S, x ∈ Topology.CWComplex.openCell (C := C) d j.1 := by
          rintro ⟨j, hj⟩
          exact (Topology.CWComplex.disjoint_skeletonLT_openCell
            (C := C) (n := (d : ℕ∞)) (m := d) (j := j.1) le_rfl).notMem_of_mem_left (hZsk hx) hj
        simp only [g', dite_eq_right hnot]
      have hnewmap : ∀ (j : S) (x : ↥(Metric.closedBall (0 : Fin d → ℝ) 1)),
          g' (hCW.map d j.1 x.1) = F j x := by
        intro j x
        by_cases hx : x.1 ∈ Metric.ball (0 : Fin d → ℝ) 1
        · have hmem : hCW.map d j.1 x.1 ∈ Topology.CWComplex.openCell (C := C) d j.1 :=
            ⟨x.1, hx, rfl⟩
          have hex : ∃ l : S, hCW.map d j.1 x.1 ∈
              Topology.CWComplex.openCell (C := C) d l.1 := ⟨j, hmem⟩
          have hj : hex.choose = j := by
            apply Subtype.ext
            by_contra hne
            exact (Topology.CWComplex.disjoint_openCell_of_ne (C := C)
              (i := hex.choose.1) (j := j.1) (by simpa using hne)).notMem_of_mem_left
                hex.choose_spec hmem
          dsimp only [g']
          rw [dite_eq_left hex]
          have hs : x.1 ∈ (hCW.map d j.1).source := (hCW.source_eq d j.1).symm ▸ hx
          simp only [hj]
          congr 1
          exact Subtype.ext ((hCW.map d j.1).left_inv hs)
        · have hxs : x.1 ∈ Metric.sphere (0 : Fin d → ℝ) 1 := by
            rw [Metric.mem_sphere]
            have hle := Metric.mem_closedBall.mp x.2
            have hnlt := Metric.mem_ball.not.mp hx
            exact le_antisymm hle (le_of_not_gt hnlt)
          rw [heq _ (j.2.1 ⟨x.1, hxs⟩)]
          exact (hFb j ⟨x.1, hxs⟩).symm
      have hg' : ContinuousOn g' Z' := by
        apply weakContinuous
        intro k i
        rcases i.2 with hi | ⟨j, hj⟩
        · have hh : Continuous (fun x : ↥(Metric.closedBall (0 : Fin k → ℝ) 1) ↦
              g (hCW.map k i.1 x.1)) :=
            (hg.comp (hCW.continuousOn k i.1)
              (fun x hx ↦ Z.closedCell_subset_of_mem hi ⟨x, hx, rfl⟩)).domRestrict
          exact hh.congr (fun x ↦ (heq _ (Z.closedCell_subset_of_mem hi ⟨x.1, x.2, rfl⟩)).symm)
        · have hk : k = d := congrArg Sigma.fst hj
          subst k
          have hij : i.1 = j.1 := by simpa only [Sigma.mk.inj_iff, heq_eq_eq, true_and] using hj
          have hh : (fun x : ↥(Metric.closedBall (0 : Fin d → ℝ) 1) ↦
              g' (hCW.map d i.1 x.1)) = F j := by
            funext x
            rw [hij, hnewmap]
          rw [hh]
          exact hF j
      refine ⟨Z', g', hZ'sk, hg', ?_, ?_⟩
      · intro hd i
        by_cases hd0 : d = 0
        · subst d
          have hi : i ∈ S := by
            constructor
            · intro x
              have hempty := Topology.CWComplex.cellFrontier_zero_eq_empty (C := C) (j := i)
              have hx : hCW.map 0 i x.1 ∈ Topology.CWComplex.cellFrontier (C := C) 0 i :=
                ⟨x.1, x.2, rfl⟩
              rw [hempty] at hx
              exact hx.elim
            · refine ⟨fun _ ↦ aDefault, continuous_const, ?_⟩
              intro x
              have hempty := Topology.CWComplex.cellFrontier_zero_eq_empty (C := C) (j := i)
              have hx : hCW.map 0 i x.1 ∈ Topology.CWComplex.cellFrontier (C := C) 0 i :=
                ⟨x.1, x.2, rfl⟩
              rw [hempty] at hx
              exact hx.elim
          refine ⟨hnewclosed ⟨i, hi⟩ (Topology.CWComplex.map_zero_mem_closedCell (C := C) 0 i), ?_⟩
          intro a
          rw [hnewmap ⟨i, hi⟩ ⟨0, by simp⟩]
          exact hFnear ⟨i, hi⟩ rfl a
        · obtain ⟨hi, hni⟩ := hnear (Nat.pos_of_ne_zero hd0) i
          exact ⟨hZZ' hi, fun a ↦ by rw [heq _ hi]; exact hni a⟩
      · intro k hk hkd i hb G hG hGb
        have hbOld : ∀ x : ↥(Metric.sphere (0 : Fin k → ℝ) 1),
            hCW.map k i x.1 ∈ (Z : Set X) := by
          intro x
          apply hold _ (hb x)
          apply Topology.CWComplex.skeletonLT_mono (show (k : ℕ∞) ≤ d by exact_mod_cast (by omega : k ≤ d))
          exact Topology.CWComplex.cellFrontier_subset_skeletonLT k i ⟨x.1, x.2, rfl⟩
        have hGbOld : ∀ x : ↥(Metric.sphere (0 : Fin k → ℝ) 1),
            G ⟨x.1, Metric.sphere_subset_closedBall x.2⟩ = g (hCW.map k i x.1) := by
          intro x
          rw [hGb x, heq _ (hbOld x)]
        by_cases hkd' : k < d
        · obtain ⟨hi, hbound⟩ := hmax k hk hkd' i hbOld G hG hGbOld
          refine ⟨fun x ↦ hZZ' (hi x), ?_⟩
          intro x y
          rw [heq _ (hi x), heq _ (hi y)]
          exact hbound x y
        · have hkdEq : k = d := by omega
          subst k
          have hi : i ∈ S := ⟨hbOld, G, hG, hGbOld⟩
          refine ⟨fun x ↦ hnewclosed ⟨i, hi⟩ ⟨x.1, x.2, rfl⟩, ?_⟩
          intro x y
          rw [hnewmap ⟨i, hi⟩ x, hnewmap ⟨i, hi⟩ y]
          exact hFbound ⟨i, hi⟩ G hG hGbOld x y
  obtain ⟨Z, g, _, hg, hnear, hmax⟩ := construction (n + 1)
  let D : Set (EuclideanSpace ℝ (Fin n)) := A ∪ Subtype.val '' (Z : Set X)
  let r : D → A := fun x ↦ if h : x.1 ∈ A then ⟨x.1, h⟩ else g ⟨x.1, h⟩
  have hrA : ∀ x : A, r ⟨x.1, Or.inl x.2⟩ = x := by
    intro x
    apply Subtype.ext
    simp only [r, dite_eq_left x.2]
  have hrZ : ∀ (x : X) (hx : x ∈ (Z : Set X)),
      r ⟨x.1, Or.inr ⟨x, hx, rfl⟩⟩ = g x := by
    intro x hx
    simp only [r, dite_eq_right x.2]
    congr 1
  refine ⟨Z, r, hrA, ?_, ?_, ?_⟩
  · intro x hx
    let U : Set D := {y | y.1 ∉ A}
    have hU : IsOpen U := hA.isClosed.isOpen_compl.preimage continuous_subtype_val
    let f : U → X := fun y ↦ ⟨y.1.1, y.2⟩
    have hf : Continuous f := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    have hfZ : ∀ y : U, f y ∈ (Z : Set X) := by
      intro y
      rcases y.1.2 with ha | hz
      · exact (y.2 ha).elim
      · obtain ⟨z, hz, hzy⟩ := hz
        have he : f y = z := Subtype.ext hzy.symm
        exact he ▸ hz
    have hcomp : Continuous (fun y : U ↦ g (f y)) :=
      hg.comp_continuous hf hfZ
    have hrU : ContinuousOn r U := by
      apply continuousOn_iff_continuous_domRestrict.mpr
      apply hcomp.congr
      intro y
      exact (hrZ (f y) (hfZ y)).symm
    exact (hrU x hx).continuousAt (hU.mem_nhds hx)
  · intro i
    obtain ⟨hi, hmin⟩ := hnear (by omega) i
    refine ⟨hi, ?_⟩
    intro a
    rw [hrZ _ hi]
    exact hmin a
  · intro k hk hkn i hb F hF hFb
    have hb' : ∀ x : ↥(Metric.sphere (0 : Fin k → ℝ) 1),
        F ⟨x.1, Metric.sphere_subset_closedBall x.2⟩ = g (hCW.map k i x.1) := by
      intro x
      rw [hFb x, hrZ _ (hb x)]
    obtain ⟨hi, hbound⟩ := hmax k hk (by omega) i hb F hF hb'
    refine ⟨hi, ?_⟩
    intro x y
    rw [hrZ _ (hi x), hrZ _ (hi y)]
    exact hbound x y
