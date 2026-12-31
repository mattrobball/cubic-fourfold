module

public import HodgeAtoms.Nodes.Concepts.torus_fixed_matrix.group_like

public noncomputable section

universe u v

namespace HodgeAtoms

variable {ι : Type v} {n : Type*} [Fintype n] [DecidableEq n] {R S : Type u} [CommRing R]
  [CommRing S]

local notation "G" => Multiplicative (ι →₀ ℤ)

/-- A matrix over the coordinate ring of a split torus which is multiplicative for the two
generic points of the torus over that ring, and whose value at the unit is the identity, is
group-like. The hypotheses name the first point, the second point and their product. -/
theorem isTorusMatrix_of_mul (m : Matrix n n (MonoidAlgebra R G))
    (a b c : MonoidAlgebra R G →+* MonoidAlgebra (MonoidAlgebra R G) G)
    (ha : ∀ g r, a (MonoidAlgebra.single g r) =
      MonoidAlgebra.single 1 (MonoidAlgebra.single g r))
    (hb : ∀ g r, b (MonoidAlgebra.single g r) =
      MonoidAlgebra.single g (MonoidAlgebra.single 1 r))
    (hc : ∀ g r, c (MonoidAlgebra.single g r) =
      MonoidAlgebra.single g (MonoidAlgebra.single g r))
    (hmul : m.map c = m.map a * m.map b)
    (hone : m.map (MonoidAlgebra.augmentation R G) = 1) : IsTorusMatrix m := by
  classical
  have hsum (x : MonoidAlgebra R G) :
      x = ∑ g ∈ x.coeff.support, MonoidAlgebra.single g (x.coeff g) :=
    (MonoidAlgebra.sum_coeff_single x).symm
  have ha' (x) : a x = MonoidAlgebra.single 1 x := by
    have : a = MonoidAlgebra.singleOneRingHom := MonoidAlgebra.ringHom_ext
      (fun r => ha 1 r) (fun g => ha g 1)
    rw [this]
    rfl
  have hb' (x) (h : G) : (b x).coeff h = MonoidAlgebra.single 1 (x.coeff h) := by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, MonoidAlgebra.coeff_add, Finsupp.add_apply, hx, hy,
        MonoidAlgebra.single_add]
    | single g r =>
      rw [hb, MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single, Finsupp.single_apply,
        Finsupp.single_apply]
      split_ifs <;> simp
  have hc' (x) (h k : G) : ((c x).coeff h).coeff k = if h = k then x.coeff h else 0 := by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy =>
      simp only [map_add, MonoidAlgebra.coeff_add, Finsupp.add_apply, hx, hy]
      split_ifs <;> simp
    | single g r =>
      rw [hc, MonoidAlgebra.coeff_single, MonoidAlgebra.coeff_single, Finsupp.single_apply,
        Finsupp.single_apply]
      by_cases h1 : g = h
      · subst h1
        rw [if_pos rfl, if_pos rfl, MonoidAlgebra.coeff_single, Finsupp.single_apply]
      · rw [if_neg h1, if_neg h1]
        simp
  have key (h k : G) (i j : n) : (∑ l, (m i l).coeff k * (m l j).coeff h) =
      if h = k then (m i j).coeff h else 0 := by
    have h1 := congrArg (fun z => (z.coeff h).coeff k) (congrFun (congrFun hmul i) j)
    simp only [Matrix.map_apply, Matrix.mul_apply] at h1
    rw [hc'] at h1
    rw [h1, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, MonoidAlgebra.coeff_sum,
      Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [ha', MonoidAlgebra.coeff_single_one_mul, hb', MonoidAlgebra.coeff_mul_single_one]
  refine ⟨fun g => ?_, fun g h hgh => ?_, hone⟩
  · ext i j
    rw [Matrix.mul_apply]
    exact (key g g i j).trans (if_pos rfl)
  · ext i j
    rw [Matrix.mul_apply]
    exact (key h g i j).trans (if_neg fun e => hgh e.symm)

/-- The product of the two generic points of a split torus. -/
theorem exists_productPoint (R : Type u) [CommRing R] :
    ∃ c : MonoidAlgebra R G →+* MonoidAlgebra (MonoidAlgebra R G) G,
      ∀ g r, c (MonoidAlgebra.single g r) =
        MonoidAlgebra.single g (MonoidAlgebra.single g r) := by
  refine ⟨(MonoidAlgebra.lift R (MonoidAlgebra (MonoidAlgebra R G) G) G
    { toFun := fun g => MonoidAlgebra.single g (MonoidAlgebra.single g 1)
      map_one' := by simp [MonoidAlgebra.one_def]
      map_mul' := fun g h => by simp [MonoidAlgebra.single_mul_single] }).toRingHom,
    fun g r => ?_⟩
  change MonoidAlgebra.lift R _ _ _ (MonoidAlgebra.single g r) = _
  rw [MonoidAlgebra.lift_single]
  change r • MonoidAlgebra.single g (MonoidAlgebra.single g (1 : R)) = _
  rw [MonoidAlgebra.smul_single, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]

/-- Evaluation of a group-like matrix at points of the torus is multiplicative. -/
theorem IsTorusMatrix.map_mul {m : Matrix n n (MonoidAlgebra R G)} (hm : IsTorusMatrix m)
    (f : R →+* S) (a b c : MonoidAlgebra R G →+* S)
    (ha : ∀ r, a (MonoidAlgebra.single 1 r) = f r) (hb : ∀ r, b (MonoidAlgebra.single 1 r) = f r)
    (hc : ∀ r, c (MonoidAlgebra.single 1 r) = f r)
    (habc : ∀ g, c (MonoidAlgebra.single g 1) =
      a (MonoidAlgebra.single g 1) * b (MonoidAlgebra.single g 1)) :
    m.map c = m.map a * m.map b := by
  classical
  let W : Finset G := Finset.univ.sup fun x : n × n => (m x.1 x.2).coeff.support
  have hW (i j) : (m i j).coeff.support ⊆ W :=
    Finset.le_sup (f := fun x : n × n => (m x.1 x.2).coeff.support) (Finset.mem_univ (i, j))
  have ev (p : MonoidAlgebra R G →+* S) (hp : ∀ r, p (MonoidAlgebra.single 1 r) = f r) (i j) :
      p (m i j) = ∑ w ∈ W, f ((m i j).coeff w) * p (MonoidAlgebra.single w 1) := by
    have h1 : m i j = ∑ w ∈ W, MonoidAlgebra.single w ((m i j).coeff w) := by
      refine (MonoidAlgebra.sum_coeff_single (m i j)).symm.trans ?_
      exact Finset.sum_subset (hW i j) fun w _ hw => by
        rw [Finsupp.notMem_support_iff.mp hw, MonoidAlgebra.single_zero]
    conv_lhs => rw [h1, map_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← hp, ← RingHom.map_mul, MonoidAlgebra.single_mul_single, one_mul, mul_one]
  have horth (v w : G) (i j) : (∑ l, (m i l).coeff v * (m l j).coeff w) =
      if v = w then (m i j).coeff v else 0 := by
    split_ifs with h
    · subst h
      exact congrFun (congrFun (hm.idem v) i) j
    · exact congrFun (congrFun (hm.orth v w h) i) j
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.map_apply]
  rw [ev c hc]
  simp only [ev a ha, ev b hb, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [Finset.sum_comm]
  have : ∀ w ∈ W, (∑ l, f ((m i l).coeff v) * a (MonoidAlgebra.single v 1) *
      (f ((m l j).coeff w) * b (MonoidAlgebra.single w 1))) =
      if v = w then f ((m i j).coeff v) * c (MonoidAlgebra.single v 1) else 0 := by
    intro w _
    have h1 := congrArg f (horth v w i j)
    rw [map_sum] at h1
    simp only [RingHom.map_mul] at h1
    calc _ = (∑ l, f ((m i l).coeff v) * f ((m l j).coeff w)) *
          (a (MonoidAlgebra.single v 1) * b (MonoidAlgebra.single w 1)) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun l _ => by ring
      _ = _ := by
          rw [h1]
          split_ifs with h
          · subst h
            rw [habc]
          · simp
  rw [Finset.sum_congr rfl this, Finset.sum_ite_eq W v, if_pos hv]

end HodgeAtoms
