module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_borel_support_restrictions.signed_euler_pullback
public import HodgeAtoms.Nodes.«def».iritani.master_borel_support_restrictions.weight_neg_one_rank
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class.weight_one_line_bundle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class.weight_one_line_bundle.api
public import TauCeti.Topology.FiberBundle.Pullback
public import TauCeti.Topology.FiberBundle.Prod

public section

set_option linter.style.haveILetI false

open Set CategoryTheory Manifold Bundle TauCeti MonoidalCategory
open scoped Manifold ContDiff TauCeti.ComplexManifold

namespace HodgeAtoms

/-! ## Auxiliary constructions ###

The construction of the conjugate-linear whitney-sum isomorphism proceeds chart by chart.
We record here the algebraic ingredients: the mass function `ratioMass` (the squared-norm sum
of the ratios, i.e. the square root of the Fubini--Study factor), its continuity and overlap
identities, the coordinatewise conjugation map `conjModel` on the nested products, and the
chart maps `whitneyChart`/`whitneyChartInv` into the fibres of the Whitney sum. All
heterogeneous maps are constructed fibrewise; the total-space continuity is proved at the end
from the open cover by the affine charts. -/

variable {B : Type} [TopologicalSpace B] {s : ℕ}

/-- The squared-norm sum of the ratios into all coordinates, the Fubini--Study factor. -/
private noncomputable def ratioMass (p : C(B, TauCeti.ComplexProjectiveSpace s)) (i : Fin (s + 1))
    (q : B) : ℝ :=
  ∑ k : Fin (s + 1), ‖TauCeti.ComplexProjectiveSpace.ratio i k (p q)‖ ^ 2

/-- The mass function is continuous on the affine chart of its coordinate. -/
private theorem continuousOn_ratioMass (p : C(B, TauCeti.ComplexProjectiveSpace s)) (i : Fin (s + 1)) :
    ContinuousOn (ratioMass p i)
      (p ⁻¹' TauCeti.ComplexProjectiveSpace.affineOpen i) := by
  unfold ratioMass
  apply continuousOn_finsetSum Finset.univ
  intro k _
  apply ContinuousOn.pow
  exact ((TauCeti.ComplexProjectiveSpace.continuousOn_ratio i k).comp
    p.continuous.continuousOn (fun _ hx => hx)).norm

/-- The `i`-th term of the mass sum is `1` on the chart, so the mass is at least one. -/
private theorem ratioMass_self_le (p : C(B, TauCeti.ComplexProjectiveSpace s)) (i : Fin (s + 1))
    {q : B} (hq : p q ∈ TauCeti.ComplexProjectiveSpace.affineOpen i) :
    1 ≤ ratioMass p i q := by
  unfold ratioMass
  have hterm : ∀ k : Fin (s + 1), 0 ≤ ‖TauCeti.ComplexProjectiveSpace.ratio i k (p q)‖ ^ 2 :=
    fun k => by positivity
  have hi : ‖TauCeti.ComplexProjectiveSpace.ratio i i (p q)‖ ^ 2 = 1 := by
    rw [TauCeti.ComplexProjectiveSpace.ratio_self_eq_one i hq]
    norm_num
  calc 1 = ‖TauCeti.ComplexProjectiveSpace.ratio i i (p q)‖ ^ 2 := hi.symm
    _ ≤ ∑ k : Fin (s + 1), ‖TauCeti.ComplexProjectiveSpace.ratio i k (p q)‖ ^ 2 :=
        Finset.single_le_sum (fun k _ => hterm k) (Finset.mem_univ i)

/-- The mass function is positive and nonzero on the chart. -/
private theorem ratioMass_pos (p : C(B, TauCeti.ComplexProjectiveSpace s)) (i : Fin (s + 1))
    {q : B} (hq : p q ∈ TauCeti.ComplexProjectiveSpace.affineOpen i) :
    0 < ratioMass p i q :=
  zero_lt_one.trans_le (ratioMass_self_le p i hq)

/-- The mass function is nonzero on the chart. -/
private theorem ratioMass_ne_zero (p : C(B, TauCeti.ComplexProjectiveSpace s)) (i : Fin (s + 1))
    {q : B} (hq : p q ∈ TauCeti.ComplexProjectiveSpace.affineOpen i) :
    ratioMass p i q ≠ 0 :=
  ne_of_gt (ratioMass_pos p i hq)

/-- The homogeneous ratios are nonzero on the common chart domain. -/
private theorem ratio_ne_zero (p : C(B, TauCeti.ComplexProjectiveSpace s)) {i j : Fin (s + 1)} {q : B}
    (hi : p q ∈ TauCeti.ComplexProjectiveSpace.affineOpen i)
    (hj : p q ∈ TauCeti.ComplexProjectiveSpace.affineOpen j) :
    TauCeti.ComplexProjectiveSpace.ratio i j (p q) ≠ 0 := by
  obtain ⟨v, hv⟩ := TauCeti.ComplexProjectiveSpace.mk_surjective s (p q)
  have hi' : v.val i ≠ 0 := TauCeti.ComplexProjectiveSpace.mk_mem_affineOpen_iff i v |>.mp (hv.symm ▸ hi)
  have hj' : v.val j ≠ 0 := TauCeti.ComplexProjectiveSpace.mk_mem_affineOpen_iff j v |>.mp (hv.symm ▸ hj)
  rw [← hv]
  simp only [TauCeti.ComplexProjectiveSpace.ratio_mk, ne_eq, div_eq_zero_iff, not_or]
  exact ⟨hj', hi'⟩

/-- The homogeneous ratio is computed on unit representatives. -/
private theorem ratio_mul_ratio (p : C(B, TauCeti.ComplexProjectiveSpace s)) (i j k : Fin (s + 1))
    {q : B} (hi : p q ∈ TauCeti.ComplexProjectiveSpace.affineOpen i)
    (hj : p q ∈ TauCeti.ComplexProjectiveSpace.affineOpen j) :
    TauCeti.ComplexProjectiveSpace.ratio i j (p q) *
        TauCeti.ComplexProjectiveSpace.ratio j k (p q) =
      TauCeti.ComplexProjectiveSpace.ratio i k (p q) := by
  obtain ⟨v, hv⟩ := TauCeti.ComplexProjectiveSpace.mk_surjective s (p q)
  have hi' : v.val i ≠ 0 := TauCeti.ComplexProjectiveSpace.mk_mem_affineOpen_iff i v |>.mp (hv.symm ▸ hi)
  have hj' : v.val j ≠ 0 := TauCeti.ComplexProjectiveSpace.mk_mem_affineOpen_iff j v |>.mp (hv.symm ▸ hj)
  rw [← hv]
  simp only [TauCeti.ComplexProjectiveSpace.ratio_mk]
  field_simp [hi', hj']

/-- The reversed ratio is the inverse ratio. -/
private theorem ratio_mul_ratio' (p : C(B, TauCeti.ComplexProjectiveSpace s)) (i j : Fin (s + 1))
    {q : B} (hi : p q ∈ TauCeti.ComplexProjectiveSpace.affineOpen i)
    (hj : p q ∈ TauCeti.ComplexProjectiveSpace.affineOpen j) :
    TauCeti.ComplexProjectiveSpace.ratio j i (p q) *
        TauCeti.ComplexProjectiveSpace.ratio i j (p q) = 1 := by
  obtain ⟨v, hv⟩ := TauCeti.ComplexProjectiveSpace.mk_surjective s (p q)
  have hi' : v.val i ≠ 0 := TauCeti.ComplexProjectiveSpace.mk_mem_affineOpen_iff i v |>.mp (hv.symm ▸ hi)
  have hj' : v.val j ≠ 0 := TauCeti.ComplexProjectiveSpace.mk_mem_affineOpen_iff j v |>.mp (hv.symm ▸ hj)
  rw [← hv]
  simp only [TauCeti.ComplexProjectiveSpace.ratio_mk]
  rw [div_mul_div_comm, mul_comm (v.val j) (v.val i), div_self (mul_ne_zero hi' hj')]

/-- The mass function on a unit-sphere representative of `p q`. -/
private theorem ratioMass_mk (p : C(B, TauCeti.ComplexProjectiveSpace s)) (i : Fin (s + 1)) (q : B)
    (v : Metric.sphere (0 : EuclideanSpace ℂ (Fin (s + 1))) 1)
    (h : TauCeti.ComplexProjectiveSpace.mk s v = p q)
    (_hi : v.val i ≠ 0) :
    ratioMass p i q = (‖v.val i‖ ^ 2)⁻¹ := by
  unfold ratioMass
  rw [← h]
  simp only [TauCeti.ComplexProjectiveSpace.ratio_mk]
  have hnorm : ∑ k : Fin (s + 1), ‖v.val k‖ ^ 2 = 1 := by
    have hs : dist (v : EuclideanSpace ℂ (Fin (s + 1))) 0 = 1 := v.property
    rw [dist_zero_right, EuclideanSpace.norm_eq] at hs
    have hS : 0 ≤ ∑ k : Fin (s + 1), ‖v.val k‖ ^ 2 :=
      Finset.sum_nonneg fun k _ => by positivity
    have hsq : Real.sqrt (∑ k : Fin (s + 1), ‖v.val k‖ ^ 2) = 1 := hs
    have hss := Real.sq_sqrt hS
    rw [← hss, hsq]
    norm_num
  have hsum : ∑ k : Fin (s + 1), ‖v.val k / v.val i‖ ^ 2 =
      (∑ k : Fin (s + 1), ‖v.val k‖ ^ 2) / ‖v.val i‖ ^ 2 := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k _
    rw [norm_div, div_pow]
  rw [hsum, hnorm, one_div]

/-- The overlap identity for the mass function. -/
private theorem ratioMass_mul (p : C(B, TauCeti.ComplexProjectiveSpace s)) (i j : Fin (s + 1)) (q : B)
    (hi : p q ∈ TauCeti.ComplexProjectiveSpace.affineOpen i)
    (hj : p q ∈ TauCeti.ComplexProjectiveSpace.affineOpen j) :
    ratioMass p i q = ‖TauCeti.ComplexProjectiveSpace.ratio i j (p q)‖ ^ 2 * ratioMass p j q := by
  obtain ⟨v, hv⟩ := TauCeti.ComplexProjectiveSpace.mk_surjective s (p q)
  have hi' : v.val i ≠ 0 := TauCeti.ComplexProjectiveSpace.mk_mem_affineOpen_iff i v |>.mp (hv.symm ▸ hi)
  have hj' : v.val j ≠ 0 := TauCeti.ComplexProjectiveSpace.mk_mem_affineOpen_iff j v |>.mp (hv.symm ▸ hj)
  rw [ratioMass_mk p i q v hv hi', ratioMass_mk p j q v hv hj', ← hv,
    TauCeti.ComplexProjectiveSpace.ratio_mk]
  rw [norm_div, div_pow]
  field_simp [hi', hj']

/-- The conjugation--ratio identity: the scalar step in gluing the charts. -/
private theorem ratioMass_conj_ratio (p : C(B, TauCeti.ComplexProjectiveSpace s)) (i j : Fin (s + 1))
    (q : B) (hi : p q ∈ TauCeti.ComplexProjectiveSpace.affineOpen i)
    (hj : p q ∈ TauCeti.ComplexProjectiveSpace.affineOpen j) :
    (ratioMass p j q : ℂ) * starRingEnd ℂ (TauCeti.ComplexProjectiveSpace.ratio i j (p q)) =
      (TauCeti.ComplexProjectiveSpace.ratio j i (p q)) * (ratioMass p i q : ℂ) := by
  have hr : TauCeti.ComplexProjectiveSpace.ratio i j (p q) ≠ 0 := ratio_ne_zero p hi hj
  have hnorm : (‖TauCeti.ComplexProjectiveSpace.ratio i j (p q)‖ ^ 2 : ℂ) =
      TauCeti.ComplexProjectiveSpace.ratio i j (p q) *
        starRingEnd ℂ (TauCeti.ComplexProjectiveSpace.ratio i j (p q)) :=
    (Complex.mul_conj' _).symm
  have hrji : TauCeti.ComplexProjectiveSpace.ratio j i (p q) =
      (TauCeti.ComplexProjectiveSpace.ratio i j (p q))⁻¹ := by
    have hre := ratio_mul_ratio' p j i hj hi
    field_simp [hr]
    linear_combination hre
  rw [ratioMass_mul p i j q hi hj]
  push_cast
  rw [hnorm, hrji]
  field_simp [hr]

private noncomputable def conjModel : (n : ℕ) → iteratedWhitneyFibre n → iteratedWhitneyFibre n :=
  Nat.rec (motive := fun n => iteratedWhitneyFibre n → iteratedWhitneyFibre n)
    (fun z => star z)
    (fun _n ih => fun v => (ih v.1, star v.2))

private theorem conjModel_zero (z : ℂ) : conjModel 0 z = star z := by rfl

private theorem conjModel_succ (_n : ℕ) (v : iteratedWhitneyFibre (_n + 1)) :
    conjModel (_n + 1) v = (conjModel _n v.1, star v.2) := by rfl

private theorem conjModel_add (n : ℕ) :
    ∀ v w : iteratedWhitneyFibre n,
      conjModel n (v + w) = conjModel n v + conjModel n w := by
  induction n with
  | zero =>
    intro v w
    exact star_add v w
  | succ n ih =>
    intro v w
    obtain ⟨a, c⟩ := v
    obtain ⟨a', c'⟩ := w
    show (conjModel n (a + a'), star (c + c')) =
      (conjModel n a, star c) + (conjModel n a', star c')
    rw [ih a a', star_add, Prod.mk_add_mk]

private theorem conjModel_smul (n : ℕ) :
    ∀ z : ℂ, ∀ v : iteratedWhitneyFibre n, conjModel n (z • v) = star z • conjModel n v := by
  induction n with
  | zero =>
    intro z v
    show star (z • v) = star z • star v
    rw [smul_eq_mul z v, smul_eq_mul, star_mul]
    exact mul_comm _ _
  | succ n ih =>
    intro z v
    obtain ⟨a, c⟩ := v
    have h1 : (z • (a, c)).1 = z • a := rfl
    have h2 : (z • (a, c)).2 = z • c := rfl
    show (conjModel n (z • (a, c)).1, star (z • (a, c)).2) =
      (star z • conjModel n a, star z • star c)
    rw [h1, h2, ih]
    congr 1
    show star (z • c) = star z • star c
    rw [smul_eq_mul z c, smul_eq_mul, star_mul]
    exact mul_comm _ _

private theorem conjModel_involutive (n : ℕ) :
    ∀ v : iteratedWhitneyFibre n, conjModel n (conjModel n v) = v := by
  induction n with
  | zero =>
    intro v
    exact star_star v
  | succ n ih =>
    intro v
    obtain ⟨a, c⟩ := v
    show (conjModel n (conjModel n a), star (star c)) = (a, c)
    rw [ih a, star_star]

private theorem conjModel_continuous (n : ℕ) : Continuous (conjModel n) := by
  induction n with
  | zero => exact continuous_star
  | succ n ih =>
    show Continuous fun (v : iteratedWhitneyFibre (n + 1)) => (conjModel n v.1, star v.2)
    exact (ih.comp continuous_fst).prodMk (continuous_star.comp continuous_snd)

/-- The chart map into the fibre of the Whitney sum over the affine chart `i`, by recursion
on the number of copies. -/
private noncomputable def whitneyChart (p : C(B, TauCeti.ComplexProjectiveSpace s)) (n : ℕ)
    (i : Fin (s + 1)) (q : B) :
    iteratedWhitneyFibre n → iteratedWhitney (fun q => (weightOneLineBundle s).Fiber (p q)) n q :=
  Nat.rec (motive := fun n => iteratedWhitneyFibre n →
      iteratedWhitney (fun q => (weightOneLineBundle s).Fiber (p q)) n q)
    ((weightOneLineBundle s).localTriv i |>.symmL ℂ (p q))
    (fun _n ih => fun v =>
      (ih v.1, ((weightOneLineBundle s).localTriv i |>.symmL ℂ (p q)) v.2))
    n

/-- The readout (the local trivialization applied to a point of the Whitney sum), by recursion. -/
private noncomputable def whitneyChartInv (p : C(B, TauCeti.ComplexProjectiveSpace s)) (n : ℕ)
    (i : Fin (s + 1)) (q : B) :
    iteratedWhitney (fun q => (weightOneLineBundle s).Fiber (p q)) n q → iteratedWhitneyFibre n :=
  Nat.rec (motive := fun n =>
      iteratedWhitney (fun q => (weightOneLineBundle s).Fiber (p q)) n q →
        iteratedWhitneyFibre n)
    ((weightOneLineBundle s).localTriv i |>.continuousLinearMapAt ℂ (p q))
    (fun _n ih => fun v =>
      (ih v.1, ((weightOneLineBundle s).localTriv i |>.continuousLinearMapAt ℂ (p q)) v.2))
    n

private theorem whitneyChart_map_add (p : C(B, TauCeti.ComplexProjectiveSpace s)) (n : ℕ)
    (i : Fin (s + 1)) (q : B) (c d : iteratedWhitneyFibre n) :
    whitneyChart p n i q (c + d) = whitneyChart p n i q c + whitneyChart p n i q d := by
  induction n with
  | zero =>
    exact ((weightOneLineBundle s).localTriv i |>.symmL ℂ (p q)).map_add c d
  | succ n ih =>
    obtain ⟨a, c⟩ := c
    obtain ⟨b, d'⟩ := d
    show (whitneyChart p n i q (a + b),
        ((weightOneLineBundle s).localTriv i |>.symmL ℂ (p q)) (c + d')) =
      (whitneyChart p n i q a + whitneyChart p n i q b,
        ((weightOneLineBundle s).localTriv i |>.symmL ℂ (p q)) c +
          ((weightOneLineBundle s).localTriv i |>.symmL ℂ (p q)) d')
    rw [ih a b]
    exact congrArg₂ Prod.mk rfl
      (((weightOneLineBundle s).localTriv i |>.symmL ℂ (p q)).map_add c d')

private theorem whitneyChart_map_smul (p : C(B, TauCeti.ComplexProjectiveSpace s)) (n : ℕ)
    (i : Fin (s + 1)) (q : B) (z : ℂ) (c : iteratedWhitneyFibre n) :
    whitneyChart p n i q (z • c) = z • whitneyChart p n i q c := by
  induction n with
  | zero =>
    exact ((weightOneLineBundle s).localTriv i |>.symmL ℂ (p q)).map_smul z c
  | succ n ih =>
    obtain ⟨a, c'⟩ := c
    have h1 : (z • (a, c')).1 = z • a := rfl
    have h2 : (z • (a, c')).2 = z • c' := rfl
    show (whitneyChart p n i q (z • (a, c')).1,
        ((weightOneLineBundle s).localTriv i |>.symmL ℂ (p q)) (z • (a, c')).2) =
      (z • whitneyChart p n i q a,
        z • (((weightOneLineBundle s).localTriv i |>.symmL ℂ (p q)) c'))
    rw [h1, h2, ih]
    exact congrArg₂ Prod.mk rfl
      (((weightOneLineBundle s).localTriv i |>.symmL ℂ (p q)).map_smul z c')

private theorem whitneyChart_continuous (p : C(B, TauCeti.ComplexProjectiveSpace s)) (n : ℕ)
    (i : Fin (s + 1)) (q : B) :
    Continuous (whitneyChart p n i q) := by
  induction n with
  | zero => exact ((weightOneLineBundle s).localTriv i |>.symmL ℂ (p q)).continuous
  | succ n ih =>
    show Continuous fun (v : iteratedWhitneyFibre (n + 1)) => (whitneyChart p n i q v.1,
      ((weightOneLineBundle s).localTriv i |>.symmL ℂ (p q)) v.2)
    exact (ih.comp continuous_fst).prodMk
      (((weightOneLineBundle s).localTriv i |>.symmL ℂ (p q)).continuous.comp continuous_snd)

private theorem whitneyChartInv_continuous (p : C(B, TauCeti.ComplexProjectiveSpace s)) (n : ℕ)
    (i : Fin (s + 1)) (q : B) :
    Continuous (whitneyChartInv p n i q) := by
  induction n with
  | zero =>
    exact ((weightOneLineBundle s).localTriv i |>.continuousLinearMapAt ℂ (p q)).continuous
  | succ n ih =>
    show Continuous fun (v : iteratedWhitney (fun q => (weightOneLineBundle s).Fiber (p q)) (n + 1) q) =>
      (whitneyChartInv p n i q v.1,
        ((weightOneLineBundle s).localTriv i |>.continuousLinearMapAt ℂ (p q)) v.2)
    exact (ih.comp continuous_fst).prodMk
      (((weightOneLineBundle s).localTriv i |>.continuousLinearMapAt ℂ (p q)).continuous.comp
        continuous_snd)

private theorem whitneyChartInv_chart (p : C(B, TauCeti.ComplexProjectiveSpace s)) (n : ℕ)
    (i : Fin (s + 1)) (q : B)
    (hi : p q ∈ TauCeti.ComplexProjectiveSpace.affineOpen i) (c : iteratedWhitneyFibre n) :
    whitneyChartInv p n i q (whitneyChart p n i q c) = c := by
  have hb : p q ∈ ((weightOneLineBundle s).localTriv i).baseSet := by
    rw [← VectorBundleCore.baseSet_at]
    rw [weightOneLineBundle_baseSet]
    exact hi
  induction n with
  | zero =>
    exact ((weightOneLineBundle s).localTriv i).continuousLinearMapAt_symmL hb c
  | succ n ih =>
    obtain ⟨a, c⟩ := c
    show (whitneyChartInv p n i q (whitneyChart p n i q a),
        ((weightOneLineBundle s).localTriv i |>.continuousLinearMapAt ℂ (p q))
          (((weightOneLineBundle s).localTriv i |>.symmL ℂ (p q)) c)) = (a, c)
    rw [ih]
    exact congrArg₂ Prod.mk rfl
      (((weightOneLineBundle s).localTriv i).continuousLinearMapAt_symmL hb c)

private theorem whitneyChart_inv_chart (p : C(B, TauCeti.ComplexProjectiveSpace s)) (n : ℕ)
    (i : Fin (s + 1)) (q : B)
    (hi : p q ∈ TauCeti.ComplexProjectiveSpace.affineOpen i)
    (y : iteratedWhitney ((⇑p) *ᵖ (weightOneLineBundle s).Fiber) n q) :
    whitneyChart p n i q (whitneyChartInv p n i q y) = y := by
  have hb : p q ∈ ((weightOneLineBundle s).localTriv i).baseSet := by
    rw [← VectorBundleCore.baseSet_at]
    rw [weightOneLineBundle_baseSet]
    exact hi
  induction n with
  | zero =>
    exact ((weightOneLineBundle s).localTriv i).symmL_continuousLinearMapAt hb y
  | succ n ih =>
    obtain ⟨u, c⟩ := y
    show (whitneyChart p n i q (whitneyChartInv p n i q u),
        ((weightOneLineBundle s).localTriv i |>.symmL ℂ (p q))
          (((weightOneLineBundle s).localTriv i |>.continuousLinearMapAt ℂ (p q)) c)) = (u, c)
    rw [ih]
    exact congrArg₂ Prod.mk rfl
      (((weightOneLineBundle s).localTriv i).symmL_continuousLinearMapAt hb c)

/-- On the affine charts, the coordinate map of the weight-one line changes by the
homogeneous ratio. -/
private theorem symmL_ratio (p : C(B, TauCeti.ComplexProjectiveSpace s))
    {i j : Fin (s + 1)} {q : B}
    (hi : p q ∈ TauCeti.ComplexProjectiveSpace.affineOpen i)
    (hj : p q ∈ TauCeti.ComplexProjectiveSpace.affineOpen j) (z : ℂ) :
    ((weightOneLineBundle s).localTriv i |>.symmL ℂ (p q))
        (TauCeti.ComplexProjectiveSpace.ratio i j (p q) * z) =
      ((weightOneLineBundle s).localTriv j |>.symmL ℂ (p q)) z := by
  have hb_i : p q ∈ ((weightOneLineBundle s).localTriv i).baseSet := by
    rw [← VectorBundleCore.baseSet_at]
    rw [weightOneLineBundle_baseSet]
    exact hi
  have hb_j : p q ∈ ((weightOneLineBundle s).localTriv j).baseSet := by
    rw [← VectorBundleCore.baseSet_at]
    rw [weightOneLineBundle_baseSet]
    exact hj
  have hidx : p q ∈ TauCeti.ComplexProjectiveSpace.affineOpen
      ((weightOneLineBundle s).indexAt (p q)) := by
    have h := VectorBundleCore.mem_baseSet_at (weightOneLineBundle s) (p q)
    rw [weightOneLineBundle_baseSet] at h
    exact h
  rw [Trivialization.symmL_apply _ hb_i _, Trivialization.symmL_apply _ hb_j _,
    VectorBundleCore.localTriv_symm_apply (weightOneLineBundle s) i hb_i _,
    VectorBundleCore.localTriv_symm_apply (weightOneLineBundle s) j hb_j _,
    weightOneLineBundle_coordChange, weightOneLineBundle_coordChange]
  simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
  rw [← mul_assoc, ratio_mul_ratio p ((weightOneLineBundle s).indexAt (p q)) i j hidx hi]

/-- The Whitney chart under a change of affine chart: the ratio acts diagonally. -/
private theorem whitneyChart_change (p : C(B, TauCeti.ComplexProjectiveSpace s)) (n : ℕ)
    {i j : Fin (s + 1)} {q : B}
    (hi : p q ∈ TauCeti.ComplexProjectiveSpace.affineOpen i)
    (hj : p q ∈ TauCeti.ComplexProjectiveSpace.affineOpen j) (c : iteratedWhitneyFibre n) :
    whitneyChart p n i q (TauCeti.ComplexProjectiveSpace.ratio i j (p q) • c) =
      whitneyChart p n j q c := by
  induction n with
  | zero =>
    show ((weightOneLineBundle s).localTriv i |>.symmL ℂ (p q))
        (TauCeti.ComplexProjectiveSpace.ratio i j (p q) * c) =
      ((weightOneLineBundle s).localTriv j |>.symmL ℂ (p q)) c
    exact symmL_ratio p hi hj c
  | succ n ih =>
    obtain ⟨a, c'⟩ := c
    have h1 : (TauCeti.ComplexProjectiveSpace.ratio i j (p q) • (a, c')).1 =
        TauCeti.ComplexProjectiveSpace.ratio i j (p q) • a := rfl
    have h2 : (TauCeti.ComplexProjectiveSpace.ratio i j (p q) • (a, c')).2 =
        TauCeti.ComplexProjectiveSpace.ratio i j (p q) * c' := rfl
    show (whitneyChart p n i q (TauCeti.ComplexProjectiveSpace.ratio i j (p q) • (a, c')).1,
        ((weightOneLineBundle s).localTriv i |>.symmL ℂ (p q))
          (TauCeti.ComplexProjectiveSpace.ratio i j (p q) • (a, c')).2) =
      (whitneyChart p n j q a,
        ((weightOneLineBundle s).localTriv j |>.symmL ℂ (p q)) c')
    rw [h1, h2, ih]
    exact congrArg₂ Prod.mk rfl (symmL_ratio p hi hj c')

/-- The rank `n + 1` model comparison between `F` and the nested product model of the
Whitney sum, both of finite-dimensional rank `n + 1`. -/
private noncomputable def modelEquiv {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] {n : ℕ} (hF : Module.finrank ℂ F = n + 1) :
    F ≃L[ℂ] iteratedWhitneyFibre n :=
  ContinuousLinearEquiv.ofFinrankEq (by rw [hF, finrank_iteratedWhitneyFibre])

/-- The fixed-fibre continuity of the Whitney chart applied to a scalar-weighted argument. -/
private theorem whitneyChart_zero_continuous {X : Type} [TopologicalSpace X]
    (p : C(B, TauCeti.ComplexProjectiveSpace s)) (i : Fin (s + 1)) {q : B}
    (u : X → ℂ) (t : X → ℂ) (hu : Continuous u) (ht : Continuous t) :
    Continuous fun x => whitneyChart p 0 i q (u x • t x) :=
  (whitneyChart_continuous p 0 i q).comp (hu.smul ht)

/-- **Fixed-fibre continuity of the Whitney chart in a scalar-weighted coefficient map.** -/
private theorem whitneyChart_fibre_continuous {X : Type} [TopologicalSpace X]
    (p : C(B, TauCeti.ComplexProjectiveSpace s)) (i : Fin (s + 1)) {q : B}
    (n : ℕ) (u : X → ℂ) (t : X → iteratedWhitneyFibre n)
    (hu : Continuous u) (ht : Continuous t) :
    Continuous fun x => whitneyChart p n i q (u x • t x) := by
  induction n generalizing u hu with
  | zero => exact whitneyChart_zero_continuous p i u t hu ht
  | succ n ih =>
    show Continuous fun x => (whitneyChart p n i q (u x • (t x).1),
      ((weightOneLineBundle s).localTriv i |>.symmL ℂ (p q)) (u x • (t x).2))
    exact (ih u (fun x => (t x).1) hu (continuous_fst.comp ht)).prodMk
      ((whitneyChart_zero_continuous p i u (fun x => (t x).2) hu
        (continuous_snd.comp ht)))

/-- The total-space base case of the Whitney chart continuity with a variable base point. -/
private theorem whitneyChart_total_zero_continuous {X : Type} [TopologicalSpace X]
    (p : C(B, TauCeti.ComplexProjectiveSpace s)) (i : Fin (s + 1))
    (b : X → B) (u : X → ℂ) (t : X → ℂ)
    (hb : Continuous b) (hu : Continuous u) (ht : Continuous t)
    (he : ∀ x, p (b x) ∈ TauCeti.ComplexProjectiveSpace.affineOpen i) :
    Continuous fun x => TotalSpace.mk' (iteratedWhitneyFibre 0)
      (E := iteratedWhitney ((⇑p) *ᵖ (weightOneLineBundle s).Fiber) 0) (b x)
      (whitneyChart p 0 i (b x) (u x • t x)) := by
  apply Bundle.Pullback.continuous_iff.mpr
  refine ⟨hb, ?_⟩
  have hb' : Continuous fun x => p (b x) := p.continuous.comp hb
  exact Bundle.Trivialization.continuous_mk_symmL ((weightOneLineBundle s).localTriv i)
    (b := fun x => p (b x)) (v := fun x => u x • t x) hb' (hu.smul ht)
    (fun x => by rw [← VectorBundleCore.baseSet_at, weightOneLineBundle_baseSet]; exact he x)

/-- **Total-space continuity of the Whitney chart in a scalar-weighted coefficient map**, with a
variable base point. -/
private theorem whitneyChart_total_continuous {X : Type} [TopologicalSpace X]
    (p : C(B, TauCeti.ComplexProjectiveSpace s)) (i : Fin (s + 1)) (n : ℕ)
    (b : X → B) (u : X → ℂ) (t : X → iteratedWhitneyFibre n)
    (hb : Continuous b) (hu : Continuous u) (ht : Continuous t)
    (he : ∀ x, p (b x) ∈ TauCeti.ComplexProjectiveSpace.affineOpen i) :
    Continuous fun x => TotalSpace.mk' (iteratedWhitneyFibre n)
      (E := iteratedWhitney ((⇑p) *ᵖ (weightOneLineBundle s).Fiber) n) (b x)
      (whitneyChart p n i (b x) (u x • t x)) := by
  induction n generalizing b u hb hu he with
  | zero => exact whitneyChart_total_zero_continuous p i b u t hb hu ht he
  | succ n ih =>
    rw [FiberBundle.Prod.continuous_iff]
    refine ⟨?_, ?_⟩
    · exact ih b u (fun x => (t x).1) hb hu (continuous_fst.comp ht) (fun x => he x)
    · exact whitneyChart_total_zero_continuous p i b u (fun x => (t x).2) hb hu
        (continuous_snd.comp ht) (fun x => he x)

/-- The fibre map of the `i`-th chart agrees with that of the `j`-th on the overlap of the two
affine charts. -/
private theorem chart_map_eq {D : Type} [TopologicalSpace D] {F : Type}
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    (N : D → Type) [∀ b, AddCommGroup (N b)] [∀ b, Module ℂ (N b)]
    [∀ b, TopologicalSpace (N b)]
    (p : C(B, TauCeti.ComplexProjectiveSpace s)) (g : C(B, D))
    (σ : Fin (s + 1) → ∀ q : B, F ≃L[ℂ] N (g q)) (n : ℕ)
    (hratio : ∀ i j q, p q ∈ TauCeti.ComplexProjectiveSpace.affineOpen i →
      p q ∈ TauCeti.ComplexProjectiveSpace.affineOpen j →
      ∀ x : F, σ i q x = σ j q (TauCeti.ComplexProjectiveSpace.ratio i j (p q) • x))
    (hF : Module.finrank ℂ F = n + 1)
    {i j : Fin (s + 1)} {q : B}
    (hi : p q ∈ TauCeti.ComplexProjectiveSpace.affineOpen i)
    (hj : p q ∈ TauCeti.ComplexProjectiveSpace.affineOpen j) (y : N (g q)) :
    whitneyChart p n i q ((ratioMass p i q : ℂ) • conjModel n (modelEquiv hF ((σ i q).symm y))) =
      whitneyChart p n j q ((ratioMass p j q : ℂ) • conjModel n (modelEquiv hF ((σ j q).symm y))) := by
  have hr : TauCeti.ComplexProjectiveSpace.ratio i j (p q) ≠ 0 := ratio_ne_zero p hi hj
  have hstar0 : star (TauCeti.ComplexProjectiveSpace.ratio i j (p q)) ≠ 0 :=
    star_ne_zero.mpr hr
  have hji : TauCeti.ComplexProjectiveSpace.ratio j i (p q) =
      (TauCeti.ComplexProjectiveSpace.ratio i j (p q))⁻¹ := by
    have hre := ratio_mul_ratio' p j i hj hi
    field_simp [hr]
    linear_combination hre
  have hsymm : ∀ w : N (g q), (σ i q).symm w =
      (TauCeti.ComplexProjectiveSpace.ratio i j (p q))⁻¹ • (σ j q).symm w := fun w => by
    have h2 := hratio i j q hi hj ((TauCeti.ComplexProjectiveSpace.ratio i j (p q))⁻¹ •
      (σ j q).symm w)
    rw [smul_smul, mul_inv_cancel₀ hr, one_smul, (σ j q).apply_symm_apply] at h2
    have h3 : (σ i q) ((TauCeti.ComplexProjectiveSpace.ratio i j (p q))⁻¹ • (σ j q).symm w) =
        (σ i q) ((σ i q).symm w) := by
      rw [(σ i q).apply_symm_apply]
      exact h2
    exact ((σ i q).injective h3).symm
  have h2 : (ratioMass p i q : ℂ) =
      TauCeti.ComplexProjectiveSpace.ratio i j (p q) *
        ((ratioMass p j q : ℂ) * star (TauCeti.ComplexProjectiveSpace.ratio i j (p q))) := by
    have h := ratioMass_conj_ratio p i j q hi hj
    rw [hji] at h
    calc (ratioMass p i q : ℂ)
        = TauCeti.ComplexProjectiveSpace.ratio i j (p q) *
            ((TauCeti.ComplexProjectiveSpace.ratio i j (p q))⁻¹ * (ratioMass p i q : ℂ)) := by
            rw [← mul_assoc, mul_inv_cancel₀ hr, one_mul]
      _ = TauCeti.ComplexProjectiveSpace.ratio i j (p q) *
            ((ratioMass p j q : ℂ) * star (TauCeti.ComplexProjectiveSpace.ratio i j (p q))) := by
            rw [← h, starRingEnd_apply]
  have hcast : (ratioMass p i q : ℂ) *
        (star (TauCeti.ComplexProjectiveSpace.ratio i j (p q)))⁻¹ =
      (ratioMass p j q : ℂ) * TauCeti.ComplexProjectiveSpace.ratio i j (p q) := by
    calc ((ratioMass p i q : ℂ) *
          (star (TauCeti.ComplexProjectiveSpace.ratio i j (p q)))⁻¹)
        = (TauCeti.ComplexProjectiveSpace.ratio i j (p q) *
            ((ratioMass p j q : ℂ) * star (TauCeti.ComplexProjectiveSpace.ratio i j (p q)))) *
            (star (TauCeti.ComplexProjectiveSpace.ratio i j (p q)))⁻¹ := by rw [h2]
      _ = (ratioMass p j q : ℂ) * TauCeti.ComplexProjectiveSpace.ratio i j (p q) *
            (star (TauCeti.ComplexProjectiveSpace.ratio i j (p q)) *
              (star (TauCeti.ComplexProjectiveSpace.ratio i j (p q)))⁻¹) := by ring
      _ = (ratioMass p j q : ℂ) * TauCeti.ComplexProjectiveSpace.ratio i j (p q) := by
            rw [mul_inv_cancel₀ hstar0, mul_one]
  rw [hsymm]
  show whitneyChart p n i q ((ratioMass p i q : ℂ) •
      conjModel n (modelEquiv hF ((TauCeti.ComplexProjectiveSpace.ratio i j (p q))⁻¹ •
        (σ j q).symm y))) = _
  rw [map_smul]
  rw [conjModel_smul n, star_inv₀]
  rw [smul_smul, hcast, mul_comm (ratioMass p j q : ℂ)
    (TauCeti.ComplexProjectiveSpace.ratio i j (p q)), ← smul_smul]
  exact whitneyChart_change p n hi hj _

/-- **Continuity of the inverse frame on a chart.** Over an affine chart, the inverse of the
`i`-th frame, viewed fibrewise as a map into `F`, is continuous on the part of the total
space of `g *ᵖ N` lying over the chart. -/
private theorem continuousOn_sigma_symm {D : Type} [TopologicalSpace D]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    (N : D → Type) [TopologicalSpace (TotalSpace F N)]
    [∀ b, AddCommGroup (N b)] [∀ b, Module ℂ (N b)] [∀ b, TopologicalSpace (N b)]
    [FiberBundle F N] [VectorBundle ℂ F N]
    (p : C(B, TauCeti.ComplexProjectiveSpace s)) (g : C(B, D))
    (σ : Fin (s + 1) → ∀ q : B, F ≃L[ℂ] N (g q))
    (hσ : ∀ j, ContinuousOn (fun z : B × F => (⟨g z.1, σ j z.1 z.2⟩ : TotalSpace F N))
      ((p ⁻¹' TauCeti.ComplexProjectiveSpace.affineOpen j) ×ˢ univ))
    (i : Fin (s + 1)) :
    ContinuousOn (fun v : TotalSpace F ((⇑g) *ᵖ N) => (σ i v.proj).symm v.snd)
      ((π F ((⇑g) *ᵖ N)) ⁻¹' (p ⁻¹' TauCeti.ComplexProjectiveSpace.affineOpen i)) := by
  classical
  set Ω : Set B := p ⁻¹' TauCeti.ComplexProjectiveSpace.affineOpen i
  -- The forward frame, read on `Ω × F`, is continuous.
  have hH : Continuous (fun z : {q : B // q ∈ Ω} × F =>
      (⟨g z.1.1, σ i z.1.1 z.2⟩ : TotalSpace F N)) := by
    have hmap : Continuous (fun z : {q : B // q ∈ Ω} × F =>
        (⟨(z.1.1, z.2), Set.mem_prod.mpr ⟨z.1.2, mem_univ z.2⟩⟩ :
          {x : B × F // x ∈
            (p ⁻¹' TauCeti.ComplexProjectiveSpace.affineOpen i) ×ˢ (univ : Set F)})) :=
      ((continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd).subtype_mk _
    exact (continuousOn_iff_continuous_domRestrict.mp (hσ i)).comp hmap
  -- The forward frame, as a map of total spaces over the subtype `Ω`.
  have he : Continuous (fun w : TotalSpace F (Bundle.Trivial {q : B // q ∈ Ω} F) =>
      (⟨w.proj, σ i w.proj.1 w.snd⟩ :
        TotalSpace F ((⇑(g.restrict Ω)) *ᵖ N))) := by
    have hl : Continuous (fun w : TotalSpace F (Bundle.Trivial {q : B // q ∈ Ω} F) =>
        (⟨g w.proj.1, σ i w.proj.1 w.snd⟩ : TotalSpace F N)) := by
      have h2 := hH.comp (Bundle.Trivial.homeomorphProd {q : B // q ∈ Ω} F).continuous
      exact h2.congr (fun _ => rfl)
    apply Bundle.Pullback.continuous_iff.mpr
    refine ⟨FiberBundle.continuous_proj F _, ?_⟩
    exact hl
  -- Inverting a continuous family of fibrewise equivalences is continuous.
  letI := FiniteDimensional.completeSpace (𝕜 := ℂ) (E := F)
  have hG : Continuous (fun v' : TotalSpace F ((⇑(g.restrict Ω)) *ᵖ N) =>
      (⟨v'.proj, (σ i v'.proj.1).symm v'.snd⟩ :
        TotalSpace F (Bundle.Trivial {q : B // q ∈ Ω} F))) :=
    continuous_bundle_symm (𝕜 := ℂ) (B := {q : B // q ∈ Ω})
      (E₁ := Bundle.Trivial {q : B // q ∈ Ω} F)
      (E₂ := (⇑(g.restrict Ω)) *ᵖ N)
      (fun q : {q : B // q ∈ Ω} => σ i q.1) he
  -- Read out the `F`-component.
  have hGbar : Continuous (fun v' : TotalSpace F ((⇑(g.restrict Ω)) *ᵖ N) =>
        (σ i v'.proj.1).symm v'.snd) :=
    continuous_snd.comp ((Bundle.Trivial.homeomorphProd {q : B // q ∈ Ω} F).continuous.comp hG)
  -- Transport to the subtype of the total space over `Ω`.
  have hξ : Continuous
      (fun v : {v : TotalSpace F ((⇑g) *ᵖ N) // v.proj ∈ Ω} =>
        (⟨⟨v.1.proj, v.2⟩, v.1.snd⟩ :
          TotalSpace F ((⇑(g.restrict Ω)) *ᵖ N))) := by
    apply Bundle.Pullback.continuous_iff.mpr
    refine ⟨Continuous.subtype_mk
      ((FiberBundle.continuous_proj F ((⇑g) *ᵖ N)).comp continuous_subtypeVal)
      (fun v => v.2), ?_⟩
    exact (Pullback.continuous_lift F N g).comp continuous_subtypeVal
  have hfin : Continuous (((π F ((⇑g) *ᵖ N)) ⁻¹' Ω).domRestrict
      (fun v : TotalSpace F ((⇑g) *ᵖ N) => (σ i v.proj).symm v.snd)) := by
    have h := hGbar.comp hξ
    exact h.congr (fun _ => rfl)
  exact continuousOn_iff_continuous_domRestrict.mpr hfin

/-- The chart-`i` model of the local conjugate-linear equivalence between `g*N` and the
`n`-fold Whitney sum of the pullback of the weight one line bundle. The frame is normalized
by the reciprocal of the squared-norm sum of the ratios (the Fubini--Study factor), which is
what makes the map conjugate-linear and chart-independent. -/
private noncomputable def conjChartEquiv {D : Type} [TopologicalSpace D] {F : Type}
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    (N : D → Type) [∀ b, AddCommGroup (N b)] [∀ b, Module ℂ (N b)]
    [∀ b, TopologicalSpace (N b)]
    (p : C(B, TauCeti.ComplexProjectiveSpace s)) (g : C(B, D))
    (σ : Fin (s + 1) → ∀ q : B, F ≃L[ℂ] N (g q)) {n : ℕ}
    (hF : Module.finrank ℂ F = n + 1)
    (i : Fin (s + 1)) (q : B) (hi : p q ∈ TauCeti.ComplexProjectiveSpace.affineOpen i) :
    N (g q) ≃L⋆[ℂ] iteratedWhitney ((⇑p) *ᵖ (weightOneLineBundle s).Fiber) n q where
  toFun y := whitneyChart p n i q ((ratioMass p i q : ℂ) •
    conjModel n (modelEquiv hF ((σ i q).symm y)))
  invFun w := σ i q ((modelEquiv hF).symm (conjModel n (((ratioMass p i q : ℂ)⁻¹) •
    whitneyChartInv p n i q w)))
  left_inv y := by
    have hr : (ratioMass p i q : ℂ) ≠ 0 := by exact_mod_cast ratioMass_ne_zero p i hi
    show σ i q ((modelEquiv hF).symm (conjModel n (((ratioMass p i q : ℂ)⁻¹) •
        whitneyChartInv p n i q (whitneyChart p n i q ((ratioMass p i q : ℂ) •
          conjModel n (modelEquiv hF ((σ i q).symm y))))))) = y
    rw [whitneyChartInv_chart p n i q hi, smul_smul, inv_mul_cancel₀ hr, one_smul,
      conjModel_involutive, (modelEquiv hF).symm_apply_apply, (σ i q).apply_symm_apply]
  right_inv w := by
    have hr : (ratioMass p i q : ℂ) ≠ 0 := by exact_mod_cast ratioMass_ne_zero p i hi
    show whitneyChart p n i q ((ratioMass p i q : ℂ) • conjModel n
        (modelEquiv hF ((σ i q).symm (σ i q ((modelEquiv hF).symm
          (conjModel n (((ratioMass p i q : ℂ)⁻¹) • whitneyChartInv p n i q w))))))) = w
    rw [(σ i q).symm_apply_apply, ContinuousLinearEquiv.apply_symm_apply (modelEquiv hF),
      conjModel_involutive, smul_smul, mul_inv_cancel₀ hr, one_smul,
      whitneyChart_inv_chart p n i q hi]
  map_add' y z := by
    show whitneyChart p n i q ((ratioMass p i q : ℂ) • conjModel n
        (modelEquiv hF ((σ i q).symm (y + z)))) =
      whitneyChart p n i q ((ratioMass p i q : ℂ) • conjModel n (modelEquiv hF ((σ i q).symm y))) +
        whitneyChart p n i q ((ratioMass p i q : ℂ) • conjModel n
          (modelEquiv hF ((σ i q).symm z)))
    rw [map_add (σ i q).symm, map_add (modelEquiv hF), conjModel_add, smul_add,
      whitneyChart_map_add]
  map_smul' c y := by
    show whitneyChart p n i q ((ratioMass p i q : ℂ) • conjModel n
        (modelEquiv hF ((σ i q).symm (c • y)))) = starRingEnd ℂ c •
      whitneyChart p n i q ((ratioMass p i q : ℂ) • conjModel n (modelEquiv hF ((σ i q).symm y)))
    rw [map_smul (σ i q).symm, map_smul (modelEquiv hF), conjModel_smul n, starRingEnd_apply,
      smul_smul, whitneyChart_map_smul, whitneyChart_map_smul, smul_smul]
    congr 1
    ring
  continuous_toFun := by
    exact (whitneyChart_continuous p n i q).comp
      (continuous_const.smul ((conjModel_continuous n).comp
        ((modelEquiv hF).continuous.comp (σ i q).symm.continuous)))
  continuous_invFun := by
    exact (σ i q).continuous.comp
      ((modelEquiv hF).symm.continuous.comp
        ((conjModel_continuous n).comp
          (continuous_const.smul (whitneyChartInv_continuous p n i q))))

/-- On the chart, the total-space map induced by the chart-`i` equivalence is continuous on the
preimage of the chart. -/
private theorem continuousOn_chart_total {D : Type} [TopologicalSpace D] {F : Type}
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    (N : D → Type) [TopologicalSpace (TotalSpace F N)] [∀ b, AddCommGroup (N b)]
    [∀ b, Module ℝ (N b)] [∀ b, Module ℂ (N b)] [∀ b, IsScalarTower ℝ ℂ (N b)]
    [∀ b, TopologicalSpace (N b)] [FiberBundle F N] [VectorBundle ℂ F N]
    (p : C(B, TauCeti.ComplexProjectiveSpace s)) (g : C(B, D))
    (σ : Fin (s + 1) → ∀ q : B, F ≃L[ℂ] N (g q))
    (hσ : ∀ j, ContinuousOn (fun z : B × F => (⟨g z.1, σ j z.1 z.2⟩ : TotalSpace F N))
      ((p ⁻¹' TauCeti.ComplexProjectiveSpace.affineOpen j) ×ˢ univ))
    {n : ℕ} (hF : Module.finrank ℂ F = n + 1) (i : Fin (s + 1)) :
    ContinuousOn (fun v : TotalSpace F ((⇑g) *ᵖ N) =>
      TotalSpace.mk' (iteratedWhitneyFibre n)
        (E := iteratedWhitney ((⇑p) *ᵖ (weightOneLineBundle s).Fiber) n) v.proj
        (whitneyChart p n i v.proj ((ratioMass p i v.proj : ℂ) •
          conjModel n (modelEquiv hF ((σ i v.proj).symm v.snd)))))
      ((π F ((⇑g) *ᵖ N)) ⁻¹' (p ⁻¹' TauCeti.ComplexProjectiveSpace.affineOpen i)) := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine (whitneyChart_total_continuous p i n (fun w => w.1.proj)
    (fun w => ((ratioMass p i w.1.proj : ℝ) : ℂ))
    (fun w => conjModel n (modelEquiv hF ((σ i w.1.proj).symm w.1.snd)))
    ((FiberBundle.continuous_proj F ((⇑g) *ᵖ N)).comp continuous_subtypeVal) ?_ ?_
    (fun w => w.2)).congr (fun _ => rfl)
  · exact Complex.continuous_ofReal.comp
      ((continuousOn_iff_continuous_domRestrict.mp (continuousOn_ratioMass p i)).comp
        (Continuous.subtype_mk
          ((FiberBundle.continuous_proj F ((⇑g) *ᵖ N)).comp continuous_subtypeVal)
          (fun w => w.2)))
  · exact (conjModel_continuous n).comp ((modelEquiv hF).continuous.comp
      (continuousOn_iff_continuous_domRestrict.mp (continuousOn_sigma_symm N p g σ hσ i)))

/-- **Frames of weight one lines.** Let `N` be a complex vector bundle of rank `n + 1` on `D`,
let `g : B → D` and `p : B → ℙˢ` be continuous, and suppose that the pullback of `N` to `B` has
over each `p⁻¹(Uᵢ)` a frame `σᵢ`, with `σᵢ = (Xⱼ / Xᵢ) σⱼ` on the overlaps. Then the
pullback of `N` is conjugate linearly isomorphic to `n + 1` copies of the pullback of the
weight one line bundle. -/
theorem exists_conjugate_whitney_of_ratio_frames {B D : Type} [TopologicalSpace B]
    [TopologicalSpace D] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
    [IsScalarTower ℝ ℂ F] [FiniteDimensional ℂ F]
    (N : D → Type) [TopologicalSpace (TotalSpace F N)]
    [∀ b, AddCommGroup (N b)] [∀ b, Module ℝ (N b)] [∀ b, Module ℂ (N b)]
    [∀ b, IsScalarTower ℝ ℂ (N b)] [∀ b, TopologicalSpace (N b)]
    [FiberBundle F N] [VectorBundle ℂ F N] {n : ℕ} (hF : Module.finrank ℂ F = n + 1)
    {s : ℕ} (p : C(B, TauCeti.ComplexProjectiveSpace s)) (g : C(B, D))
    (σ : Fin (s + 1) → ∀ q : B, F ≃L[ℂ] N (g q))
    (hσ : ∀ i, ContinuousOn (fun z : B × F => (⟨g z.1, σ i z.1 z.2⟩ : TotalSpace F N))
      ((p ⁻¹' TauCeti.ComplexProjectiveSpace.affineOpen i) ×ˢ univ))
    (hratio : ∀ i j q, p q ∈ TauCeti.ComplexProjectiveSpace.affineOpen i →
      p q ∈ TauCeti.ComplexProjectiveSpace.affineOpen j →
      ∀ x : F, σ i q x = σ j q (TauCeti.ComplexProjectiveSpace.ratio i j (p q) • x)) :
    let E := (⇑p) *ᵖ (weightOneLineBundle s).Fiber
    let M := (⇑g) *ᵖ N
    ∃ φ : ∀ q, M q ≃L⋆[ℂ] iteratedWhitney E n q,
      Continuous fun v : TotalSpace F M =>
        TotalSpace.mk' (iteratedWhitneyFibre n) v.proj (φ v.proj v.snd) := by
  show ∃ φ : ∀ q, N (g q) ≃L⋆[ℂ] iteratedWhitney ((⇑p) *ᵖ (weightOneLineBundle s).Fiber) n q,
    Continuous fun v : TotalSpace F ((⇑g) *ᵖ N) =>
      TotalSpace.mk' (iteratedWhitneyFibre n) v.proj (φ v.proj v.snd)
  refine ⟨fun q => conjChartEquiv N p g σ hF
      (Classical.choose (TauCeti.ComplexProjectiveSpace.exists_mem_affineOpen (p q))) q
      (Classical.choose_spec (TauCeti.ComplexProjectiveSpace.exists_mem_affineOpen (p q))),
    ?_⟩
  rw [continuous_iff_continuousAt]
  intro v
  obtain ⟨i, hi⟩ := TauCeti.ComplexProjectiveSpace.exists_mem_affineOpen (p v.proj)
  have hopen : IsOpen ((π F ((⇑g) *ᵖ N)) ⁻¹' (p ⁻¹' TauCeti.ComplexProjectiveSpace.affineOpen i)) :=
    IsOpen.preimage (FiberBundle.continuous_proj F ((⇑g) *ᵖ N))
      (IsOpen.preimage p.continuous (TauCeti.ComplexProjectiveSpace.isOpen_affineOpen i))
  have hcontS : ContinuousOn
      (fun v : TotalSpace F ((⇑g) *ᵖ N) => TotalSpace.mk' (iteratedWhitneyFibre n)
        (E := iteratedWhitney ((⇑p) *ᵖ (weightOneLineBundle s).Fiber) n) v.proj
        ((fun q => conjChartEquiv N p g σ hF
          (Classical.choose (TauCeti.ComplexProjectiveSpace.exists_mem_affineOpen (p q))) q
          (Classical.choose_spec (TauCeti.ComplexProjectiveSpace.exists_mem_affineOpen (p q))))
          v.proj v.snd))
      ((π F ((⇑g) *ᵖ N)) ⁻¹' (p ⁻¹' TauCeti.ComplexProjectiveSpace.affineOpen i)) := by
    apply ContinuousOn.congr (continuousOn_chart_total N p g σ hσ hF i)
    intro w hw
    dsimp only
    have h := chart_map_eq N p g σ n hratio hF
      (Classical.choose_spec (TauCeti.ComplexProjectiveSpace.exists_mem_affineOpen (p w.proj)))
      hw w.snd
    exact congrArg (fun x => TotalSpace.mk' (iteratedWhitneyFibre n)
      (E := iteratedWhitney ((⇑p) *ᵖ (weightOneLineBundle s).Fiber) n) w.proj x) h
  have hvS : v ∈ (π F ((⇑g) *ᵖ N)) ⁻¹' (p ⁻¹' TauCeti.ComplexProjectiveSpace.affineOpen i) := hi
  exact ContinuousOn.continuousAt hcontS (hopen.mem_nhds hvS)

end HodgeAtoms
