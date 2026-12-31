module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.RingTheory.NovikovSeries.TopologicalRing
public import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
public import Mathlib.Topology.Algebra.Algebra
public import Mathlib.RingTheory.Ideal.Defs
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import TauCeti.Topology.Algebra.Group.Basic

public noncomputable section
open Filter TauCeti
open scoped Topology
namespace HodgeAtoms

variable {D R A : Type} [AddCommMonoid D] {E : D →+ ℝ}
  [CommRing R] [Ring A] [Algebra R A] [UniformSpace A] [IsUniformAddGroup A]
  [T2Space A]

omit [AddCommMonoid D] in
/-- Finite degree support lets us sum a family in a degreewise complete algebra. -/
theorem chart_hasSum_of_finite_degrees [NonarchimedeanRing A]
    (G : ℤ → AddSubgroup A) (hc : ∀ w, IsComplete (G w : Set A))
    (deg : D → ℤ) (f : D → A) (hf : ∀ d, f d ∈ G (deg d))
    (hfin : (deg '' Function.support f).Finite)
    (ht : Tendsto f cofinite (𝓝 0)) :
    HasSum f (∑' d, f d) ∧
      ∀ w, (∀ d, f d ≠ 0 → deg d = w) → (∑' d, f d) ∈ G w := by
  classical
  have piece (g : D → A) (w : ℤ) (hg : ∀ d, g d ∈ G w)
      (htg : Tendsto g cofinite (𝓝 0)) :
      ∃ a ∈ G w, HasSum g a := by
    have hC := NonarchimedeanAddGroup.cauchySeq_sum_of_tendsto_cofinite_zero htg
    refine hc w _ hC ?_
    rw [le_principal_iff, mem_map]
    exact mem_of_superset univ_mem fun s _ => (G w).sum_mem (fun d _ => hg d)
  constructor
  · let g (w : ℤ) (d : D) := if deg d = w then f d else 0
    have hg (w : ℤ) : ∃ a ∈ G w, HasSum (g w) a := by
      refine piece (g w) w ?_ ?_
      · intro d
        unfold g
        split
        · next h => exact h ▸ hf d
        · exact (G w).zero_mem
      · apply tendsto_def.mpr
        intro U hU
        refine mem_of_superset (tendsto_def.mp ht U hU) ?_
        intro d hd
        change g w d ∈ U
        unfold g
        split
        · exact hd
        · exact mem_of_mem_nhds hU
    choose a _ha ha using hg
    have H : HasSum f (∑ w ∈ hfin.toFinset, a w) := by
      refine (hasSum_sum (f := g) (s := hfin.toFinset) (fun w _ => ha w)).congr_fun ?_
      intro d
      dsimp only [g]
      rw [Finset.sum_ite_eq hfin.toFinset (deg d) (fun _ => f d)]
      split
      · rfl
      · next h =>
          by_contra hne
          exact h (hfin.mem_toFinset.mpr ⟨d, hne, rfl⟩)
    exact H.summable.hasSum
  · intro w hw
    obtain ⟨a, ha, hs⟩ := piece f w (by
      intro d
      by_cases hd : f d = 0
      · rw [hd]
        exact (G w).zero_mem
      · rw [← hw d hd]
        exact hf d) ht
    rw [hs.tsum_eq]
    exact ha

omit [T2Space A] in
/-- Multiplication of Novikov evaluations follows by grouping the product sum by total exponent. -/
theorem chart_novikov_hasSum_mul [NonarchimedeanRing A]
    (m : D → A) (hm : ∀ d e, m (d + e) = m d * m e)
    (x y : NovikovSeries R D E) (a b : A)
    (hx : HasSum (fun d => x.coeff d • m d) a)
    (hy : HasSum (fun d => y.coeff d • m d) b) :
    HasSum (fun d => (x * y).coeff d • m d) (a * b) := by
  classical
  let add : D × D → D := fun t => t.1 + t.2
  let F (t : D × D) := (x.coeff t.1 • m t.1) * (y.coeff t.2 • m t.2)
  have hab : HasSum F (a * b) := hx.mul_of_nonarchimedean hy
  have hσ := (Equiv.sigmaFiberEquiv add).hasSum_iff.mpr hab
  apply hσ.sigma
  intro d
  let s := (NovikovSeries.finite_setOf_add_eq x y d).toFinset
  have hs : ∀ t ∈ s, add t = d := fun t ht =>
    ((NovikovSeries.finite_setOf_add_eq x y d).mem_toFinset.mp ht).1
  have heq : (x * y).coeff d • m d =
      ∑ t ∈ s.subtype (fun t => add t = d), F t.val := by
    rw [Finset.sum_subtype_of_mem F hs, NovikovSeries.coeff_mul, Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro t ht
    have he : t.1 + t.2 = d := hs t ht
    change (x.coeff t.1 * y.coeff t.2) • m d = F t
    unfold F
    rw [← he, hm, smul_mul_assoc, mul_smul_comm, smul_smul]
  change HasSum (fun t : {t // add t = d} => F t.val) ((x * y).coeff d • m d)
  rw [heq]
  apply hasSum_sum_of_ne_finset_zero
  intro t ht
  by_cases hx0 : x.coeff t.val.1 = 0
  · simp only [F, hx0, zero_smul, zero_mul]
  by_cases hy0 : y.coeff t.val.2 = 0
  · simp only [F, hy0, zero_smul, mul_zero]
  exact (ht (Finset.mem_subtype.mpr
    ((NovikovSeries.finite_setOf_add_eq x y d).mem_toFinset.mpr ⟨t.property, hx0, hy0⟩))).elim

/-- Evaluate graded Novikov series at a multiplicative family of homogeneous monomials.
Only the individual target degrees need to be complete. -/
theorem exists_chart_novikov_evaluation [IsTopologicalRing A]
    (S : Subalgebra R (NovikovSeries R D E)) (deg : D → ℤ)
    (hs : ∀ x : S, (deg '' Function.support x.val.coeff).Finite)
    (G : ℤ → AddSubgroup A) (hc : ∀ w, IsComplete (G w : Set A))
    (I : ℕ → Ideal A)
    (hB : (𝓝 (0 : A)).HasBasis (fun _ => True) (fun n => (I n : Set A)))
    (m : D → A) (hm0 : m 0 = 1) (hm : ∀ d e, m (d + e) = m d * m e)
    (hg : ∀ d (r : R), r • m d ∈ G (deg d))
    (hf : ∀ n, {d | m d ∉ I n}.Finite) :
    ∃ φ : S →A[R] A, (∀ x : S, HasSum (fun d => x.val.coeff d • m d) (φ x)) ∧
      ∀ w (x : S), (∀ d, x.val.coeff d ≠ 0 → deg d = w) → φ x ∈ G w := by
  classical
  have ho (n : ℕ) : IsOpen (I n : Set A) :=
    (I n).toAddSubgroup.isOpen_of_mem_nhds (hB.mem_of_mem (i := n) trivial)
  let _ : NonarchimedeanRing A := {
    is_nonarchimedean := by
      intro U hU
      obtain ⟨n, _, hn⟩ := hB.mem_iff.mp hU
      exact ⟨⟨(I n).toAddSubgroup, ho n⟩, hn⟩ }
  let f (x : S) (d : D) : A := x.val.coeff d • m d
  let v (x : S) := ∑' d, f x d
  have hzero (x : S) (d : D) (hd : x.val.coeff d = 0) : f x d = 0 := by
    rw [show f x d = x.val.coeff d • m d from rfl, hd, zero_smul]
  have hmem (x : S) (n : ℕ) (d : D) (hd : m d ∈ I n) : f x d ∈ I n := by
    unfold f
    rw [Algebra.smul_def]
    exact (I n).mul_mem_left _ hd
  have hval (x : S) : HasSum (f x) (v x) ∧
      ∀ w, (∀ d, f x d ≠ 0 → deg d = w) → v x ∈ G w := by
    refine chart_hasSum_of_finite_degrees G hc deg (f x) (fun d => hg d _) ?_ ?_
    · exact (hs x).subset (Set.image_mono (fun d hd h => hd (hzero x d h)))
    · apply tendsto_def.mpr
      intro U hU
      obtain ⟨n, _, hn⟩ := hB.mem_iff.mp hU
      exact mem_cofinite.mpr ((hf n).subset fun d hd h => hd (hn (hmem x n d h)))
  have hscalar (r : R) : v (algebraMap R S r) = algebraMap R A r := by
    apply (hval _).1.unique
    refine (hasSum_ite_eq (0 : D) (algebraMap R A r)).congr_fun ?_
    intro d
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    change (r • (1 : NovikovSeries R D E)).coeff d • m d = _
    rw [NovikovSeries.coeff_smul, NovikovSeries.coeff_one]
    by_cases hd : d = 0
    · subst d
      simp [hm0]
    · simp [hd]
  let φ : S →ₐ[R] A := {
    toFun := v
    map_zero' := by simpa only [map_zero] using hscalar 0
    map_one' := by simpa only [map_one] using hscalar 1
    map_add' := by
      intro x y
      apply (hval _).1.unique
      refine ((hval x).1.add (hval y).1).congr_fun ?_
      intro d
      change (x.val + y.val).coeff d • m d = x.val.coeff d • m d + y.val.coeff d • m d
      rw [NovikovSeries.coeff_add, add_smul]
    map_mul' := fun x y => (hval (x * y)).1.unique
      (chart_novikov_hasSum_mul m hm x.val y.val _ _ (hval x).1 (hval y).1)
    commutes' := hscalar }
  have hcont : Continuous φ := by
    let _ : IsTopologicalAddGroup ↥S := AddSubgroupClass.isTopologicalAddGroup S
    apply continuous_of_continuousAt_zero φ
    rw [ContinuousAt, map_zero]
    apply tendsto_def.mpr
    intro U hU
    obtain ⟨n, _, hn⟩ := hB.mem_iff.mp hU
    obtain ⟨b, hb⟩ := ((hf n).image E).bddAbove
    have ht : Tendsto (fun x : S => x.val) (𝓝 0) (𝓝 (0 : NovikovSeries R D E)) :=
      continuous_subtypeVal.tendsto (0 : S)
    have hev := NovikovSeries.tendsto_nhds_iff.mp ht (b + 1)
    refine mem_of_superset hev ?_
    intro x hx
    apply hn
    have hclosed := (I n).toAddSubgroup.isClosed_of_isOpen (ho n)
    refine HasSum.mem (s := (I n).toAddSubgroup) hclosed ?_ (hval x).1
    intro d
    by_cases hd : m d ∈ I n
    · exact hmem x n d hd
    · have hle : E d ≤ b := hb ⟨d, hd, rfl⟩
      have hz : x.val.coeff d = 0 :=
        (hx d (hle.trans_lt (lt_add_one b))).trans (NovikovSeries.coeff_zero _)
      rw [hzero x d hz]
      exact (I n).zero_mem
  refine ⟨⟨φ, hcont⟩, fun x => (hval x).1, ?_⟩
  intro w x hx
  exact (hval x).2 w fun d hd => hx d fun h => hd (hzero x d h)

end HodgeAtoms
