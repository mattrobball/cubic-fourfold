module

public import Mathlib.Geometry.Convex.Cone.Simplicial
public import TauCeti.Geometry.Toric.Algebraic.Fan.Basic
import TauCeti.Geometry.Convex.Cone.MinkowskiWeyl
import TauCeti.Geometry.Convex.Cone.Face.Exposed
import TauCeti.Geometry.Convex.Cone.Face.Simplicial
import TauCeti.Geometry.Toric.Algebraic.DualSemigroup.Separation
import Mathlib.Topology.Algebra.Order.Field

/-!
# The fan of lower faces of finitely many vectors with heights

Let `x j` be finitely many lattice vectors with heights `ω j`. A linear form `m` with `m (x j) ≤ ω j`
for all `j` is called admissible here, and `x j` is tight for `m` when equality holds. When the tight
vectors of every admissible form are linearly independent, the cones spanned by the tight vectors of
the admissible forms are the cones of a simplicial fan with support the cone of all `x j`, and they
are the domains of linearity of one convex function.
-/

public section

namespace HodgeAtoms

open TauCeti.Toric Filter Topology

section Real

variable {V ι : Type*} [AddCommGroup V] [Module ℝ V] [Fintype ι] {x : ι → V} {ω : ι → ℝ}

/-- An admissible form is at most any other admissible form on the cone of the tight vectors of the
latter, with equality exactly on the cone of its own tight vectors. -/
theorem admissible_le_and_eq_iff {m m' : V →ₗ[ℝ] ℝ} (hm : ∀ j, m (x j) ≤ ω j) {p : V}
    (hm' : ∀ j, m' (x j) ≤ ω j)
    (hp : p ∈ PointedCone.hull ℝ (x '' {j | m' (x j) = ω j})) :
    m p ≤ m' p ∧ (m p = m' p ↔ p ∈ PointedCone.hull ℝ (x '' {j | m (x j) = ω j})) := by
  classical
  have key : ∀ {m m' : V →ₗ[ℝ] ℝ}, (∀ j, m (x j) ≤ ω j) →
      ∀ {p : V}, p ∈ PointedCone.hull ℝ (x '' {j | m' (x j) = ω j}) → m p ≤ m' p := by
    intro m m' hm p hp
    induction hp using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j, hj, rfl⟩ := hy
      exact (hm j).trans (Eq.ge hj)
    | zero => rw [map_zero, map_zero]
    | add y z _ _ hy hz =>
      rw [map_add, map_add]
      exact add_le_add hy hz
    | smul a y _ hy =>
      change m (a.1 • y) ≤ m' (a.1 • y)
      rw [map_smul, map_smul]
      exact mul_le_mul_of_nonneg_left hy a.2
  refine ⟨key hm hp, fun h => ?_, fun h => le_antisymm (key hm hp) (key hm' h)⟩
  obtain ⟨a, ha0, ha, rfl⟩ := PointedCone.mem_hull_image_iff_sum.1 hp
  have h2 : ∑ j, a j * ω j = ∑ j, a j * m' (x j) := Finset.sum_congr rfl fun j _ => by
    by_cases hj : m' (x j) = ω j
    · rw [hj]
    · rw [ha0 j hj, zero_mul, zero_mul]
  have h1 : ∑ j, a j * (ω j - m (x j)) = 0 := by
    simp only [map_sum, map_smul, smul_eq_mul] at h
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [h2, h, sub_self]
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => mul_nonneg (ha j) (sub_nonneg.2 (hm j)))).1 h1
  refine PointedCone.mem_hull_image_iff_sum.2 ⟨a, fun j hj => ?_, ha, rfl⟩
  rcases mul_eq_zero.1 (h3 j (Finset.mem_univ j)) with h4 | h4
  · exact h4
  · exact absurd (sub_eq_zero.1 h4).symm hj

/-- The cone in `V × ℝ` over the points `(x j, ω j)` and the upward direction. -/
private def epiCone (x : ι → V) (ω : ι → ℝ) : PointedCone ℝ (V × ℝ) :=
  PointedCone.hull ℝ (Set.range fun j : Option ι => j.elim (0, 1) fun j => (x j, ω j))

omit [Fintype ι] in
private theorem mem_epiCone_up : ((0 : V), (1 : ℝ)) ∈ epiCone x ω :=
  PointedCone.subset_hull ⟨none, rfl⟩

omit [Fintype ι] in
private theorem mem_epiCone_point (j : ι) : (x j, ω j) ∈ epiCone x ω :=
  PointedCone.subset_hull ⟨some j, rfl⟩

private theorem mem_epiCone_iff {q : V × ℝ} :
    q ∈ epiCone x ω ↔ ∃ (b : ℝ) (a : ι → ℝ), 0 ≤ b ∧ (∀ j, 0 ≤ a j) ∧
      ∑ j, a j • x j = q.1 ∧ b + ∑ j, a j * ω j = q.2 := by
  classical
  rw [epiCone, ← Set.image_univ, PointedCone.mem_hull_image_iff_sum]
  constructor
  · rintro ⟨c, -, hc, rfl⟩
    refine ⟨c none, fun j => c (some j), hc _, fun j => hc _, ?_, ?_⟩
    · simp [Fintype.sum_option, Prod.fst_sum]
    · simp [Fintype.sum_option, Prod.snd_sum]
  · rintro ⟨b, a, hb, ha, h1, h2⟩
    refine ⟨fun j => j.elim b a, fun j hj => absurd (Set.mem_univ j) hj, ?_, ?_⟩
    · rintro (_ | j)
      · exact hb
      · exact ha j
    · refine Prod.ext ?_ ?_
      · simpa [Fintype.sum_option, Prod.fst_sum] using h1
      · simpa [Fintype.sum_option, Prod.snd_sum] using h2

/-- When some form is positive on all `x j`, the downward direction is not in the cone. -/
private theorem down_notMem_epiCone (hpos : ∃ f : V →ₗ[ℝ] ℝ, ∀ j, 0 < f (x j)) :
    ((0 : V), (-1 : ℝ)) ∉ epiCone x ω := by
  obtain ⟨f, hf⟩ := hpos
  intro h
  obtain ⟨b, a, hb, ha, h1, h2⟩ := mem_epiCone_iff.1 h
  have h3 : ∑ j, a j * f (x j) = 0 := by
    have := congrArg f h1
    simpa [map_sum] using this
  have h4 := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => mul_nonneg (ha j) (hf j).le)).1 h3
  have h5 : ∑ j, a j * ω j = 0 := Finset.sum_eq_zero fun j hj => by
    rw [(mul_eq_zero.1 (h4 j hj)).resolve_right (hf j).ne', zero_mul]
  rw [h5, add_zero] at h2
  change b = -1 at h2
  linarith

/-- Every point of the cone of the `x j` lies in the cone of the tight vectors of an admissible
form, when some linear form is positive on all `x j`. -/
theorem exists_admissible_mem [FiniteDimensional ℝ V] (hpos : ∃ f : V →ₗ[ℝ] ℝ, ∀ j, 0 < f (x j))
    {p : V} (hp : p ∈ PointedCone.hull ℝ (Set.range x)) :
    ∃ m : V →ₗ[ℝ] ℝ, (∀ j, m (x j) ≤ ω j) ∧
      p ∈ PointedCone.hull ℝ (x '' {j | m (x j) = ω j}) := by
  classical
  obtain ⟨s, hs⟩ := Submodule.FG.cone_dualFG
    (C := epiCone x ω) (Submodule.fg_span (Set.finite_range _))
  have hmem : ∀ q, q ∈ epiCone x ω ↔ ∀ f ∈ s, 0 ≤ f q := fun q => by
    rw [← hs]
    rfl
  have hup : ∀ f ∈ s, 0 ≤ f (0, 1) := (hmem _).1 mem_epiCone_up
  have hsplit : ∀ (f : Module.Dual ℝ (V × ℝ)) (v : V) (t : ℝ), f (v, t) = f (v, 0) + t * f (0, 1) :=
    fun f v t => by
      rw [← smul_eq_mul, ← map_smul, ← map_add]
      simp
  obtain ⟨a, -, ha, hap⟩ := PointedCone.mem_hull_image_iff_sum.1 (Set.image_univ (f := x) ▸ hp)
  have hpa : (p, ∑ j, a j * ω j) ∈ epiCone x ω :=
    mem_epiCone_iff.2 ⟨0, a, le_rfl, ha, hap, zero_add _⟩
  have hne : (s.filter fun f => 0 < f (0, 1)).Nonempty := by
    by_contra hcon
    refine down_notMem_epiCone (ω := ω) hpos ((hmem _).2 fun f hf => ?_)
    have h0 : f (0, 1) = 0 := le_antisymm
      (not_lt.1 fun h => hcon ⟨f, Finset.mem_filter.2 ⟨hf, h⟩⟩) (hup f hf)
    rw [hsplit, h0, mul_zero, add_zero]
    exact (map_zero f).ge
  obtain ⟨f₀, hf₀, hmax⟩ := Finset.exists_max_image _ (fun f => -f (p, 0) / f (0, 1)) hne
  obtain ⟨hf₀s, hf₀pos⟩ := Finset.mem_filter.1 hf₀
  let m : V →ₗ[ℝ] ℝ := (-(f₀ (0, 1))⁻¹) • f₀.comp (LinearMap.inl ℝ V ℝ)
  have hmv : ∀ v, m v = -f₀ (v, 0) / f₀ (0, 1) := fun v => by
    change -(f₀ (0, 1))⁻¹ * f₀ (v, 0) = _
    rw [neg_mul, neg_div, div_eq_inv_mul]
  have hm : ∀ j, m (x j) ≤ ω j := fun j => by
    have h := (hmem _).1 (mem_epiCone_point (x := x) (ω := ω) j) f₀ hf₀s
    rw [hsplit] at h
    rw [hmv, div_le_iff₀ hf₀pos]
    linarith
  have hpm : (p, m p) ∈ epiCone x ω := (hmem _).2 fun f hf => by
    rw [hsplit]
    rcases (hup f hf).eq_or_lt with h0 | h0
    · have h := (hmem _).1 hpa f hf
      rw [hsplit, ← h0, mul_zero] at h
      rwa [← h0, mul_zero]
    · have h := hmax f (Finset.mem_filter.2 ⟨hf, h0⟩)
      change -f (p, 0) / f (0, 1) ≤ -f₀ (p, 0) / f₀ (0, 1) at h
      rw [← hmv, div_le_iff₀ h0] at h
      linarith
  obtain ⟨b, c, hb, hc, hcp, hcm⟩ := mem_epiCone_iff.1 hpm
  change ∑ j, c j • x j = p at hcp
  change b + ∑ j, c j * ω j = m p at hcm
  have h1 : ∑ j, c j * (ω j - m (x j)) = -b := by
    have h2 : m p = ∑ j, c j * m (x j) := by
      rw [← hcp, map_sum]
      simp only [map_smul, smul_eq_mul]
    simp only [mul_sub, Finset.sum_sub_distrib]
    linarith
  have hnn : ∀ j ∈ Finset.univ, 0 ≤ c j * (ω j - m (x j)) :=
    fun j _ => mul_nonneg (hc j) (sub_nonneg.2 (hm j))
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg hnn).1
    (le_antisymm (h1.trans_le (neg_nonpos.2 hb)) (Finset.sum_nonneg hnn))
  refine ⟨m, hm, PointedCone.mem_hull_image_iff_sum.2 ⟨c, fun j hj => ?_, hc, hcp⟩⟩
  rcases mul_eq_zero.1 (h3 j (Finset.mem_univ j)) with h4 | h4
  · exact h4
  · exact absurd (sub_eq_zero.1 h4).symm hj

/-- A face of the cone of the tight vectors of an admissible form is the cone of the tight vectors
of another one. -/
theorem exists_admissible_of_isFaceOf {m : V →ₗ[ℝ] ℝ} (hm : ∀ j, m (x j) ≤ ω j)
    {κ : PointedCone ℝ V} (hκ : κ.IsFaceOf (PointedCone.hull ℝ (x '' {j | m (x j) = ω j}))) :
    ∃ m' : V →ₗ[ℝ] ℝ, (∀ j, m' (x j) ≤ ω j) ∧
      κ = PointedCone.hull ℝ (x '' {j | m' (x j) = ω j}) := by
  obtain ⟨f, hf, hf0⟩ := hκ.exists_nonneg_linear_zero_iff
    (Submodule.fg_span ((Set.toFinite _).image x))
  have hj : ∀ {j}, m (x j) = ω j → x j ∈ PointedCone.hull ℝ (x '' {j | m (x j) = ω j}) :=
    fun h => PointedCone.subset_hull (Set.mem_image_of_mem x h)
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ j, m (x j) < ω j → m (x j) - ε * f (x j) < ω j := by
    refine Filter.eventually_all.2 fun j => ?_
    by_cases h : m (x j) < ω j
    · have hc : Tendsto (fun ε : ℝ => m (x j) - ε * f (x j)) (𝓝[>] 0) (𝓝 (m (x j))) :=
        ((by fun_prop : Continuous fun ε : ℝ => m (x j) - ε * f (x j)).tendsto' 0 _
          (by simp)).mono_left nhdsWithin_le_nhds
      exact (hc.eventually_lt_const h).mono fun ε hε _ => hε
    · exact Filter.Eventually.of_forall fun ε h' => absurd h' h
  obtain ⟨ε, hε, hε0⟩ := (hev.and self_mem_nhdsWithin).exists
  have hε0 : 0 < ε := hε0
  have hval : ∀ j, (m - ε • f) (x j) = m (x j) - ε * f (x j) := fun j => rfl
  have htight : ∀ j, (m - ε • f) (x j) = ω j ↔ m (x j) = ω j ∧ x j ∈ κ := by
    intro j
    rw [hval]
    constructor
    · intro h
      have h1 : m (x j) = ω j := (hm j).eq_or_lt.resolve_right fun h' => (hε j h').ne h
      refine ⟨h1, (hf0 _ (hj h1)).1 ?_⟩
      have h2 : ε * f (x j) = 0 := by linarith
      exact (mul_eq_zero.1 h2).resolve_left hε0.ne'
    · rintro ⟨h1, h2⟩
      rw [(hf0 _ (hj h1)).2 h2, mul_zero, sub_zero, h1]
  refine ⟨m - ε • f, fun j => ?_, ?_⟩
  · rcases (hm j).eq_or_lt with h | h
    · rw [hval]
      have := mul_nonneg hε0.le (hf _ (hj h))
      linarith
    · exact (hε j h).le
  · have hset : x '' {j | (m - ε • f) (x j) = ω j} = x '' {j | m (x j) = ω j} ∩ κ := by
      ext v
      constructor
      · rintro ⟨j, h, rfl⟩
        exact ⟨Set.mem_image_of_mem x ((htight j).1 h).1, ((htight j).1 h).2⟩
      · rintro ⟨⟨j, h, rfl⟩, h'⟩
        exact Set.mem_image_of_mem x ((htight j).2 ⟨h, h'⟩)
    rw [hset]
    exact hκ.eq_hull_inter_of_eq_hull rfl

/-- One function takes, on the cone of the `x j`, the largest value of all admissible forms. Each
form agrees with it exactly on the cone of its tight vectors. -/
theorem exists_upper_envelope [FiniteDimensional ℝ V]
    (hpos : ∃ f : V →ₗ[ℝ] ℝ, ∀ j, 0 < f (x j)) :
    ∃ Ψ : V → ℝ, ∀ m : V →ₗ[ℝ] ℝ, (∀ j, m (x j) ≤ ω j) →
      ∀ p ∈ PointedCone.hull ℝ (Set.range x),
        m p ≤ Ψ p ∧ (m p = Ψ p ↔ p ∈ PointedCone.hull ℝ (x '' {j | m (x j) = ω j})) := by
  classical
  choose! M hM hMp using fun (p : V) (hp : p ∈ PointedCone.hull ℝ (Set.range x)) =>
    exists_admissible_mem (ω := ω) hpos hp
  exact ⟨fun p => M p p, fun m hm p hp => admissible_le_and_eq_iff hm (hM p hp) (hMp p hp)⟩

end Real

section Lattice

variable {N V ι : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] [Finite ι]

/-- A form positive on some vectors is positive on all nonzero vectors of the cone they span. -/
private theorem eq_zero_or_pos_of_mem_hull {s : Set V} {f : V →ₗ[ℝ] ℝ} (hf : ∀ x ∈ s, 0 < f x)
    {p : V} (hp : p ∈ PointedCone.hull ℝ s) : p = 0 ∨ 0 < f p := by
  induction hp using Submodule.span_induction with
  | mem y hy => exact Or.inr (hf y hy)
  | zero => exact Or.inl rfl
  | add y z _ _ hy hz =>
    rcases hy with rfl | hy
    · rwa [zero_add]
    · rcases hz with rfl | hz
      · rw [add_zero]
        exact Or.inr hy
      · rw [map_add]
        exact Or.inr (add_pos hy hz)
  | smul a y _ hy =>
    change a.1 • y = 0 ∨ 0 < f (a.1 • y)
    rcases hy with rfl | hy
    · exact Or.inl (smul_zero _)
    · rcases a.2.eq_or_lt with h | h
      · exact Or.inl (by rw [← h, zero_smul])
      · rw [map_smul]
        exact Or.inr (mul_pos h hy)

/-- When some linear form is positive on all the vectors, the cones of the tight vectors of the
admissible forms are the cones of a fan with support the cone of all the vectors. -/
theorem exists_lowerFaceFan_of_pos {i : N →+ V} (hi : IsIntegralLattice i) {n : ι → N} {ω : ι → ℝ}
    (hpos : ∃ f : V →ₗ[ℝ] ℝ, ∀ j, 0 < f (i (n j))) :
    ∃ Φ : Fan i, (∀ κ, κ ∈ Φ.cones ↔ ∃ m : V →ₗ[ℝ] ℝ, (∀ j, m (i (n j)) ≤ ω j) ∧
        κ = PointedCone.hull ℝ ((fun j => i (n j)) '' {j | m (i (n j)) = ω j})) ∧
      Φ.support = PointedCone.hull ℝ (Set.range fun j => i (n j)) := by
  classical
  have := Fintype.ofFinite ι
  have : FiniteDimensional ℝ V := hi.finiteDimensional
  obtain ⟨f, hf⟩ := hpos
  let Φ : Fan i :=
    { lattice := hi
      cones := {κ | ∃ m : V →ₗ[ℝ] ℝ, (∀ j, m (i (n j)) ≤ ω j) ∧
        κ = PointedCone.hull ℝ ((fun j => i (n j)) '' {j | m (i (n j)) = ω j})}
      finite_cones := by
        refine (Set.finite_range fun A : Set ι =>
          PointedCone.hull ℝ ((fun j => i (n j)) '' A)).subset ?_
        rintro κ ⟨m, -, rfl⟩
        exact ⟨_, rfl⟩
      isToricCone := by
        rintro κ ⟨m, hm, rfl⟩
        refine ⟨?_, ?_⟩
        · have h := isLatticeRational_hull_image i
            ((Finset.univ.filter fun j => m (i (n j)) = ω j).image n)
          rw [Finset.coe_image, Set.image_image, Finset.coe_filter] at h
          simpa only [Finset.mem_univ, true_and] using h
        · intro p hp hp0 hneg
          have hfs : ∀ x ∈ (fun j => i (n j)) '' {j | m (i (n j)) = ω j}, 0 < f x := by
            rintro _ ⟨j, -, rfl⟩
            exact hf j
          have h1 := (eq_zero_or_pos_of_mem_hull hfs hp).resolve_left hp0
          have h2 := (eq_zero_or_pos_of_mem_hull hfs hneg).resolve_left (neg_ne_zero.2 hp0)
          rw [map_neg] at h2
          linarith
      mem_of_isFaceOf := by
        rintro σ τ ⟨m, hm, rfl⟩ hτ
        exact exists_admissible_of_isFaceOf hm hτ
      inf_isFaceOf_left := by
        rintro σ τ ⟨m, hm, rfl⟩ ⟨m', hm', rfl⟩
        have h := PointedCone.isFaceOf_inf_ker (φ := m - m')
          (C := PointedCone.hull ℝ ((fun j => i (n j)) '' {j | m (i (n j)) = ω j}))
          fun p hp => sub_nonneg.2 (admissible_le_and_eq_iff hm' hm hp).1
        convert h using 1
        ext p
        refine and_congr_right fun hp => ?_
        refine (admissible_le_and_eq_iff hm' hm hp).2.symm.trans ?_
        exact eq_comm.trans sub_eq_zero.symm }
  refine ⟨Φ, fun κ => Iff.rfl, ?_⟩
  ext p
  rw [Fan.mem_support, SetLike.mem_coe]
  constructor
  · rintro ⟨κ, ⟨m, -, rfl⟩, hp⟩
    exact Submodule.span_mono (Set.image_subset_range _ _) hp
  · intro hp
    obtain ⟨m, hm, hpm⟩ := exists_admissible_mem (ω := ω) ⟨f, hf⟩ hp
    exact ⟨_, ⟨m, hm, rfl⟩, hpm⟩

/-- When the tight vectors of every admissible form are linearly independent, the cones of the tight
vectors are the cones of a simplicial fan with support the cone of all the vectors. -/
theorem exists_lowerFaceFan {i : N →+ V} (hi : IsIntegralLattice i) {n : ι → N} {ω : ι → ℝ}
    (hpos : ∃ f : V →ₗ[ℝ] ℝ, ∀ j, 0 < f (i (n j)))
    (hind : ∀ m : V →ₗ[ℝ] ℝ, (∀ j, m (i (n j)) ≤ ω j) →
      LinearIndependent ℝ fun j : {j // m (i (n j)) = ω j} => i (n j)) :
    ∃ Φ : Fan i, (∀ κ, κ ∈ Φ.cones ↔ ∃ m : V →ₗ[ℝ] ℝ, (∀ j, m (i (n j)) ≤ ω j) ∧
        κ = PointedCone.hull ℝ ((fun j => i (n j)) '' {j | m (i (n j)) = ω j})) ∧
      (∀ κ ∈ Φ.cones, κ.IsSimplicial) ∧
      Φ.support = PointedCone.hull ℝ (Set.range fun j => i (n j)) := by
  obtain ⟨Φ, hΦ, hsupp⟩ := exists_lowerFaceFan_of_pos (ω := ω) hi hpos
  refine ⟨Φ, hΦ, fun κ hκ => ?_, hsupp⟩
  obtain ⟨m, hm, rfl⟩ := (hΦ κ).1 hκ
  have hrange : (fun j => i (n j)) '' {j | m (i (n j)) = ω j} =
      Set.range fun j : {j // m (i (n j)) = ω j} => i (n j) := Set.image_eq_range _ _
  exact ⟨_, Set.toFinite _, hrange.symm ▸ (hind m hm).linearIndepOn_id, rfl⟩

/-- For integral heights the tight vectors of an admissible form are the tight vectors of an
admissible form with a common integral denominator. -/
theorem exists_integral_admissible {i : N →+ V} (hi : IsIntegralLattice i) {n : ι → N} {w : ι → ℤ}
    {m : V →ₗ[ℝ] ℝ} (hm : ∀ j, m (i (n j)) ≤ w j) :
    ∃ (D : ℕ) (m' : V →ₗ[ℝ] ℝ), 0 < D ∧ (∀ v : N, ∃ k : ℤ, m' (i v) = k) ∧
      (∀ j, m' (i (n j)) ≤ D * w j) ∧ ∀ j, m' (i (n j)) = D * w j ↔ m (i (n j)) = w j := by
  classical
  have := Fintype.ofFinite ι
  let iE : N × ℤ →+ V × ℝ := i.prodMap (Int.castAddHom ℝ)
  have hiE : IsIntegralLattice iE := hi.prod isIntegralLattice_castAddHom
  let g : Option ι → N × ℤ := fun j => j.elim (0, 1) fun j => (n j, w j)
  let σ : PointedCone ℝ (V × ℝ) := PointedCone.hull ℝ (iE '' (Finset.univ.image g : Finset (N × ℤ)))
  let φ : Module.Dual ℝ (V × ℝ) := LinearMap.snd ℝ V ℝ - m.comp (LinearMap.fst ℝ V ℝ)
  have hgσ : ∀ j, iE (g j) ∈ σ := fun j => PointedCone.subset_hull
    ⟨g j, by simp, rfl⟩
  have hφg : ∀ j, φ (iE (g (some j))) = w j - m (i (n j)) := fun j => rfl
  have hφu : φ (iE (g none)) = 1 := by
    change ((1 : ℤ) : ℝ) - m (i 0) = 1
    simp
  have hφ : ∀ q ∈ σ, 0 ≤ φ q := by
    intro q hq
    induction hq using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨_, hy, rfl⟩ := hy
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
      rcases j with _ | j
      · rw [hφu]
        exact zero_le_one
      · rw [hφg]
        exact sub_nonneg.2 (hm j)
    | zero => exact (map_zero φ).ge
    | add y z _ _ hy hz =>
      rw [map_add]
      exact add_nonneg hy hz
    | smul a y _ hy =>
      change 0 ≤ φ (a.1 • y)
      rw [map_smul]
      exact mul_nonneg a.2 hy
  obtain ⟨M, hM, hMφ⟩ := IsLatticeRational.exists_mem_dualSemigroup_inf_ker_eq hiE
    (isLatticeRational_hull_image iE _) (PointedCone.isFaceOf_inf_ker hφ)
  rw [mem_dualSemigroup] at hM
  have hiff : ∀ j, hiE.realCharacter M (iE (g j)) = 0 ↔ φ (iE (g j)) = 0 := fun j => by
    have h := SetLike.ext_iff.1 hMφ (iE (g j))
    exact ⟨fun h0 => (h.1 ⟨hgσ j, h0⟩).2, fun h0 => (h.2 ⟨hgσ j, h0⟩).2⟩
  have hval : ∀ j, hiE.realCharacter M (iE (g j)) = M (g j) := fun j => hiE.realCharacter_apply M _
  have hD : 0 < M (0, 1) := by
    have h0 : (0 : ℝ) ≤ M (g none) := hval none ▸ hM (hgσ none)
    have h1 : (M (g none) : ℝ) ≠ 0 := fun h => by
      have := (hiff none).1 ((hval none).trans h)
      rw [hφu] at this
      exact one_ne_zero this
    exact_mod_cast h0.lt_of_ne' h1
  have hDcast : ((M (0, 1)).toNat : ℝ) = M (0, 1) := by
    exact_mod_cast Int.toNat_of_nonneg hD.le
  let M₁ : N →+ ℤ := -(M.comp (AddMonoidHom.inl N ℤ))
  have hM₁ : ∀ v : N, hi.realCharacter M₁ (i v) = -(M (v, 0) : ℝ) := fun v => by
    rw [hi.realCharacter_apply]
    exact Int.cast_neg _
  have hsplit : ∀ j, hiE.realCharacter M (iE (g (some j))) =
      (M (0, 1)).toNat * w j - hi.realCharacter M₁ (i (n j)) := fun j => by
    have h : M (g (some j)) = M (n j, 0) + w j * M (0, 1) := by
      rw [← smul_eq_mul, ← map_zsmul, ← map_add]
      change M (n j, w j) = _
      simp
    rw [hval, hM₁, hDcast, h]
    push_cast
    ring
  refine ⟨(M (0, 1)).toNat, hi.realCharacter M₁, by omega,
    fun v => ⟨M₁ v, hi.realCharacter_apply _ _⟩, fun j => ?_, fun j => ?_⟩
  · have h := hM (hgσ (some j))
    rw [hsplit] at h
    linarith
  · have h := hiff (some j)
    rw [hsplit, hφg, sub_eq_zero, sub_eq_zero] at h
    exact eq_comm.trans (h.trans eq_comm)

end Lattice

end HodgeAtoms
