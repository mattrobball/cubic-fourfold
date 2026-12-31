module

public import HodgeAtoms.Blueprint.Attr
public import Mathlib.Topology.Algebra.TopologicallyNilpotent
public import Mathlib.Topology.Algebra.Ring.Ideal
public import Mathlib.Topology.Algebra.IsUniformGroup.Basic
public import Mathlib.Topology.UniformSpace.Cauchy
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.Topology.Algebra.Nonarchimedean.Bases

public section

open Filter
open scoped Topology

namespace HodgeAtoms

/-- A decreasing multiplicative filtration of a ring by two-sided ideals with intersection zero is
a basis of neighbourhoods of zero of a Hausdorff ring topology. Each subgroup in which sequences
with increments in the ideals converge is complete, and the elements of the first ideal are
topologically nilpotent. -/
theorem exists_ringUniformity_of_ideal_filtration {R κ : Type*} [Ring R] (A : κ → AddSubgroup R)
    (I : ℕ → Ideal R) [∀ n, (I n).IsTwoSided] (hanti : Antitone I)
    (hmul : ∀ m n, ∀ x ∈ I m, ∀ y ∈ I n, x * y ∈ I (m + n))
    (hinf : ∀ x, (∀ n, x ∈ I n) → x = 0)
    (hcomplete : ∀ i (x : ℕ → R), (∀ n, x n ∈ A i) → (∀ n, x (n + 1) - x n ∈ I n) →
      ∃ y ∈ A i, ∀ n, y - x n ∈ I n) :
    ∃ U : UniformSpace R, IsUniformAddGroup R ∧ IsTopologicalRing R ∧ T2Space R ∧
      (𝓝 (0 : R)).HasBasis (fun _ => True) (fun n => (I n : Set R)) ∧
      (∀ i, IsComplete (A i : Set R)) ∧ ∀ x ∈ I 1, IsTopologicallyNilpotent x := by
  classical
  let B : ℕ → AddSubgroup R := fun n => (I n).toAddSubgroup
  have hB : RingSubgroupsBasis B := by
    refine
      { inter := ?_
        mul := ?_
        leftMul := ?_
        rightMul := ?_ }
    · intro i j
      refine ⟨max i j, ?_⟩
      intro x hx
      have hx' : x ∈ I (max i j) := hx
      exact ⟨hanti (le_max_left i j) hx', hanti (le_max_right i j) hx'⟩
    · intro i
      refine ⟨i, ?_⟩
      rintro z ⟨x, hx, y, hy, rfl⟩
      have hx' : x ∈ I i := hx
      have hy' : y ∈ I i := hy
      change x * y ∈ I i
      exact hanti (Nat.le_add_right i i) (hmul i i x hx' y hy')
    · intro x i
      refine ⟨i, ?_⟩
      intro y hy
      have hy' : y ∈ I i := hy
      change x * y ∈ I i
      exact Ideal.mul_mem_left (I i) x hy'
    · intro x i
      refine ⟨i, ?_⟩
      intro y hy
      have hy' : y ∈ I i := hy
      change y * x ∈ I i
      exact Ideal.mul_mem_right x (I i) hy'
  let T : TopologicalSpace R := hB.topology
  letI hT : TopologicalSpace R := T
  haveI hNR : NonarchimedeanRing R := hB.nonarchimedean
  have hBasis : (@nhds R T 0).HasBasis (fun _ => True) (fun n => (I n : Set R)) := by
    simpa [B] using hB.hasBasis_nhds_zero
  have hBasis_nhds : ∀ y : R,
      (@nhds R T y).HasBasis (fun _ => True) (fun n => {b : R | b - y ∈ (I n : Set R)}) := by
    intro y
    simpa [B] using hB.hasBasis_nhds y
  have hT2 : @T2Space R T := by
    let F : AddGroupFilterBasis R := hB.toRingFilterBasis.toAddGroupFilterBasis
    have hFtop : F.topology = T := rfl
    rw [AddGroupFilterBasis.t2Space_iff_sInter_subset F hFtop]
    intro x hx
    rw [Set.mem_singleton_iff]
    refine hinf x ?_
    intro n
    have hxn : x ∈ B n := hx (B n) (hB.mem_addGroupFilterBasis n)
    change x ∈ I n at hxn
    exact hxn
  let u0 : UniformSpace R := IsTopologicalAddGroup.rightUniformSpace R
  have hcore : T = u0.toCore.toTopologicalSpace := by
    apply TopologicalSpace.ext_nhds
    intro x
    rw [UniformSpace.Core.nhds_toTopologicalSpace u0.toCore x]
    have hu0 : u0.toCore.uniformity =
        Filter.comap (fun p : R × R => p.2 - p.1) (@nhds R T 0) := by
      change u0.uniformity = Filter.comap (fun p : R × R => p.2 - p.1) (@nhds R T 0)
      change @uniformity R (IsTopologicalAddGroup.rightUniformSpace R) = _
      simpa [sub_eq_add_neg] using uniformity_eq_comap_nhds_zero' R
    rw [hu0]
    simpa [Filter.comap_comap, Function.comp_def] using (nhds_translation_sub (G := R) x).symm
  let U : UniformSpace R := UniformSpace.ofCoreEq u0.toCore T hcore
  have hUeq : U = u0 := UniformSpace.ofCoreEq_toCore u0 T hcore
  have hu : @uniformity R U =
      Filter.comap (fun p : R × R => p.2 - p.1) (@nhds R T 0) := by
    rw [hUeq]
    change @uniformity R (IsTopologicalAddGroup.rightUniformSpace R) = _
    simpa [sub_eq_add_neg] using uniformity_eq_comap_nhds_zero' R
  letI hU : UniformSpace R := U
  have hUadd : @IsUniformAddGroup R U _ := by
    rw [hUeq]
    exact isUniformAddGroup_of_addCommGroup
  have hComplete : ∀ i, @IsComplete R U (A i : Set R) := by
    intro i
    let S : Set R := (A i : Set R)
    have hcompS : CompleteSpace S := by
      haveI hcnt0 : (@nhds R T 0).IsCountablyGenerated := hBasis.isCountablyGenerated
      haveI hcnt : (@uniformity R U).IsCountablyGenerated := by
        rw [hu]
        infer_instance
      have hSuni : @uniformity S _ =
          Filter.comap (Prod.map ((↑) : S → R) ((↑) : S → R)) (@uniformity R U) :=
        uniformity_setCoe (α := R) (s := S)
      haveI hcntS : (@uniformity S _).IsCountablyGenerated := by
        rw [hSuni]
        infer_instance
      refine UniformSpace.complete_of_convergent_controlled_sequences
        (fun n => {p : S × S | (p.2 : R) - (p.1 : R) ∈ I n}) ?_ ?_
      · intro n
        let W : Set (R × R) := {p : R × R | p.2 - p.1 ∈ I n}
        have hW : W ∈ @uniformity R U := by
          rw [hu]
          refine Filter.mem_comap.mpr ⟨(I n : Set R), ?_, ?_⟩
          · exact hBasis.mem_iff.mpr ⟨n, trivial, le_rfl⟩
          · intro p hp
            simpa [W] using hp
        rw [hSuni]
        refine Filter.mem_comap.mpr ⟨W, hW, ?_⟩
        intro q hq
        simpa [W, Prod.map] using hq
      · intro u hu_seq
        let x : ℕ → R := fun n => (u n : R)
        have hxmem : ∀ n, x n ∈ A i := fun n => (u n).2
        have hxd : ∀ n, x (n + 1) - x n ∈ I n := by
          intro n
          have h := hu_seq n (n + 1) n (Nat.le_succ n) le_rfl
          have h1 : x n - x (n + 1) ∈ I n := by simpa [x] using h
          have h2 : -((x n) - (x (n + 1))) ∈ I n := (I n).neg_mem h1
          simpa [neg_sub] using h2
        obtain ⟨y, hyA, hyd⟩ := hcomplete i x hxmem hxd
        refine ⟨⟨y, hyA⟩, ?_⟩
        rw [tendsto_subtype_rng]
        have hlim : Filter.Tendsto x atTop (@nhds R T y) := by
          rw [Filter.tendsto_atTop']
          intro s hs
          obtain ⟨n, -, hn⟩ := (hBasis_nhds y).mem_iff.mp hs
          refine ⟨n, ?_⟩
          intro k hk
          have hck := hu_seq n k n hk le_rfl
          have h1 : x n - x k ∈ I n := by simpa [x] using hck
          have h2 : -((x n) - (x k)) ∈ I n := (I n).neg_mem h1
          have h2' : x k - x n ∈ I n := by simpa [neg_sub] using h2
          have h3 : y - x n ∈ I n := hyd n
          have h4 : x k - y ∈ I n := by
            have hsub : (x k - x n) - (y - x n) ∈ I n := (I n).sub_mem h2' h3
            have heq : x k - y = (x k - x n) - (y - x n) := by abel
            rwa [heq]
          exact hn h4
        exact hlim
    have h1 : IsComplete (Set.univ : Set S) := completeSpace_iff_isComplete_univ.mp hcompS
    have h2 : IsComplete (Subtype.val '' (Set.univ : Set S) : Set R) :=
      Subtype.isComplete_iff.mp h1
    have himg : (Subtype.val '' (Set.univ : Set S) : Set R) = (A i : Set R) := by
      ext z
      constructor
      · rintro ⟨w, -, rfl⟩
        exact w.2
      · intro hz
        have hzS : z ∈ S := hz
        exact ⟨⟨z, hzS⟩, trivial, rfl⟩
    rw [← himg]
    exact h2
  have hNil : ∀ x ∈ I 1, IsTopologicallyNilpotent (R := R) x := by
    intro x hx
    rw [IsTopologicallyNilpotent]
    have hpow : ∀ k, 1 ≤ k → x ^ k ∈ I k := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => simpa using hx
      | succ k hk ih =>
          have hstep : x ^ k * x ∈ I (k + 1) :=
            hmul k 1 (x ^ k) ih x hx
          simpa [pow_succ] using hstep
    rw [Filter.tendsto_atTop']
    intro s hs
    obtain ⟨n, -, hn⟩ := hBasis.mem_iff.mp hs
    refine ⟨max 1 n, ?_⟩
    intro k hk
    have hk1 : 1 ≤ k := le_trans (le_max_left 1 n) hk
    have hkn : n ≤ k := le_trans (le_max_right 1 n) hk
    exact hn (hanti hkn (hpow k hk1))
  refine ⟨U, hUadd, ?_, hT2, hBasis, hComplete, hNil⟩
  exact hNR.toIsTopologicalRing

end HodgeAtoms
