module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.dimension_drop_vanishing.projective_homology_bound.finite_triangulation.compact_semialgebraic_triangulation.finite_semialgebraic_realization.finite_triangulation_with_semialgebraic_graph.boundary_matching_semialgebraic_stacks
public import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Geometry.RealAlgebraic.CAD.Existence
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Function
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Image

public section

open Set Topology

namespace HodgeAtoms

private theorem exists_reps_of_constant_eq {n m : ℕ} {h : Fin m → (Fin n → ℝ) → ℝ}
    (ho : ∀ y, Monotone fun i => h i y)
    {C : Set (Fin n → ℝ)} (hne : C.Nonempty)
    (hconst : ∀ i j, ∀ x ∈ C, ∀ y ∈ C, (h i x = h j x ↔ h i y = h j y)) :
    ∃ (k : ℕ) (r : Fin k → Fin m),
      (∀ x ∈ C, StrictMono fun a => h (r a) x) ∧
      ∀ i, ∃ a, ∀ x ∈ C, h i x = h (r a) x := by
  obtain ⟨x0, hx0⟩ := hne
  classical
  set s : Finset ℝ := Finset.univ.image fun i => h i x0 with hsdef
  have hex : ∀ a : Fin s.card, ∃ i, h i x0 = s.orderEmbOfFin rfl a := by
    intro a
    have hmem := Finset.orderEmbOfFin_mem s rfl a
    simp only [hsdef, Finset.mem_image] at hmem
    obtain ⟨i, -, hi⟩ := hmem
    exact ⟨i, hi⟩
  choose r hr using hex
  have hrmo : StrictMono r := by
    intro a b hab
    have hlt : h (r a) x0 < h (r b) x0 := by
      rw [hr a, hr b]
      exact (s.orderEmbOfFin rfl).strictMono hab
    by_contra hle
    have hle : r b ≤ r a := not_lt.mp hle
    have := ho x0 hle
    exact absurd this (not_le.mpr hlt)
  refine ⟨s.card, r, ?_, ?_⟩
  · intro x hx
    intro a b hab
    have habr : r a < r b := hrmo hab
    have hle : h (r a) x ≤ h (r b) x := ho x habr.le
    refine hle.lt_of_ne fun heq => ?_
    have heq0 : h (r a) x0 = h (r b) x0 := (hconst (r a) (r b) x hx x0 hx0).mp heq
    rw [hr a, hr b] at heq0
    exact absurd heq0 (ne_of_lt ((s.orderEmbOfFin rfl).strictMono hab))
  · intro i
    have hmem : h i x0 ∈ s := by
      rw [hsdef, Finset.mem_image]
      exact ⟨i, Finset.mem_univ i, rfl⟩
    have hrange : h i x0 ∈ Set.range (s.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]
      exact hmem
    obtain ⟨a, ha⟩ := hrange
    refine ⟨a, fun x hx => ?_⟩
    have heq0 : h i x0 = h (r a) x0 := by rw [hr a]; exact ha.symm
    exact (hconst i (r a) x hx x0 hx0).mpr heq0

private theorem exists_boundary_limits_of_reps {n m : ℕ} {h : Fin m → (Fin n → ℝ) → ℝ}
    (hc : ∀ i, Continuous (h i))
    (ho : ∀ y, Monotone fun i => h i y)
    {𝒟 : Set (Set (Fin n → ℝ))}
    (hne : ∀ C ∈ 𝒟, C.Nonempty)
    (hconst : ∀ C ∈ 𝒟, ∀ i j, ∀ x ∈ C, ∀ y ∈ C, (h i x = h j x ↔ h i y = h j y)) :
    ∃ (k : Set (Fin n → ℝ) → ℕ) (r : ∀ C, Fin (k C) → Fin m),
      (∀ C ∈ 𝒟, (∀ x ∈ C, StrictMono fun a => h (r C a) x) ∧
        ∀ i, ∃ a, ∀ x ∈ C, h i x = h (r C a) x) ∧
      ∀ C ∈ 𝒟, ∀ B ∈ 𝒟, B ⊆ closure C →
        ∃ σ : Fin (k C) → Fin (k B), Function.Surjective σ ∧
          ∀ i (x : B), Filter.Tendsto (fun y : C => h (r C i) y.val)
            (Filter.comap Subtype.val (𝓝 x.val)) (𝓝 (h (r B (σ i)) x.val)) := by
  have hex : ∀ C : Set (Fin n → ℝ), ∃ (k : ℕ) (r : Fin k → Fin m),
      C ∈ 𝒟 → (∀ x ∈ C, StrictMono fun a => h (r a) x) ∧
        ∀ i, ∃ a, ∀ x ∈ C, h i x = h (r a) x := by
    intro C
    by_cases hC : C ∈ 𝒟
    · obtain ⟨k, r, h1, h2⟩ := exists_reps_of_constant_eq ho (hne C hC) (hconst C hC)
      exact ⟨k, r, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun a => (Nat.not_lt_zero _ a.isLt).elim, fun h => absurd h hC⟩
  choose k r hk using hex
  refine ⟨k, r, hk, ?_⟩
  intro C hC B hB hBC
  have hσex : ∀ i, ∃ a, ∀ x ∈ B, h (r C i) x = h (r B a) x :=
    fun i => (hk B hB).2 (r C i)
  choose σ hσ using hσex
  refine ⟨σ, ?_, ?_⟩
  · intro b
    obtain ⟨i, hi⟩ := (hk C hC).2 (r B b)
    refine ⟨i, ?_⟩
    have hclosed : IsClosed {x | h (r B b) x = h (r C i) x} :=
      isClosed_eq (hc _) (hc _)
    have hsub : C ⊆ {x | h (r B b) x = h (r C i) x} := fun x hx => hi x hx
    have hcl : ∀ x ∈ closure C, h (r B b) x = h (r C i) x :=
      fun x hx => closure_minimal hsub hclosed hx
    obtain ⟨x0, hx0⟩ := hne B hB
    have he : h (r B b) x0 = h (r C i) x0 := hcl x0 (hBC hx0)
    have he2 : h (r C i) x0 = h (r B (σ i)) x0 := hσ i x0 hx0
    have hmono := (hk B hB).1 x0 hx0
    apply hmono.injective
    show h (r B (σ i)) x0 = h (r B b) x0
    exact he2.symm.trans he.symm
  · intro i x
    have hcont : Filter.Tendsto (h (r C i)) (𝓝 x.val) (𝓝 (h (r C i) x.val)) :=
      (hc _).tendsto _
    have hval : Filter.Tendsto (Subtype.val : C → (Fin n → ℝ))
        (Filter.comap Subtype.val (𝓝 x.val)) (𝓝 x.val) :=
      Filter.map_comap_le
    have h1 := hcont.comp hval
    have h2 : Filter.Tendsto (fun y : C => h (r C i) y.val)
        (Filter.comap Subtype.val (𝓝 x.val)) (𝓝 (h (r C i) x.val)) := h1
    rwa [hσ i x.val x.property] at h2

/-- Equality and sample tests on the base suffice to compress ordered heights into
boundary-matching stacks over any adapted frontier CAD, lifting only its base coordinates. -/
@[blueprint "semialgebraic_compress_heights"]
theorem exists_boundary_matching_stacks_of_ordered_heights {n : ℕ}
    (𝓕 : Set (Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (h𝓕 : 𝓕.Finite)
    (hsa : ∀ B ∈ 𝓕, TauCeti.IsSemialgebraic (WithLp.toLp 2 ⁻¹' B))
    (u : (Fin (n + 1) → ℝ) ≃ₗ[ℝ] (Fin (n + 1) → ℝ))
    (m : ℕ) (h : Fin m → (Fin n → ℝ) → ℝ)
    (hc : ∀ i, Continuous (h i))
    (hg : ∀ i, TauCeti.IsSemialgebraic {z : Fin (n + 1) → ℝ | z 0 = h i (Fin.tail z)})
    (ho : ∀ y, Monotone fun i => h i y)
    (hs : ∀ B ∈ 𝓕, ∀ (y : Fin n → ℝ) (r s : ℝ),
        (∀ i, (r < h i y ↔ s < h i y) ∧ (r = h i y ↔ s = h i y)) →
          (Fin.cons r y ∈ u '' (WithLp.toLp 2 ⁻¹' B) ↔
            Fin.cons s y ∈ u '' (WithLp.toLp 2 ⁻¹' B))) :
    ∃ 𝓖 : Set (Set (EuclideanSpace ℝ (Fin n))), 𝓖.Finite ∧
      (∀ A ∈ 𝓖, TauCeti.IsSemialgebraic (WithLp.toLp 2 ⁻¹' A)) ∧
      ∀ (v : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)) (𝒟 : Set (Set (Fin n → ℝ))),
        TauCeti.IsCAD n 𝒟 →
        (∀ C ∈ 𝒟, ∀ B ∈ 𝒟, (B ∩ closure C).Nonempty → B ⊆ closure C) →
        (∀ C ∈ 𝒟, ∀ A ∈ 𝓖,
          C ⊆ v '' (WithLp.toLp 2 ⁻¹' A) ∨ Disjoint C (v '' (WithLp.toLp 2 ⁻¹' A))) →
        ∃ (w : (Fin (n + 1) → ℝ) ≃ₗ[ℝ] (Fin (n + 1) → ℝ))
          (k : Set (Fin n → ℝ) → ℕ) (θ : ∀ C : Set (Fin n → ℝ), Fin (k C) → C → ℝ),
          (∀ z, w z = Fin.cons (z 0) (v (Fin.tail z))) ∧
          BoundaryMatchingSemialgebraicStacks 𝒟 k θ ∧
          ∀ C ∈ 𝒟, ∀ E ∈ TauCeti.stackCells C (θ C), ∀ B ∈ 𝓕,
            E ⊆ (u.trans w) '' (WithLp.toLp 2 ⁻¹' B) ∨
              Disjoint E ((u.trans w) '' (WithLp.toLp 2 ⁻¹' B)) := by
  classical
  have hSB : ∀ B ∈ 𝓕, TauCeti.IsSemialgebraic (u '' (WithLp.toLp 2 ⁻¹' B)) := by
    intro B hB
    have himg := (hsa B hB).image_affineEquiv u.toAffineEquiv
    rwa [LinearEquiv.coe_toAffineEquiv] at himg
  have heqsa : ∀ i j, TauCeti.IsSemialgebraic {y : Fin n → ℝ | h i y = h j y} := by
    intro i j
    have hset : {y : Fin n → ℝ | h i y = h j y} =
        Fin.tail '' ({z : Fin (n + 1) → ℝ | z 0 = h i (Fin.tail z)} ∩
          {z : Fin (n + 1) → ℝ | z 0 = h j (Fin.tail z)}) := by
      ext y
      constructor
      · intro hy
        exact ⟨Fin.cons (h i y) y, ⟨by simp, by exact hy⟩, Fin.tail_cons _ _⟩
      · rintro ⟨z, ⟨hz1, hz2⟩, rfl⟩
        show h i (Fin.tail z) = h j (Fin.tail z)
        rw [← hz1, hz2]
    rw [hset]
    exact ((hg i).inter (hg j)).image_comp Fin.succ
  have hhtsa : ∀ B ∈ 𝓕, ∀ i,
      TauCeti.IsSemialgebraic {y : Fin n → ℝ | Fin.cons (h i y) y ∈ u '' (WithLp.toLp 2 ⁻¹' B)} := by
    intro B hB i
    have hset : {y : Fin n → ℝ | Fin.cons (h i y) y ∈ u '' (WithLp.toLp 2 ⁻¹' B)} =
        Fin.tail '' ({z : Fin (n + 1) → ℝ | z 0 = h i (Fin.tail z)} ∩
          u '' (WithLp.toLp 2 ⁻¹' B)) := by
      ext y
      constructor
      · intro hy
        exact ⟨Fin.cons (h i y) y, ⟨by simp, hy⟩, Fin.tail_cons _ _⟩
      · rintro ⟨z, ⟨hz, hzB⟩, rfl⟩
        have hcons : Fin.cons (h i (Fin.tail z)) (Fin.tail z) = z := by
          rw [← hz]; exact Fin.cons_self_tail z
        show Fin.cons (h i (Fin.tail z)) (Fin.tail z) ∈ u '' (WithLp.toLp 2 ⁻¹' B)
        rwa [hcons]
    rw [hset]
    exact ((hg i).inter (hSB B hB)).image_comp Fin.succ
  have hshiftsa : ∀ B ∈ 𝓕, ∀ i, ∀ c : ℝ,
      TauCeti.IsSemialgebraic {y : Fin n → ℝ | Fin.cons (h i y + c) y ∈ u '' (WithLp.toLp 2 ⁻¹' B)} := by
    intro B hB i c
    have hfun : (fun z (a : Fin (n + 1)) =>
          MvPolynomial.eval z ((Fin.cons (MvPolynomial.X 0 + MvPolynomial.C c)
            fun j => MvPolynomial.X j.succ : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℝ) a)) =
        fun z => Fin.cons (z 0 + c) (Fin.tail z) := by
      funext z a
      induction a using Fin.cases with
      | zero => simp
      | succ j => simp [Fin.tail]
    have himg := (hg i).image_eval (Fin.cons (MvPolynomial.X 0 + MvPolynomial.C c)
      fun j => MvPolynomial.X j.succ : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℝ)
    rw [hfun] at himg
    have hset : {y : Fin n → ℝ | Fin.cons (h i y + c) y ∈ u '' (WithLp.toLp 2 ⁻¹' B)} =
        Fin.tail '' ((fun z => Fin.cons (z 0 + c) (Fin.tail z)) ''
          {z : Fin (n + 1) → ℝ | z 0 = h i (Fin.tail z)} ∩ u '' (WithLp.toLp 2 ⁻¹' B)) := by
      ext y
      constructor
      · intro hy
        refine ⟨Fin.cons (h i y + c) y, ⟨?_, hy⟩, Fin.tail_cons _ _⟩
        exact ⟨Fin.cons (h i y) y, by simp, by simp⟩
      · rintro ⟨z, ⟨⟨p, hp, rfl⟩, hzB⟩, rfl⟩
        simp only [Fin.tail_cons, Fin.cons_zero] at hzB ⊢
        rwa [hp] at hzB
    rw [hset]
    exact (himg.inter (hSB B hB)).image_comp Fin.succ
  have hmidfun : (fun q (a : Fin (n + 1)) =>
        MvPolynomial.eval q ((Fin.cons ((MvPolynomial.X (0 : Fin (n + 2)) + MvPolynomial.X (1 : Fin (n + 2))) *
            MvPolynomial.C (1 / 2 : ℝ))
          fun j => MvPolynomial.X j.succ.succ :
          Fin (n + 1) → MvPolynomial (Fin (n + 2)) ℝ) a)) =
      fun q => Fin.cons ((q 0 + q 1) / 2) (Fin.tail (Fin.tail q)) := by
    funext q a
    induction a using Fin.cases with
    | zero => simp; ring
    | succ j => simp [Fin.tail]
  have hf0fun : (fun q : Fin (n + 2) → ℝ => q ∘ Fin.cons (0 : Fin (n + 2))
        fun j => Fin.succ (Fin.succ j)) =
      fun q => Fin.cons (q 0) (Fin.tail (Fin.tail q)) := by
    funext q a
    induction a using Fin.cases with
    | zero => simp
    | succ j => simp [Fin.tail]
  have hf1fun : (fun q : Fin (n + 2) → ℝ => q ∘ Fin.cons (1 : Fin (n + 2))
        fun j => Fin.succ (Fin.succ j)) =
      fun q => Fin.cons (q 1) (Fin.tail (Fin.tail q)) := by
    funext q a
    induction a using Fin.cases with
    | zero => simp
    | succ j => simp [Fin.tail]
  have hmidset : ∀ (S : Set (Fin (n + 1) → ℝ)) (i j : Fin m),
      {y : Fin n → ℝ | Fin.cons ((h i y + h j y) / 2) y ∈ S} =
        (fun q : Fin (n + 2) → ℝ => q ∘ fun a => Fin.succ (Fin.succ a)) ''
          (((fun q : Fin (n + 2) → ℝ => q ∘ Fin.cons (0 : Fin (n + 2))
              fun a => Fin.succ (Fin.succ a)) ⁻¹'
            {z : Fin (n + 1) → ℝ | z 0 = h i (Fin.tail z)}) ∩
            ((fun q : Fin (n + 2) → ℝ => q ∘ Fin.cons (1 : Fin (n + 2))
              fun a => Fin.succ (Fin.succ a)) ⁻¹'
            {z : Fin (n + 1) → ℝ | z 0 = h j (Fin.tail z)}) ∩
            (fun q (a : Fin (n + 1)) =>
              MvPolynomial.eval q ((Fin.cons ((MvPolynomial.X (0 : Fin (n + 2)) + MvPolynomial.X (1 : Fin (n + 2))) *
            MvPolynomial.C (1 / 2 : ℝ))
                fun a => MvPolynomial.X a.succ.succ :
                Fin (n + 1) → MvPolynomial (Fin (n + 2)) ℝ) a)) ⁻¹' S) := by
    intro S i j
    ext y
    constructor
    · intro hy
      refine ⟨Fin.cons (h i y) (Fin.cons (h j y) y), ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · rw [hf0fun]; simp
      · rw [hf1fun]; simp
      · rw [hmidfun]; simpa using hy
      · funext a; simp [Fin.tail]
    · rintro ⟨q, ⟨⟨hq0, hq1⟩, hq2⟩, rfl⟩
      rw [hf0fun] at hq0
      rw [hf1fun] at hq1
      rw [hmidfun] at hq2
      have hq0' : q 0 = h i (Fin.tail (Fin.tail q)) := hq0
      have hq1' : q 1 = h j (Fin.tail (Fin.tail q)) := hq1
      have hq2' : Fin.cons ((q 0 + q 1) / 2) (Fin.tail (Fin.tail q)) ∈ S := hq2
      rw [hq0', hq1'] at hq2'
      exact hq2'
  have hmidssa : ∀ B ∈ 𝓕, ∀ i j,
      TauCeti.IsSemialgebraic {y : Fin n → ℝ |
        Fin.cons ((h i y + h j y) / 2) y ∈ u '' (WithLp.toLp 2 ⁻¹' B)} := by
    intro B hB i j
    rw [hmidset]
    exact ((((hg i).preimage_comp _).inter ((hg j).preimage_comp _)).inter
      ((hSB B hB).preimage_eval _)).image_comp _
  have hzerosa : ∀ B ∈ 𝓕,
      TauCeti.IsSemialgebraic {y : Fin n → ℝ | Fin.cons 0 y ∈ u '' (WithLp.toLp 2 ⁻¹' B)} :=
    fun B hB => (hSB B hB).preimage_cons_left 0
  set 𝒯 : Set (Set (Fin n → ℝ)) :=
    (Set.range fun p : Fin m × Fin m => {y : Fin n → ℝ | h p.1 y = h p.2 y}) ∪
    (⋃ B ∈ 𝓕, Set.range fun i => {y : Fin n → ℝ |
      Fin.cons (h i y) y ∈ u '' (WithLp.toLp 2 ⁻¹' B)}) ∪
    (⋃ B ∈ 𝓕, Set.range fun i => {y : Fin n → ℝ |
      Fin.cons (h i y + (-1)) y ∈ u '' (WithLp.toLp 2 ⁻¹' B)}) ∪
    (⋃ B ∈ 𝓕, Set.range fun i => {y : Fin n → ℝ |
      Fin.cons (h i y + 1) y ∈ u '' (WithLp.toLp 2 ⁻¹' B)}) ∪
    (⋃ B ∈ 𝓕, ⋃ i, ⋃ j, Singleton.singleton ({y : Fin n → ℝ |
      Fin.cons ((h i y + h j y) / 2) y ∈ u '' (WithLp.toLp 2 ⁻¹' B)} : Set (Fin n → ℝ))) ∪
    (⋃ B ∈ 𝓕, Singleton.singleton ({y : Fin n → ℝ |
      Fin.cons 0 y ∈ u '' (WithLp.toLp 2 ⁻¹' B)} : Set (Fin n → ℝ))) with h𝒯def
  have h𝒯fin : 𝒯.Finite := by
    rw [h𝒯def]
    exact (((((Set.finite_range _).union
      (h𝓕.biUnion fun B _ => Set.finite_range _)).union
      (h𝓕.biUnion fun B _ => Set.finite_range _)).union
      (h𝓕.biUnion fun B _ => Set.finite_range _)).union
      (h𝓕.biUnion fun B _ => Set.finite_iUnion fun i =>
        Set.finite_iUnion fun j => Set.finite_singleton _)).union
      (h𝓕.biUnion fun B _ => Set.finite_singleton _)
  have h𝒯sa : ∀ T ∈ 𝒯, TauCeti.IsSemialgebraic T := by
    intro T hT
    rw [h𝒯def] at hT
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_range, Set.mem_singleton_iff,
      exists_prop] at hT
    rcases hT with (((((h1 | h2) | h3) | h4) | h5) | h6)
    · obtain ⟨⟨i, j⟩, rfl⟩ := h1; exact heqsa i j
    · obtain ⟨B, hB, i, rfl⟩ := h2; exact hhtsa B hB i
    · obtain ⟨B, hB, i, rfl⟩ := h3; exact hshiftsa B hB i (-1)
    · obtain ⟨B, hB, i, rfl⟩ := h4; exact hshiftsa B hB i 1
    · obtain ⟨B, hB, i, j, rfl⟩ := h5; exact hmidssa B hB i j
    · obtain ⟨B, hB, rfl⟩ := h6; exact hzerosa B hB
  have heq_mem : ∀ i j, {y : Fin n → ℝ | h i y = h j y} ∈ 𝒯 := by
    intro i j
    rw [h𝒯def]
    exact Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_left _
      (Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_range_self (i, j))))))
  have hgt_mem : ∀ B ∈ 𝓕, ∀ i,
      {y : Fin n → ℝ | Fin.cons (h i y) y ∈ u '' (WithLp.toLp 2 ⁻¹' B)} ∈ 𝒯 := by
    intro B hB i
    rw [h𝒯def]
    exact Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_left _
      (Set.mem_union_left _ (Set.mem_union_right _ (Set.mem_biUnion hB (Set.mem_range_self i))))))
  have hbelow_mem : ∀ B ∈ 𝓕, ∀ i,
      {y : Fin n → ℝ | Fin.cons (h i y + (-1)) y ∈ u '' (WithLp.toLp 2 ⁻¹' B)} ∈ 𝒯 := by
    intro B hB i
    rw [h𝒯def]
    exact Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_left _
      (Set.mem_union_right _ (Set.mem_biUnion hB (Set.mem_range_self i)))))
  have habove_mem : ∀ B ∈ 𝓕, ∀ i,
      {y : Fin n → ℝ | Fin.cons (h i y + 1) y ∈ u '' (WithLp.toLp 2 ⁻¹' B)} ∈ 𝒯 := by
    intro B hB i
    rw [h𝒯def]
    exact Set.mem_union_left _ (Set.mem_union_left _
      (Set.mem_union_right _ (Set.mem_biUnion hB (Set.mem_range_self i))))
  have hmid_mem : ∀ B ∈ 𝓕, ∀ i j,
      {y : Fin n → ℝ | Fin.cons ((h i y + h j y) / 2) y ∈ u '' (WithLp.toLp 2 ⁻¹' B)} ∈ 𝒯 := by
    intro B hB i j
    rw [h𝒯def]
    exact Set.mem_union_left _ (Set.mem_union_right _
      (Set.mem_biUnion hB (Set.mem_iUnion_of_mem i
        (Set.mem_iUnion_of_mem j rfl))))
  have hzero_mem : ∀ B ∈ 𝓕,
      {y : Fin n → ℝ | Fin.cons 0 y ∈ u '' (WithLp.toLp 2 ⁻¹' B)} ∈ 𝒯 := by
    intro B hB
    rw [h𝒯def]
    exact Set.mem_union_right _ (Set.mem_biUnion hB rfl)
  refine ⟨(fun T => WithLp.toLp 2 '' T) '' 𝒯, h𝒯fin.image _, ?_, ?_⟩
  · intro A hA
    obtain ⟨T, hT, rfl⟩ := hA
    show TauCeti.IsSemialgebraic (WithLp.toLp 2 ⁻¹' (WithLp.toLp 2 '' T))
    rw [Set.preimage_image_eq T (WithLp.toLp_injective 2)]
    exact h𝒯sa T hT
  · intro v 𝒟 hCAD hfront hadapt
    have hneCell : ∀ C ∈ 𝒟, C.Nonempty :=
      fun C hC => (hCAD.isConnected hC).nonempty
    have hadaptT : ∀ C ∈ 𝒟, ∀ T ∈ 𝒯,
        (∀ x ∈ C, v.symm x ∈ T) ∨ (∀ x ∈ C, v.symm x ∉ T) := by
      intro C hC T hT
      have hA : (fun T => WithLp.toLp 2 '' T) T ∈ (fun T => WithLp.toLp 2 '' T) '' 𝒯 :=
        ⟨T, hT, rfl⟩
      rcases hadapt C hC _ hA with hsub | hdis
      · left
        intro x hx
        have hx2 : x ∈ v '' T := by
          have hx3 := hsub hx
          rwa [Set.preimage_image_eq T (WithLp.toLp_injective 2)] at hx3
        obtain ⟨t, ht, hvt⟩ := hx2
        have hts : v.symm x = t := by
          rw [← hvt]; exact LinearEquiv.symm_apply_apply v t
        rw [hts]; exact ht
      · right
        intro x hx htT
        have hx2 : x ∈ v '' T := ⟨v.symm x, htT, LinearEquiv.apply_symm_apply v x⟩
        have hx3 : x ∈ v '' (WithLp.toLp 2 ⁻¹' ((fun T => WithLp.toLp 2 '' T) T)) := by
          show x ∈ v '' (WithLp.toLp 2 ⁻¹' (WithLp.toLp 2 '' T))
          rwa [Set.preimage_image_eq T (WithLp.toLp_injective 2)]
        exact Set.disjoint_left.mp hdis hx hx3
    have hconstT : ∀ C ∈ 𝒟, ∀ T ∈ 𝒯, ∀ x ∈ C, ∀ y ∈ C,
        ((v.symm x ∈ T) ↔ (v.symm y ∈ T)) := by
      intro C hC T hT x hx y hy
      rcases hadaptT C hC T hT with hcase | hcase
      · exact ⟨fun _ => hcase y hy, fun _ => hcase x hx⟩
      · exact ⟨fun hxy => absurd hxy (hcase x hx), fun hyx => absurd hyx (hcase y hy)⟩
    have heqconst : ∀ C ∈ 𝒟, ∀ i j, ∀ x ∈ C, ∀ y ∈ C,
        (h i (v.symm x) = h j (v.symm x) ↔ h i (v.symm y) = h j (v.symm y)) :=
      fun C hC i j x hx y hy => hconstT C hC _ (heq_mem i j) x hx y hy
    obtain ⟨k, r, hk, hl⟩ := exists_boundary_limits_of_reps
      (fun i => (hc i).comp (LinearMap.continuous_of_finiteDimensional v.symm.toLinearMap)) (fun y => ho (v.symm y)) hneCell heqconst
    let w : (Fin (n + 1) → ℝ) ≃ₗ[ℝ] (Fin (n + 1) → ℝ) := {
      toFun := fun z => Fin.cons (z 0) (v (Fin.tail z))
      invFun := fun z => Fin.cons (z 0) (v.symm (Fin.tail z))
      map_add' := by
        intro a b
        funext i
        induction i using Fin.cases with
        | zero => simp
        | succ j =>
          show v (Fin.tail (a + b)) j = v (Fin.tail a) j + v (Fin.tail b) j
          rw [show Fin.tail (a + b) = Fin.tail a + Fin.tail b from rfl, map_add]
          rfl
      map_smul' := by
        intro c a
        funext i
        induction i using Fin.cases with
        | zero => simp
        | succ j =>
          show v (Fin.tail (c • a)) j = c • v (Fin.tail a) j
          rw [show Fin.tail (c • a) = c • Fin.tail a from rfl, map_smul]
          rfl
      left_inv := by
        intro z
        show Fin.cons (z 0) (v.symm (v (Fin.tail z))) = z
        rw [LinearEquiv.symm_apply_apply]
        exact Fin.cons_self_tail z
      right_inv := by
        intro z
        show Fin.cons (z 0) (v (v.symm (Fin.tail z))) = z
        rw [LinearEquiv.apply_symm_apply]
        exact Fin.cons_self_tail z }
    have hw_apply : ∀ z, w z = Fin.cons (z 0) (v (Fin.tail z)) := fun z => rfl
    have hw_symm_apply : ∀ z, w.symm z = Fin.cons (z 0) (v.symm (Fin.tail z)) :=
      fun z => rfl
    have hG' : ∀ i, TauCeti.IsSemialgebraic
        {z : Fin (n + 1) → ℝ | z 0 = h i (v.symm (Fin.tail z))} := by
      intro i
      have himg := (hg i).image_affineEquiv w.toAffineEquiv
      rw [LinearEquiv.coe_toAffineEquiv] at himg
      have hset : (⇑w '' {z : Fin (n + 1) → ℝ | z 0 = h i (Fin.tail z)}) =
          {z : Fin (n + 1) → ℝ | z 0 = h i (v.symm (Fin.tail z))} := by
        ext z
        constructor
        · rintro ⟨p, hp, rfl⟩
          show (w p) 0 = h i (v.symm (Fin.tail (w p)))
          rw [hw_apply p]
          simp only [Fin.cons_zero, Fin.tail_cons, LinearEquiv.symm_apply_apply]
          exact hp
        · intro hz
          refine ⟨w.symm z, ?_, LinearEquiv.apply_symm_apply w z⟩
          show (w.symm z) 0 = h i (Fin.tail (w.symm z))
          rw [hw_symm_apply z]
          simp only [Fin.cons_zero, Fin.tail_cons]
          exact hz
      rwa [hset] at himg
    have hL : ∀ i, TauCeti.IsSemialgebraic
        {z : Fin (n + 1) → ℝ | z 0 < h i (v.symm (Fin.tail z))} := by
      intro i
      have hevfun : (fun q (a : Fin (n + 1)) =>
            MvPolynomial.eval q ((Fin.cons (MvPolynomial.X 0)
              fun j => MvPolynomial.X j.succ.succ :
              Fin (n + 1) → MvPolynomial (Fin (n + 2)) ℝ) a)) =
          fun q => Fin.cons (q 0) (Fin.tail (Fin.tail q)) := by
        funext q a
        induction a using Fin.cases with
        | zero => simp
        | succ j => simp [Fin.tail]
      have hltset : TauCeti.IsSemialgebraic {q : Fin (n + 2) → ℝ | q 0 < q 1} := by
        have hlt := TauCeti.isSemialgebraic_eval_lt
          (MvPolynomial.X (0 : Fin (n + 2)) : MvPolynomial (Fin (n + 2)) ℝ)
          (MvPolynomial.X (1 : Fin (n + 2)) : MvPolynomial (Fin (n + 2)) ℝ)
        simpa using hlt
      have himg := (((hG' i).preimage_comp (Fin.cons (1 : Fin (n + 2))
          fun j => Fin.succ (Fin.succ j))).inter hltset).image_eval
        (Fin.cons (MvPolynomial.X 0) fun j => MvPolynomial.X j.succ.succ :
          Fin (n + 1) → MvPolynomial (Fin (n + 2)) ℝ)
      rw [hevfun] at himg
      have hset : {z : Fin (n + 1) → ℝ | z 0 < h i (v.symm (Fin.tail z))} =
          (fun q => Fin.cons (q 0) (Fin.tail (Fin.tail q))) ''
            (((fun q : Fin (n + 2) → ℝ => q ∘ Fin.cons (1 : Fin (n + 2))
              fun j => Fin.succ (Fin.succ j)) ⁻¹'
            {z : Fin (n + 1) → ℝ | z 0 = h i (v.symm (Fin.tail z))}) ∩
            {q : Fin (n + 2) → ℝ | q 0 < q 1}) := by
        ext z
        constructor
        · intro hz
          refine ⟨Fin.cons (z 0) (Fin.cons (h i (v.symm (Fin.tail z))) (Fin.tail z)),
            ⟨?_, ?_⟩, ?_⟩
          · rw [hf1fun]; simp
          · exact hz
          · simp [Fin.tail_cons, Fin.cons_self_tail]
        · rintro ⟨q, ⟨hq1, hq2⟩, rfl⟩
          rw [hf1fun] at hq1
          have hq1' : q 1 = h i (v.symm (Fin.tail (Fin.tail q))) := hq1
          show (Fin.cons (q 0) (Fin.tail (Fin.tail q))) 0 <
            h i (v.symm (Fin.tail (Fin.cons (q 0) (Fin.tail (Fin.tail q)))))
          simp only [Fin.cons_zero, Fin.tail_cons]
          rw [← hq1']
          exact hq2
      rw [hset]; exact himg
    have hU : ∀ i, TauCeti.IsSemialgebraic
        {z : Fin (n + 1) → ℝ | h i (v.symm (Fin.tail z)) < z 0} := by
      intro i
      have hevfun : (fun q (a : Fin (n + 1)) =>
            MvPolynomial.eval q ((Fin.cons (MvPolynomial.X 0)
              fun j => MvPolynomial.X j.succ.succ :
              Fin (n + 1) → MvPolynomial (Fin (n + 2)) ℝ) a)) =
          fun q => Fin.cons (q 0) (Fin.tail (Fin.tail q)) := by
        funext q a
        induction a using Fin.cases with
        | zero => simp
        | succ j => simp [Fin.tail]
      have hltset : TauCeti.IsSemialgebraic {q : Fin (n + 2) → ℝ | q 1 < q 0} := by
        have hlt := TauCeti.isSemialgebraic_eval_lt
          (MvPolynomial.X (1 : Fin (n + 2)) : MvPolynomial (Fin (n + 2)) ℝ)
          (MvPolynomial.X (0 : Fin (n + 2)) : MvPolynomial (Fin (n + 2)) ℝ)
        simpa using hlt
      have himg := (((hG' i).preimage_comp (Fin.cons (1 : Fin (n + 2))
          fun j => Fin.succ (Fin.succ j))).inter hltset).image_eval
        (Fin.cons (MvPolynomial.X 0) fun j => MvPolynomial.X j.succ.succ :
          Fin (n + 1) → MvPolynomial (Fin (n + 2)) ℝ)
      rw [hevfun] at himg
      have hset : {z : Fin (n + 1) → ℝ | h i (v.symm (Fin.tail z)) < z 0} =
          (fun q => Fin.cons (q 0) (Fin.tail (Fin.tail q))) ''
            (((fun q : Fin (n + 2) → ℝ => q ∘ Fin.cons (1 : Fin (n + 2))
              fun j => Fin.succ (Fin.succ j)) ⁻¹'
            {z : Fin (n + 1) → ℝ | z 0 = h i (v.symm (Fin.tail z))}) ∩
            {q : Fin (n + 2) → ℝ | q 1 < q 0}) := by
        ext z
        constructor
        · intro hz
          refine ⟨Fin.cons (z 0) (Fin.cons (h i (v.symm (Fin.tail z))) (Fin.tail z)),
            ⟨?_, ?_⟩, ?_⟩
          · rw [hf1fun]; simp
          · exact hz
          · simp [Fin.tail_cons, Fin.cons_self_tail]
        · rintro ⟨q, ⟨hq1, hq2⟩, rfl⟩
          rw [hf1fun] at hq1
          have hq1' : q 1 = h i (v.symm (Fin.tail (Fin.tail q))) := hq1
          show h i (v.symm (Fin.tail (Fin.cons (q 0) (Fin.tail (Fin.tail q))))) <
            (Fin.cons (q 0) (Fin.tail (Fin.tail q))) 0
          simp only [Fin.cons_zero, Fin.tail_cons]
          rw [← hq1']
          exact hq2
      rw [hset]; exact himg
    have hstack : ∀ C ∈ 𝒟, TauCeti.IsSemialgebraicStack C
        (fun a (y : C) => h (r C a) (v.symm y.val)) := by
      intro C hC
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro a
        exact ((hc (r C a)).comp (LinearMap.continuous_of_finiteDimensional v.symm.toLinearMap)).comp continuous_subtype_val
      · intro x a b hab
        exact (hk C hC).1 x.val x.property hab
      · intro a
        have hset : TauCeti.cylinder C '' TauCeti.sectionSet
              (fun a (y : C) => h (r C a) (v.symm y.val)) a =
            (Fin.tail ⁻¹' C) ∩
              {z : Fin (n + 1) → ℝ | z 0 = h (r C a) (v.symm (Fin.tail z))} := by
          ext z
          rw [TauCeti.mem_image_cylinder]
          constructor
          · rintro ⟨hzC, hmem⟩
            rw [TauCeti.sectionSet_eq_range] at hmem
            obtain ⟨y, hy⟩ := hmem
            have hy1 : y = ⟨Fin.tail z, hzC⟩ := congrArg Prod.fst hy
            have hy2 := congrArg Prod.snd hy
            rw [hy1] at hy2
            refine ⟨hzC, ?_⟩
            show z 0 = h (r C a) (v.symm (Fin.tail z))
            exact hy2.symm
          · intro hz
            obtain ⟨hzC, hz0⟩ := hz
            refine ⟨hzC, ?_⟩
            rw [TauCeti.sectionSet_eq_range]
            exact ⟨⟨Fin.tail z, hzC⟩, Prod.ext rfl hz0.symm⟩
        rw [hset]
        exact ((hCAD.isSemialgebraic hC).preimage_tail).inter (hG' _)
      · intro j
        have hset : TauCeti.cylinder C '' TauCeti.sectorSet
              (fun a (y : C) => h (r C a) (v.symm y.val)) j =
            (Fin.tail ⁻¹' C) ∩ ⋂ a, (if a.castSucc < j then
              {z : Fin (n + 1) → ℝ | h (r C a) (v.symm (Fin.tail z)) < z 0}
            else {z : Fin (n + 1) → ℝ | z 0 < h (r C a) (v.symm (Fin.tail z))}) := by
          ext z
          rw [TauCeti.mem_image_cylinder]
          constructor
          · rintro ⟨hzC, hmem⟩
            rw [TauCeti.mem_sectorSet] at hmem
            refine ⟨hzC, ?_⟩
            rw [Set.mem_iInter]
            intro a
            by_cases ha : a.castSucc < j
            · rw [if_pos ha]
              exact hmem.1 a ha
            · rw [if_neg ha]
              exact hmem.2 a (le_of_not_gt ha)
          · intro hz
            obtain ⟨hzC, hzcond⟩ := hz
            refine ⟨hzC, ?_⟩
            rw [TauCeti.mem_sectorSet]
            constructor
            · intro a ha
              have hmem := Set.mem_iInter.mp hzcond a
              rw [if_pos ha] at hmem
              exact hmem
            · intro a ha
              have hmem := Set.mem_iInter.mp hzcond a
              rw [if_neg (not_lt.mpr ha)] at hmem
              exact hmem
        rw [hset]
        refine ((hCAD.isSemialgebraic hC).preimage_tail).inter ?_
        apply TauCeti.IsSemialgebraic.iInter
        intro a
        split_ifs with ha
        · exact hU _
        · exact hL _
    refine ⟨w, k, fun C a y => h (r C a) (v.symm y.val), fun z => hw_apply z,
      ⟨hCAD, hstack, hfront, fun C hC B hB hBC => hl C hC B hB hBC⟩, ?_⟩
    intro C hC E hE B hB
    have hmem_iff : ∀ z : Fin (n + 1) → ℝ,
        (z ∈ (u.trans w) '' (WithLp.toLp 2 ⁻¹' B)) ↔
          Fin.cons (z 0) (v.symm (Fin.tail z)) ∈ u '' (WithLp.toLp 2 ⁻¹' B) := by
      intro z
      constructor
      · rintro ⟨p, hp, rfl⟩
        refine ⟨p, hp, ?_⟩
        show u p = Fin.cons (((u.trans w) p) 0) (v.symm (Fin.tail ((u.trans w) p)))
        rw [show (u.trans w) p = w (u p) from rfl, hw_apply]
        simp [Fin.tail_cons, Fin.cons_self_tail]
      · intro hz
        obtain ⟨p, hp, hp_eq⟩ := hz
        refine ⟨p, hp, ?_⟩
        show (u.trans w) p = z
        have h1 : w (u p) = z := by
          rw [hp_eq, hw_apply]
          simp [Fin.tail_cons, Fin.cons_self_tail]
        exact h1
    have hfinish : ∀ (T : Set (Fin n → ℝ)) (hT : T ∈ 𝒯) (s : (Fin n → ℝ) → ℝ),
        (∀ y, (y ∈ T ↔ Fin.cons (s y) y ∈ u '' (WithLp.toLp 2 ⁻¹' B))) →
        (∀ z ∈ E, Fin.tail z ∈ C) →
        (∀ z ∈ E, ∀ i, (z 0 < h i (v.symm (Fin.tail z)) ↔
            s (v.symm (Fin.tail z)) < h i (v.symm (Fin.tail z))) ∧
          (z 0 = h i (v.symm (Fin.tail z)) ↔
            s (v.symm (Fin.tail z)) = h i (v.symm (Fin.tail z)))) →
        E ⊆ (u.trans w) '' (WithLp.toLp 2 ⁻¹' B) ∨
          Disjoint E ((u.trans w) '' (WithLp.toLp 2 ⁻¹' B)) := by
      intro T hT s hs_eq htail hcomp
      rcases hadaptT C hC T hT with hcase | hcase
      · left
        intro z hzE
        rw [hmem_iff]
        exact (hs B hB (v.symm (Fin.tail z)) (z 0) (s (v.symm (Fin.tail z)))
          (hcomp z hzE)).mpr ((hs_eq _).mp (hcase (Fin.tail z) (htail z hzE)))
      · right
        rw [Set.disjoint_left]
        intro z hzE hzT
        exact hcase (Fin.tail z) (htail z hzE)
          ((hs_eq _).mpr ((hs B hB (v.symm (Fin.tail z)) (z 0) (s (v.symm (Fin.tail z)))
            (hcomp z hzE)).mp ((hmem_iff z).mp hzT)))
    rcases TauCeti.mem_stackCells.mp hE with ⟨a, rfl⟩ | ⟨j, rfl⟩
    · refine hfinish _ (hgt_mem B hB (r C a)) (fun y => h (r C a) y) (fun y => Iff.rfl) ?_ ?_
      · intro z hzE
        obtain ⟨hzC, -⟩ := TauCeti.mem_image_cylinder.mp hzE
        exact hzC
      · intro z hzE i
        obtain ⟨hzC, hmem⟩ := TauCeti.mem_image_cylinder.mp hzE
        rw [TauCeti.sectionSet_eq_range] at hmem
        obtain ⟨y, hy⟩ := hmem
        have hy1 : y = ⟨Fin.tail z, hzC⟩ := congrArg Prod.fst hy
        have hy2 := congrArg Prod.snd hy
        rw [hy1] at hy2
        have ht : z 0 = h (r C a) (v.symm (Fin.tail z)) := hy2.symm
        constructor <;> rw [ht]
    · have htailE : ∀ z ∈ TauCeti.cylinder C '' TauCeti.sectorSet
          (fun a (y : C) => h (r C a) (v.symm y.val)) j, Fin.tail z ∈ C := by
        intro z hzE
        obtain ⟨hzC, -⟩ := TauCeti.mem_image_cylinder.mp hzE
        exact hzC
      have hsecnd : ∀ z ∈ TauCeti.cylinder C '' TauCeti.sectorSet
            (fun a (y : C) => h (r C a) (v.symm y.val)) j, ∀ a,
          (a.castSucc < j → h (r C a) (v.symm (Fin.tail z)) < z 0) ∧
            (j ≤ a.castSucc → z 0 < h (r C a) (v.symm (Fin.tail z))) := by
        intro z hzE a
        obtain ⟨hzC, hmem⟩ := TauCeti.mem_image_cylinder.mp hzE
        rw [TauCeti.mem_sectorSet] at hmem
        exact ⟨fun ha => hmem.1 a ha, fun ha => hmem.2 a ha⟩
      have hcovC := (hk C hC).2
      have hmonoC : ∀ x ∈ C, StrictMono fun a => h (r C a) (v.symm x) := (hk C hC).1
      by_cases hj0 : j.val = 0
      · by_cases hk0 : k C = 0
        · refine hfinish _ (hzero_mem B hB) (fun _ => 0) (fun y => Iff.rfl) htailE ?_
          intro z hzE i
          obtain ⟨a, -⟩ := hcovC i
          exact absurd a.isLt (by omega)
        · have hkpos : 0 < k C := Nat.pos_of_ne_zero hk0
          refine hfinish _ (hbelow_mem B hB (r C ⟨0, hkpos⟩))
            (fun y => h (r C ⟨0, hkpos⟩) y + (-1)) (fun y => Iff.rfl) htailE ?_
          intro z hzE i
          obtain ⟨hzC, -⟩ := TauCeti.mem_image_cylinder.mp hzE
          obtain ⟨ai, hai⟩ := hcovC i
          have hi_eq : h i (v.symm (Fin.tail z)) =
              h (r C ai) (v.symm (Fin.tail z)) := hai _ hzC
          have hmono := hmonoC _ hzC
          have ht_lt : z 0 < h (r C ⟨0, hkpos⟩) (v.symm (Fin.tail z)) :=
            (hsecnd z hzE _).2 (by show j.val ≤ 0; omega)
          have hle : h (r C ⟨0, hkpos⟩) (v.symm (Fin.tail z)) ≤
              h (r C ai) (v.symm (Fin.tail z)) :=
            hmono.monotone (by show (0 : ℕ) ≤ ai.val; omega)
          have ht_i : z 0 < h i (v.symm (Fin.tail z)) := by
            rw [hi_eq]; exact ht_lt.trans_le hle
          have hs_i : h (r C ⟨0, hkpos⟩) (v.symm (Fin.tail z)) + (-1) <
              h i (v.symm (Fin.tail z)) := by
            rw [hi_eq]
            exact (by linarith : h (r C ⟨0, hkpos⟩) (v.symm (Fin.tail z)) + (-1) <
              h (r C ⟨0, hkpos⟩) (v.symm (Fin.tail z))).trans_le hle
          exact ⟨⟨fun _ => hs_i, fun _ => ht_i⟩,
            iff_of_false (ne_of_lt ht_i) (ne_of_lt hs_i)⟩
      · by_cases hjtop : j.val = k C
        · have hkpos : 0 < k C := by omega
          refine hfinish _ (habove_mem B hB (r C ⟨k C - 1, by omega⟩))
            (fun y => h (r C ⟨k C - 1, by omega⟩) y + 1) (fun y => Iff.rfl) htailE ?_
          intro z hzE i
          obtain ⟨hzC, -⟩ := TauCeti.mem_image_cylinder.mp hzE
          obtain ⟨ai, hai⟩ := hcovC i
          have hi_eq : h i (v.symm (Fin.tail z)) =
              h (r C ai) (v.symm (Fin.tail z)) := hai _ hzC
          have hmono := hmonoC _ hzC
          have ht_gt : h (r C ⟨k C - 1, by omega⟩) (v.symm (Fin.tail z)) < z 0 :=
            (hsecnd z hzE _).1 (by show k C - 1 < j.val; omega)
          have hle : h (r C ai) (v.symm (Fin.tail z)) ≤
              h (r C ⟨k C - 1, by omega⟩) (v.symm (Fin.tail z)) :=
            hmono.monotone (by show ai.val ≤ k C - 1; have hai_lt := ai.isLt; omega)
          have hnot1 : ¬ z 0 < h i (v.symm (Fin.tail z)) := by
            rw [hi_eq]; exact not_lt.mpr (hle.trans ht_gt.le)
          have hnot2 : ¬ (h (r C ⟨k C - 1, by omega⟩) (v.symm (Fin.tail z)) + 1 <
              h i (v.symm (Fin.tail z))) := by
            rw [hi_eq]
            exact not_lt.mpr (hle.trans (by linarith))
          have hne1 : z 0 ≠ h i (v.symm (Fin.tail z)) := by
            rw [hi_eq]; exact ne_of_gt (hle.trans_lt ht_gt)
          have hne2 : h (r C ⟨k C - 1, by omega⟩) (v.symm (Fin.tail z)) + 1 ≠
              h i (v.symm (Fin.tail z)) := by
            rw [hi_eq]; exact ne_of_gt (hle.trans_lt (lt_add_one _))
          exact ⟨iff_of_false hnot1 hnot2, iff_of_false hne1 hne2⟩
        · have hjpos : 0 < j.val := Nat.pos_of_ne_zero hj0
          have hjlt : j.val < k C := lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt) hjtop
          refine hfinish _ (hmid_mem B hB (r C ⟨j.val - 1, by omega⟩) (r C ⟨j.val, hjlt⟩))
            (fun y => (h (r C ⟨j.val - 1, by omega⟩) y + h (r C ⟨j.val, hjlt⟩) y) / 2)
            (fun y => Iff.rfl) htailE ?_
          intro z hzE i
          obtain ⟨hzC, -⟩ := TauCeti.mem_image_cylinder.mp hzE
          obtain ⟨ai, hai⟩ := hcovC i
          have hi_eq : h i (v.symm (Fin.tail z)) =
              h (r C ai) (v.symm (Fin.tail z)) := hai _ hzC
          have hmono := hmonoC _ hzC
          have ht_lo : h (r C ⟨j.val - 1, by omega⟩) (v.symm (Fin.tail z)) < z 0 :=
            (hsecnd z hzE _).1 (by show j.val - 1 < j.val; omega)
          have ht_hi : z 0 < h (r C ⟨j.val, hjlt⟩) (v.symm (Fin.tail z)) :=
            (hsecnd z hzE _).2 (by show j.val ≤ j.val; omega)
          have hlt_lohi : h (r C ⟨j.val - 1, by omega⟩) (v.symm (Fin.tail z)) <
              h (r C ⟨j.val, hjlt⟩) (v.symm (Fin.tail z)) :=
            hmono (by show j.val - 1 < j.val; omega)
          have hs_lo : h (r C ⟨j.val - 1, by omega⟩) (v.symm (Fin.tail z)) <
              (h (r C ⟨j.val - 1, by omega⟩) (v.symm (Fin.tail z)) +
                h (r C ⟨j.val, hjlt⟩) (v.symm (Fin.tail z))) / 2 := by
            linarith [hlt_lohi]
          have hs_hi : (h (r C ⟨j.val - 1, by omega⟩) (v.symm (Fin.tail z)) +
                h (r C ⟨j.val, hjlt⟩) (v.symm (Fin.tail z))) / 2 <
              h (r C ⟨j.val, hjlt⟩) (v.symm (Fin.tail z)) := by
            linarith [hlt_lohi]
          by_cases hai_lo : ai ≤ ⟨j.val - 1, by omega⟩
          · have hle : h (r C ai) (v.symm (Fin.tail z)) ≤
                h (r C ⟨j.val - 1, by omega⟩) (v.symm (Fin.tail z)) :=
              hmono.monotone hai_lo
            have hnot1 : ¬ z 0 < h i (v.symm (Fin.tail z)) := by
              rw [hi_eq]; exact not_lt.mpr (hle.trans ht_lo.le)
            have hnot2 : ¬ ((h (r C ⟨j.val - 1, by omega⟩) (v.symm (Fin.tail z)) +
                  h (r C ⟨j.val, hjlt⟩) (v.symm (Fin.tail z))) / 2 <
                h i (v.symm (Fin.tail z))) := by
              rw [hi_eq]; exact not_lt.mpr (hle.trans hs_lo.le)
            have hne1 : z 0 ≠ h i (v.symm (Fin.tail z)) := by
              rw [hi_eq]; exact ne_of_gt (hle.trans_lt ht_lo)
            have hne2 : (h (r C ⟨j.val - 1, by omega⟩) (v.symm (Fin.tail z)) +
                  h (r C ⟨j.val, hjlt⟩) (v.symm (Fin.tail z))) / 2 ≠
                h i (v.symm (Fin.tail z)) := by
              rw [hi_eq]; exact ne_of_gt (hle.trans_lt hs_lo)
            exact ⟨iff_of_false hnot1 hnot2, iff_of_false hne1 hne2⟩
          · have hai_hi : (⟨j.val, hjlt⟩ : Fin (k C)) ≤ ai := by
              show j.val ≤ ai.val
              have hai_lo' : ¬ ai.val ≤ j.val - 1 := hai_lo
              omega
            have hge : h (r C ⟨j.val, hjlt⟩) (v.symm (Fin.tail z)) ≤
                h (r C ai) (v.symm (Fin.tail z)) := hmono.monotone hai_hi
            have ht_i : z 0 < h i (v.symm (Fin.tail z)) := by
              rw [hi_eq]; exact ht_hi.trans_le hge
            have hs_i : (h (r C ⟨j.val - 1, by omega⟩) (v.symm (Fin.tail z)) +
                  h (r C ⟨j.val, hjlt⟩) (v.symm (Fin.tail z))) / 2 <
                h i (v.symm (Fin.tail z)) := by
              rw [hi_eq]; exact hs_hi.trans_le hge
            have hne1 : z 0 ≠ h i (v.symm (Fin.tail z)) := by
              rw [hi_eq]; exact ne_of_lt (ht_hi.trans_le hge)
            have hne2 : (h (r C ⟨j.val - 1, by omega⟩) (v.symm (Fin.tail z)) +
                  h (r C ⟨j.val, hjlt⟩) (v.symm (Fin.tail z))) / 2 ≠
                h i (v.symm (Fin.tail z)) := by
              rw [hi_eq]; exact ne_of_lt (hs_hi.trans_le hge)
            exact ⟨⟨fun _ => hs_i, fun _ => ht_i⟩, iff_of_false hne1 hne2⟩

end HodgeAtoms
