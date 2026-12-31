module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

public section

open scoped DirectSum

namespace HodgeAtoms

/-- Any finite linearly independent family of homogeneous vectors in a finite-dimensional
`ℕ`-graded vector space `⨁ n, V n` over a field `K` extends to a finite homogeneous basis
indexed by `Fin (L + 1)` agreeing with the given family on the initial segment `0 .. s`. -/
theorem exists_homogeneousBasis_extending
    {K : Type*} [Field K]
    {V : ℕ → Type*} [∀ n, AddCommGroup (V n)] [∀ n, Module K (V n)]
    [FiniteDimensional K (DirectSum ℕ V)]
    (s : ℕ) (v : Fin (s + 1) → DirectSum ℕ V) (deg : Fin (s + 1) → ℕ)
    (hv_homog : ∀ j : Fin (s + 1), ∃ a : V (deg j), v j = DirectSum.of V (deg j) a)
    (hv_li : LinearIndependent K v) :
    ∃ (L : ℕ) (hsL : s ≤ L)
      (b : Module.Basis (Fin (L + 1)) K (DirectSum ℕ V))
      (e : Fin (L + 1) → ℕ),
      (∀ i, ∃ a : V (e i), b i = DirectSum.of V (e i) a) ∧
      (∀ j : Fin (s + 1),
        b (Fin.castLEEmb (Nat.add_le_add_right hsL 1) j) = v j) ∧
      (∀ j : Fin (s + 1),
        e (Fin.castLEEmb (Nat.add_le_add_right hsL 1) j) = deg j) := by
  classical
  have hfin_supp : ∃ Nset : Finset ℕ, ∀ n ∉ Nset, ∀ x : V n, x = 0 := by
    let bH := Module.finBasis K (DirectSum ℕ V)
    refine ⟨Finset.univ.biUnion (fun i => (bH i).support), ?_⟩
    intro n hn x
    have hx_mem : DirectSum.of V n x =
        ∑ i, bH.repr (DirectSum.of V n x) i • bH i := (bH.sum_repr _).symm
    have hcomp := congrArg (DirectSum.component K ℕ V n) hx_mem
    simp only [map_sum, map_smul] at hcomp
    change (DirectSum.of V n x) n = ∑ i, bH.repr (DirectSum.of V n x) i • (bH i) n at hcomp
    rw [DirectSum.of_eq_same] at hcomp
    rw [hcomp]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hi : n ∉ (bH i).support := fun hmem =>
      hn (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hmem⟩)
    rw [DFinsupp.notMem_support_iff.mp hi, smul_zero]
  obtain ⟨Nset, hNset⟩ := hfin_supp
  let wVec : ∀ j : Fin (s + 1), V (deg j) := fun j => (hv_homog j).choose
  have hv_eq_of : ∀ j : Fin (s + 1), v j = DirectSum.of V (deg j) (wVec j) :=
    fun j => (hv_homog j).choose_spec
  let Sn (n : ℕ) : Submodule K (V n) :=
    Submodule.span K (Set.range fun j : {j : Fin (s + 1) // deg j = n} =>
      j.2 ▸ wVec j.1)
  have hcompl : ∀ n : ℕ, ∃ W : Submodule K (V n), IsCompl (Sn n) W :=
    fun n => Submodule.exists_isCompl (Sn n)
  let Wn (n : ℕ) : Submodule K (V n) := (hcompl n).choose
  have hWn_compl : ∀ n : ℕ, IsCompl (Sn n) (Wn n) := fun n => (hcompl n).choose_spec
  have hfd_deg : ∀ n : ℕ, FiniteDimensional K (V n) := fun n =>
    Module.Finite.of_injective (DirectSum.lof K ℕ V n) (DirectSum.of_injective n)
  let bn (n : ℕ) : Module.Basis (Fin (Module.finrank K (Wn n))) K (Wn n) :=
    letI := hfd_deg n
    Module.finBasis K (Wn n)
  let Rest := Σ n : Nset, Fin (Module.finrank K (Wn n.1))
  let k : ℕ := Fintype.card Rest
  let eRest : Fin k ≃ Rest := (Fintype.equivFin Rest).symm
  let L : ℕ := s + k
  have hsL : s ≤ L := Nat.le_add_right s k
  let emb : Fin (s + 1) ↪ Fin (L + 1) := Fin.castLEEmb (Nat.add_le_add_right hsL 1)
  have hL_eq : L + 1 = (s + 1) + k := by omega
  let eIdx : Fin (s + 1) ⊕ Rest ≃ Fin (L + 1) :=
    ((Equiv.refl (Fin (s + 1))).sumCongr eRest.symm).trans
      (finSumFinEquiv.trans (finCongr hL_eq.symm))
  have heIdx_inl : ∀ j : Fin (s + 1), eIdx (Sum.inl j) = emb j := by
    intro j
    ext
    simp [eIdx, emb, finSumFinEquiv_apply_left]
  let u : Fin (s + 1) ⊕ Rest → DirectSum ℕ V :=
    Sum.elim v (fun r => DirectSum.of V r.1.1 (bn r.1.1 r.2).val)
  let degU : Fin (s + 1) ⊕ Rest → ℕ :=
    Sum.elim deg (fun r => r.1.1)
  have hsum_deg_part : ∀ (f : Fin (s + 1) → K) (n : ℕ),
      (∑ j : Fin (s + 1), DirectSum.component K ℕ V n (f j • v j)) =
        ∑ j : {j : Fin (s + 1) // deg j = n}, f j.1 • (j.2 ▸ wVec j.1) := by
    intro f n
    have hfilt : (∑ j : Fin (s + 1), DirectSum.component K ℕ V n (f j • v j)) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin (s + 1) => deg j = n),
          DirectSum.component K ℕ V n (f j • v j) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hjn : deg j = n
      · simp [hjn]
      · simp only [hjn, ↓reduceIte, map_smul, hv_eq_of j]
        change f j • (DirectSum.of V (deg j) (wVec j)) n = 0
        rw [DirectSum.of_eq_of_ne (deg j) n _ (Ne.symm hjn), smul_zero]
    rw [hfilt]
    have hsub : (∑ j ∈ Finset.univ.filter (fun j : Fin (s + 1) => deg j = n),
          DirectSum.component K ℕ V n (f j • v j)) =
        ∑ j : {j : Fin (s + 1) // deg j = n},
          DirectSum.component K ℕ V n (f j.1 • v j.1) :=
      Finset.sum_subtype _ (fun j => by simp) _
    rw [hsub]
    refine Finset.sum_congr rfl fun ⟨j, hjn⟩ _ => ?_
    subst hjn
    rw [map_smul, hv_eq_of j]
    change f j • (DirectSum.of V (deg j) (wVec j)) (deg j) = f j • wVec j
    rw [DirectSum.of_eq_same]
  have hu_li : LinearIndependent K u := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hcomp : ∀ n : ℕ,
        (∑ j : {j : Fin (s + 1) // deg j = n}, g (Sum.inl j.1) • (j.2 ▸ wVec j.1)) +
        (if hn : n ∈ Nset then ∑ t : Fin (Module.finrank K (Wn n)),
            g (Sum.inr ⟨⟨n, hn⟩, t⟩) • (bn n t).val else 0) = 0 := by
      intro n
      have hgn := congrArg (DirectSum.component K ℕ V n) hg
      rw [map_sum, map_zero, Fintype.sum_sum_type] at hgn
      have h1 : (∑ j : Fin (s + 1), DirectSum.component K ℕ V n (g (Sum.inl j) • u (Sum.inl j))) =
          ∑ j : {j : Fin (s + 1) // deg j = n}, g (Sum.inl j.1) • (j.2 ▸ wVec j.1) :=
        hsum_deg_part (fun j => g (Sum.inl j)) n
      have h2 : (∑ r : Rest, DirectSum.component K ℕ V n (g (Sum.inr r) • u (Sum.inr r))) =
          if hn : n ∈ Nset then ∑ t : Fin (Module.finrank K (Wn n)),
            g (Sum.inr ⟨⟨n, hn⟩, t⟩) • (bn n t).val else 0 := by
        rw [Fintype.sum_sigma]
        by_cases hn : n ∈ Nset
        · simp only [hn, ↓reduceDIte]
          rw [Finset.sum_eq_single ⟨n, hn⟩]
          · refine Finset.sum_congr rfl fun t _ => ?_
            rw [map_smul]
            change g (Sum.inr ⟨⟨n, hn⟩, t⟩) • (DirectSum.of V n (bn n t).val) n = _
            rw [DirectSum.of_eq_same]
          · intro m _ hm
            refine Finset.sum_eq_zero fun t _ => ?_
            have hne : m.1 ≠ n := fun heq => hm (Subtype.ext heq)
            rw [map_smul]
            change g (Sum.inr ⟨m, t⟩) • (DirectSum.of V m.1 (bn m.1 t).val) n = 0
            rw [DirectSum.of_eq_of_ne m.1 n _ (Ne.symm hne), smul_zero]
          · intro habs; exact (habs (Finset.mem_univ _)).elim
        · simp only [hn, ↓reduceDIte]
          refine Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun t _ => ?_
          have hne : m.1 ≠ n := fun heq => hn (heq ▸ m.2)
          rw [map_smul]
          change g (Sum.inr ⟨m, t⟩) • (DirectSum.of V m.1 (bn m.1 t).val) n = 0
          rw [DirectSum.of_eq_of_ne m.1 n _ (Ne.symm hne), smul_zero]
      rw [← h1, ← h2]
      exact hgn
    have hboth : ∀ n : ℕ,
        (∑ j : {j : Fin (s + 1) // deg j = n}, g (Sum.inl j.1) • (j.2 ▸ wVec j.1) = 0) ∧
        ((if hn : n ∈ Nset then ∑ t : Fin (Module.finrank K (Wn n)),
            g (Sum.inr ⟨⟨n, hn⟩, t⟩) • (bn n t).val else 0) = 0) := by
      intro n
      have hmem1 : (∑ j : {j : Fin (s + 1) // deg j = n},
          g (Sum.inl j.1) • (j.2 ▸ wVec j.1)) ∈ Sn n :=
        Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
      have hmem2 : (if hn : n ∈ Nset then ∑ t : Fin (Module.finrank K (Wn n)),
          g (Sum.inr ⟨⟨n, hn⟩, t⟩) • (bn n t).val else 0) ∈ Wn n := by
        split_ifs with hn
        · exact Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (bn n t).2
        · exact Submodule.zero_mem _
      have heq_neg := eq_neg_of_add_eq_zero_left (hcomp n)
      have hmem1_W : (∑ j : {j : Fin (s + 1) // deg j = n},
          g (Sum.inl j.1) • (j.2 ▸ wVec j.1)) ∈ Wn n := by
        rw [heq_neg]; exact Submodule.neg_mem _ hmem2
      have hz1 : (∑ j : {j : Fin (s + 1) // deg j = n},
          g (Sum.inl j.1) • (j.2 ▸ wVec j.1)) = 0 :=
        (hWn_compl n).disjoint.le_bot ⟨hmem1, hmem1_W⟩
      refine ⟨hz1, ?_⟩
      have h0 := hcomp n
      rw [hz1, zero_add] at h0
      exact h0
    have hv_zero_all : ∀ j : Fin (s + 1), g (Sum.inl j) = 0 := by
      rw [Fintype.linearIndependent_iff] at hv_li
      apply hv_li
      ext n
      change DirectSum.component K ℕ V n (∑ j : Fin (s + 1), g (Sum.inl j) • v j) = 0
      rw [map_sum, hsum_deg_part]
      exact (hboth n).1
    rintro (j | ⟨⟨n, hn⟩, t⟩)
    · exact hv_zero_all j
    · have h2 := (hboth n).2
      simp only [hn, ↓reduceDIte] at h2
      have h2' : ∑ t' : Fin (Module.finrank K (Wn n)),
          g (Sum.inr ⟨⟨n, hn⟩, t'⟩) • bn n t' = 0 := by
        apply Subtype.ext
        simpa using h2
      exact Fintype.linearIndependent_iff.mp (bn n).linearIndependent _ h2' t
  have hu_span : ⊤ ≤ Submodule.span K (Set.range u) := by
    intro x _
    rw [← DirectSum.sum_support_of x]
    refine Submodule.sum_mem _ fun n _ => ?_
    change DirectSum.lof K ℕ V n (x n) ∈ Submodule.span K (Set.range u)
    by_cases hn : n ∈ Nset
    · have hsplit : x n ∈ Sn n ⊔ Wn n := by rw [(hWn_compl n).sup_eq_top]; trivial
      obtain ⟨y1, hy1, y2, hy2, hxy⟩ := Submodule.mem_sup.mp hsplit
      rw [← hxy, map_add]
      refine Submodule.add_mem _ ?_ ?_
      · refine Submodule.span_induction ?_ ?_ ?_ ?_ hy1
        · rintro _ ⟨⟨j, rfl⟩, rfl⟩
          exact Submodule.subset_span ⟨Sum.inl j, by
            change v j = DirectSum.of V (deg j) (wVec j)
            exact hv_eq_of j⟩
        · simp
        · intro a b _ _ ha hb; rw [map_add]; exact Submodule.add_mem _ ha hb
        · intro q a _ ha; rw [map_smul]; exact Submodule.smul_mem _ q ha
      · have hrep := (bn n).sum_repr ⟨y2, hy2⟩
        have hy2_eq : y2 = ∑ t, (bn n).repr ⟨y2, hy2⟩ t • (bn n t).val := by
          have hval := congrArg (Wn n).subtype hrep.symm
          simp only [map_sum, LinearMap.map_smul, Submodule.coe_subtype] at hval
          exact hval
        rw [hy2_eq, map_sum]
        refine Submodule.sum_mem _ fun t _ => ?_
        rw [map_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inr ⟨⟨n, hn⟩, t⟩, rfl⟩)
    · rw [hNset n hn (x n), map_zero]
      exact Submodule.zero_mem _
  let bU : Module.Basis (Fin (s + 1) ⊕ Rest) K (DirectSum ℕ V) := Module.Basis.mk hu_li hu_span
  let b : Module.Basis (Fin (L + 1)) K (DirectSum ℕ V) := bU.reindex eIdx
  let e : Fin (L + 1) → ℕ := degU ∘ eIdx.symm
  have hb_apply : ∀ idx : Fin (s + 1) ⊕ Rest, b (eIdx idx) = u idx := by
    intro idx
    simp [b, bU]
  have hb_emb : ∀ j : Fin (s + 1), b (emb j) = v j := by
    intro j
    rw [← heIdx_inl j, hb_apply]
    rfl
  refine ⟨L, hsL, b, e, ?_, hb_emb, ?_⟩
  · intro i
    obtain ⟨idx, rfl⟩ := eIdx.surjective i
    rw [hb_apply]
    change ∃ a, u idx = DirectSum.of V (degU (eIdx.symm (eIdx idx))) a
    rw [Equiv.symm_apply_apply]
    cases idx with
    | inl j => exact hv_homog j
    | inr r => exact ⟨(bn r.1.1 r.2).val, rfl⟩
  · intro j
    change degU (eIdx.symm (emb j)) = deg j
    rw [← heIdx_inl j, Equiv.symm_apply_apply]
    rfl

end HodgeAtoms
