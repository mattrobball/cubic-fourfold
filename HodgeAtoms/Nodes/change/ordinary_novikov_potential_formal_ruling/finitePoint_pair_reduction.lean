module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.ordinary_novikov_potential_formal_ruling.word_extension
import Mathlib.Algebra.BigOperators.Ring.List

public section
namespace HodgeAtoms.FormalRuling
open HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.zero_origin_inverse
open QRR

variable {A B : Type*} [Ring A] [Ring B]

/-- Two decaying homogeneous small families admit finite reductions with common support and a common vanishing bound for mixed products of the first family and their difference. -/
theorem finitePoint_pair_reduction [SupercommutativeRing A] [TopologicalSpace A]
    {I : Type*} [LinearOrder I] (deg : I → ℕ) (t : ℕ ×ₗ I → A)
    (ht : ∀ j, ∃ n : ℤ, t j ∈ SupercommutativeRing.grading (A := A) (n, letterDeg deg j))
    (hs : ∀ j, IsTopologicallyNilpotent (t j))
    (hf : ∀ U ∈ nhds (0 : A), {j | t j ∉ U}.Finite)
    (u : ℕ ×ₗ I → A)
    (hu : ∀ j, ∃ n : ℤ, u j ∈ SupercommutativeRing.grading (A := A) (n, letterDeg deg j))
    (hus : ∀ j, IsTopologicallyNilpotent (u j))
    (huf : ∀ U ∈ nhds (0 : A), {j | u j ∉ U}.Finite)
    (J : Ideal A) [J.IsTwoSided] (ho : IsOpen (J : Set A)) :
    let f := Ideal.Quotient.mk J
    let T := fun j => f (t j)
    let U := fun j => f (u j)
    ∃ (P : ZMod 2 → AddSubgroup (A ⧸ J)) (s : Finset (ℕ ×ₗ I)) (K : ℕ),
      IsSuperParity P ∧ FinitePoint P deg s K T ∧ FinitePoint P deg s K U ∧
      ∀ l : List ((ℕ ×ₗ I) ⊕ (ℕ ×ₗ I)), K ≤ l.length →
        (l.map (Sum.elim T (U - T))).prod = 0 := by
  classical
  intro f T U
  let X := ℕ ×ₗ I
  let P (a : ZMod 2) := (⨆ n : ℤ, SupercommutativeRing.grading (A := A) (n,a) :
    AddSubgroup A).map f.toAddMonoidHom
  have hP : IsSuperParity P := superParity_image f
  have hJ := ho.mem_nhds (show (0 : A) ∈ (J : Set A) from J.zero_mem)
  let s := (hf _ hJ).toFinset ∪ (huf _ hJ).toFinset
  let v := Sum.elim T U
  let e := Sum.elim (letterDeg deg) (letterDeg deg)
  have hm (j : X ⊕ X) : v j ∈ P (e j) := by
    have h : ∃ n : ℤ, Sum.elim t u j ∈ SupercommutativeRing.grading (A := A) (n,e j) := by
      cases j with
      | inl x => exact ht x
      | inr x => exact hu x
    obtain ⟨n,hn⟩ := h
    exact AddSubgroup.mem_map.mpr ⟨Sum.elim t u j, AddSubgroup.mem_iSup_of_mem
      (S := fun n => SupercommutativeRing.grading (A := A) (n,e j)) n hn, by cases j <;> rfl⟩
  have hn (j : X ⊕ X) : IsNilpotent (v j) := by
    have htend : IsTopologicallyNilpotent (Sum.elim t u j) := by
      cases j with
      | inl x => exact hs x
      | inr x => exact hus x
    unfold IsTopologicallyNilpotent at htend
    obtain ⟨n,h⟩ := (htend.eventually (p := fun x => x ∈ J) hJ).exists
    rw [show v j = f (Sum.elim t u j) by cases j <;> rfl]
    exact ⟨n, by rw [← map_pow]; exact Ideal.Quotient.eq_zero_iff_mem.mpr h⟩
  let S : Finset (X ⊕ X) := s.image Sum.inl ∪ s.image Sum.inr
  obtain ⟨K,hK⟩ := long_product_zero hP e v hm hn S
  have hz (j) (hj : j ∉ s) : T j = 0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact Classical.byContradiction fun h => hj (Finset.mem_union_left _ ((hf _ hJ).mem_toFinset.mpr h))
  have hy (j) (hj : j ∉ s) : U j = 0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact Classical.byContradiction fun h => hj (Finset.mem_union_right _ ((huf _ hJ).mem_toFinset.mpr h))
  have nil (l : List (X ⊕ X)) (hl : K ≤ l.length) : (l.map v).prod = 0 := by
    by_cases h : ∀ j ∈ l, j ∈ S
    · exact hK l h hl
    push Not at h
    obtain ⟨j,hj,hjs⟩ := h
    refine List.prod_eq_zero (List.mem_map.mpr ⟨j,hj,?_⟩)
    cases j with
    | inl x => exact hz x (fun hx => hjs (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx)))
    | inr x => exact hy x (fun hx => hjs (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx)))
  refine ⟨P,s,K,hP,⟨hz,fun j => hm (.inl j),?_⟩,⟨hy,fun j => hm (.inr j),?_⟩,?_⟩
  · intro l hl
    simpa [List.map_map, Function.comp_def, v] using nil (l.map Sum.inl) (by simpa using hl)
  · intro l hl
    simpa [List.map_map, Function.comp_def, v] using nil (l.map Sum.inr) (by simpa using hl)
  have mix (l : List (X ⊕ X)) (b : A ⧸ J)
      (hb : ∀ m : List (X ⊕ X), m.length = l.length → b * (m.map v).prod = 0) :
      b * (l.map (Sum.elim T (U-T))).prod = 0 := by
    induction l generalizing b with
    | nil => exact hb [] rfl
    | cons x xs ih =>
      have step (y : X ⊕ X) : b * v y * (xs.map (Sum.elim T (U-T))).prod = 0 :=
        ih _ (fun m he => by rw [mul_assoc]; exact hb (y::m) (by simp [he]))
      rw [List.map_cons,List.prod_cons,← mul_assoc]
      cases x with
      | inl j => exact step (.inl j)
      | inr j =>
        change b * (U j - T j) * _ = 0
        rw [mul_sub,sub_mul]
        exact sub_eq_zero.mpr ((step (.inr j)).trans (step (.inl j)).symm)
  intro l hl
  simpa using mix l 1 (fun m he => by rw [one_mul]; exact nil m (he.symm ▸ hl))

end HodgeAtoms.FormalRuling
