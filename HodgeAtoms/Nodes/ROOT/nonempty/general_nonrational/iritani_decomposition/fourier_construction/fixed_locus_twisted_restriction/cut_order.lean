module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cut_piece
import Mathlib.Data.Finset.Sort

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cut_partition
import Mathlib.Algebra.BigOperators.Fin
public section
open AlgebraicGeometry CategoryTheory Limits TauCeti.AlgebraicGeometry
namespace HodgeAtoms

/-- Increasing lists of the original inputs on the two sides of a separating node, with the distinguished output appended to the first list. -/
theorem bigJFixed_cut_order {S : Scheme.{0}} [ConnectedSpace S] {m : ℕ}
    (C : PointedPrestableFamily S (m+1)) (σ : S ⟶ C.total)
    (sing : ∀ y, σ y ∉ C.toBase.smoothLocus)
    (U : Fin 2 → C.total.Opens) (hd : Disjoint (U 0 : Set C.total) (U 1))
    (hc : (U 0 : Set C.total) ∪ U 1 = (Set.range σ)ᶜ)
    (last : Set.range (C.marking (Fin.last m)) ⊆ U 0) :
    ∃ (l k : ℕ) (u : Fin l ↪ Fin m) (v : Fin k ↪ Fin m)
      (r : ∀ w : Fin 2, Fin (![l+1,k] w) ↪ Fin (m+1)),
      StrictMono u ∧ StrictMono v ∧ Disjoint (Set.range u) (Set.range v) ∧
      Set.range u ∪ Set.range v = Set.univ ∧
      (∀ a, ∃ w b, r w b = a) ∧
      (∀ w b, Set.range (C.marking (r w b)) ⊆ U w) ∧
      (∀ j : Fin l, r 0 j.castSucc = (u j).castSucc) ∧
      r 0 (Fin.last l) = Fin.last m ∧
      (∀ j : Fin k, r 1 j = (v j).castSucc) := by
  classical
  obtain ⟨p,e,_,all,side⟩ := bigJFixed_cut_partition C σ sing U hd hc
  let W (i : Fin 2) := Finset.univ.filter fun a : Fin m =>
    Set.range (C.marking a.castSucc) ⊆ U i
  let f (i : Fin 2) := ((W i).orderEmbOfFin rfl).toEmbedding
  have mem (i) (j) : Set.range (C.marking (f i j).castSucc) ⊆ U i :=
    (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem (W i) rfl j)).2
  have cover : Set.range (f 0) ∪ Set.range (f 1) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro a
    obtain ⟨i,b,hb⟩ := all a.castSucc
    have he := side i b
    rw [hb] at he
    have ha : a ∈ Set.range (f i) := by
      change a ∈ Set.range ((W i).orderEmbOfFin rfl)
      rw [Finset.range_orderEmbOfFin]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩
    fin_cases i
    · exact Or.inl ha
    · exact Or.inr ha
  let l := (W 0).card
  let k := (W 1).card
  let u : Fin l ↪ Fin (m+1) := (f 0).trans Fin.castSuccEmb
  let b : Fin (l+1) ↪ Fin (m+1) :=
    ⟨Fin.snoc (α := fun _ => Fin (m+1)) u (Fin.last m),
      Fin.snoc_injective_iff.mpr ⟨u.injective, by
        rintro ⟨j,h⟩
        exact Fin.castSucc_ne_last (f 0 j) h⟩⟩
  let r : ∀ w : Fin 2, Fin (![l+1,k] w) ↪ Fin (m+1) :=
    Fin.cases b (Fin.cases ((f 1).trans Fin.castSuccEmb) (fun i => Fin.elim0 i))
  have r₀ (j : Fin l) : r 0 j.castSucc = (f 0 j).castSucc := Fin.snoc_castSucc (α := fun _ : Fin (l+1) => Fin (m+1)) (Fin.last m) u j
  have r₁ (j : Fin k) : r 1 j = (f 1 j).castSucc := rfl
  have rl : r 0 (Fin.last l) = Fin.last m := Fin.snoc_last (α := fun _ : Fin (l+1) => Fin (m+1)) (Fin.last m) u
  refine ⟨l,k,f 0,f 1,r,(W 0).orderEmbOfFin rfl |>.strictMono,
    (W 1).orderEmbOfFin rfl |>.strictMono,?_,cover,?_,?_,r₀,rl,r₁⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨j,rfl⟩ ⟨i,hi⟩
    have h := mem 1 i
    rw [hi] at h
    have hh : (Set.range (C.marking (f 0 j).castSucc)).Nonempty := Set.range_nonempty _
    exact Set.disjoint_left.mp hd (mem 0 j hh.choose_spec) (h hh.choose_spec)
  · intro a
    refine Fin.lastCases ?_ ?_ a
    · exact ⟨0,Fin.last l,rl⟩
    · intro a
      have ha : a ∈ Set.range (f 0) ∪ Set.range (f 1) := cover.symm ▸ Set.mem_univ a
      rcases ha with ⟨j,rfl⟩ | ⟨j,rfl⟩
      · exact ⟨0,j.castSucc,r₀ j⟩
      · exact ⟨1,j,r₁ j⟩
  · intro w
    fin_cases w
    · change ∀ j : Fin (l+1), Set.range (C.marking (r 0 j)) ⊆ U 0
      intro j
      refine Fin.lastCases ?_ ?_ j
      · rw [rl]; exact last
      · intro j; rw [r₀]; exact mem 0 j
    · exact mem 1

end HodgeAtoms
