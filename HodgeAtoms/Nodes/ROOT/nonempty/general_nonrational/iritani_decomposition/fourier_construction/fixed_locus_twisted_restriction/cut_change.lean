module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cut_squares.api

public section

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms.Stack

variable {C : Type*} [Category* C] [HasShift C ℤ] {A B D Z : C}

/-- Transport all five equations across the curve comparisons and the identification of the
two node values. Both branch evaluations are expressed at the very same node. -/
theorem bigJFixed_cut_change {A' B' D' Z' : C}
    {l : A ⟶ B} {r : A ⟶ D} {b : B ⟶ Z} {c : D ⟶ Z}
    {δ : Z ⟶ A⟦(1 : ℤ)⟧} {x : A ⟶ A} {d : B ⟶ B} {e : D ⟶ D} {z : Z ⟶ Z}
    {l' : A' ⟶ B'} {r' : A' ⟶ D'} {b' : B' ⟶ Z'} {c' : D' ⟶ Z'}
    {δ' : Z' ⟶ A'⟦(1 : ℤ)⟧} {x' : A' ⟶ A'} {d' : B' ⟶ B'} {e' : D' ⟶ D'} {z' : Z' ⟶ Z'}
    (h : bigJFixed_cut_squares l r b c δ x d e z)
    (i : A' ≅ A) (p : B' ≅ B) (q : D' ≅ D) (t : Z ≅ Z')
    (hl : l' ≫ p.hom = i.hom ≫ l) (hr : r' ≫ q.hom = i.hom ≫ r)
    (hb : b' = p.hom ≫ b ≫ t.hom) (hc : c' = q.hom ≫ c ≫ t.hom)
    (hδ : δ' = t.inv ≫ δ ≫ i.inv⟦(1 : ℤ)⟧')
    (hi : x' ≫ i.hom = i.hom ≫ x) (hp : d' ≫ p.hom = p.hom ≫ d)
    (hq : e' ≫ q.hom = q.hom ≫ e) (ht : z ≫ t.hom = t.hom ≫ z') :
    bigJFixed_cut_squares l' r' b' c' δ' x' d' e' z' := by
  obtain ⟨L,R,H,J,W⟩ := (bigJFixed_cut_squares_iff ..).mp h
  have h₁ : z' ≫ t.inv = t.inv ≫ z := by
    rw [← cancel_mono t.hom, Category.assoc, Category.assoc, ht,
      Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  have h₂ : x ≫ i.inv = i.inv ≫ x' := by
    rw [← cancel_mono i.hom, Category.assoc, Category.assoc, hi,
      Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  refine (bigJFixed_cut_squares_iff ..).mpr ⟨?_,?_,?_,?_,?_⟩
  · rw [← cancel_mono p.hom, Category.assoc, Category.assoc, hl, hp, ← Category.assoc,
      hi, ← Category.assoc l', hl, Category.assoc, Category.assoc, L]
  · rw [← cancel_mono q.hom, Category.assoc, Category.assoc, hr, hq, ← Category.assoc,
      hi, ← Category.assoc r', hr, Category.assoc, Category.assoc, R]
  · simp only [hb,Category.assoc,reassoc_of% hp,reassoc_of% H,ht]
  · simp only [hc,Category.assoc,reassoc_of% hq,reassoc_of% J,ht]
  · rw [hδ, ← Category.assoc, h₁, Category.assoc, ← Category.assoc z, W]
    simp only [Category.assoc, ← Functor.map_comp, h₂]

end HodgeAtoms.Stack
