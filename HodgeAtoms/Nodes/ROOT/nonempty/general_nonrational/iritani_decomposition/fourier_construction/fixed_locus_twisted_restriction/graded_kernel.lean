module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.Ring.Constructions
public import Mathlib.RingTheory.Ideal.Quotient.Operations

public section
open CategoryTheory
namespace HodgeAtoms

/-- In a map of pushout squares over the same base, quotienting each
factor cuts out the sum of the two extended ideals. -/
theorem bigJFixed_graded_kernel {k A B C A' B' C' : CommRingCat.{0}}
    {a : k ⟶ A} {b : k ⟶ B} {l : A ⟶ C} {r : B ⟶ C}
    (sq : IsPushout a b l r)
    {i : A ⟶ A'} {j : B ⟶ B'} {p : C ⟶ C'} {l' : A' ⟶ C'} {r' : B' ⟶ C'}
    (sq' : IsPushout (a ≫ i) (b ≫ j) l' r')
    (hi : Function.Surjective i.hom) (hj : Function.Surjective j.hom)
    (hl : l ≫ p = i ≫ l') (hr : r ≫ p = j ≫ r') :
    RingHom.ker p.hom =
      (RingHom.ker i.hom).map l.hom ⊔ (RingHom.ker j.hom).map r.hom := by
  let L := (RingHom.ker i.hom).map l.hom ⊔ (RingHom.ker j.hom).map r.hom
  let q := Ideal.Quotient.mk L
  have lift : ∀ {R S : CommRingCat.{0}} (u : R ⟶ S) (f : R ⟶ C),
      Function.Surjective u.hom → (RingHom.ker u.hom).map f.hom ≤ L →
      ∃ v : S ⟶ CommRingCat.of (C ⧸ L), u ≫ v = f ≫ CommRingCat.ofHom q := by
    intro R S u f hu hf
    have hk : RingHom.ker u.hom ≤ RingHom.ker (q.comp f.hom) := by
      intro x hx
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.map_le_iff_le_comap.mp hf hx)
    exact ⟨CommRingCat.ofHom (u.hom.liftOfSurjective hu ⟨_,hk⟩),
      congrArg CommRingCat.ofHom (u.hom.liftOfSurjective_comp hu ⟨_,hk⟩)⟩
  obtain ⟨u,hu⟩ := lift i l hi le_sup_left
  obtain ⟨v,hv⟩ := lift j r hj le_sup_right
  have hc : (a ≫ i) ≫ u = (b ≫ j) ≫ v := by
    rw [Category.assoc, Category.assoc, hu, hv, ← Category.assoc, sq.w, Category.assoc]
  let w := sq'.desc u v hc
  have he : p ≫ w = CommRingCat.ofHom q := by
    apply sq.hom_ext
    · rw [← Category.assoc, hl, Category.assoc, show l' ≫ w = u from sq'.inl_desc _ _ _, hu]
    · rw [← Category.assoc, hr, Category.assoc, show r' ≫ w = v from sq'.inr_desc _ _ _, hv]
  refine le_antisymm ?_ (sup_le (Ideal.map_le_iff_le_comap.mpr ?_) (Ideal.map_le_iff_le_comap.mpr ?_))
  · intro x hx
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change (CommRingCat.ofHom q).hom x = 0
    rw [← he]
    change w.hom (p.hom x) = 0
    rw [RingHom.mem_ker.mp hx, map_zero]
  · intro x hx
    change (l ≫ p).hom x = 0
    rw [hl]
    change l'.hom (i.hom x) = 0
    rw [RingHom.mem_ker.mp hx, map_zero]
  · intro x hx
    change (r ≫ p).hom x = 0
    rw [hr]
    change r'.hom (j.hom x) = 0
    rw [RingHom.mem_ker.mp hx, map_zero]

end HodgeAtoms
