module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Triangulated.Pretriangulated
public import Mathlib.CategoryTheory.Preadditive.Biproducts

public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
namespace HodgeAtoms

/-- A distinguished triangle whose first map is a pair and whose second map is a difference can be
moved along isomorphisms of the four objects. -/
theorem exists_biprod_triangle {A T : Type*} [Category* A] [Preadditive A] [HasBinaryBiproducts A]
    [Category* T] [Preadditive T] [HasZeroObject T] [HasShift T ℤ]
    [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T] [HasBinaryBiproducts T]
    (G : A ⥤ T) [G.Additive] {X L R Z : A} {a : X ⟶ L} {b : X ⟶ R} {c : L ⟶ Z} {d : R ⟶ Z}
    (h : ∃ δ, Triangle.mk (G.map (biprod.lift a b)) (G.map (biprod.desc c d)) δ ∈ distTriang T)
    {X' L' R' Z' : T} (i : G.obj X ≅ X') (j : G.obj L ≅ L') (k : G.obj R ≅ R') (m : G.obj Z ≅ Z')
    {a' : X' ⟶ L'} {b' : X' ⟶ R'} {c' : L' ⟶ Z'} {d' : R' ⟶ Z'}
    (ha : G.map a ≫ j.hom = i.hom ≫ a') (hb : G.map b ≫ k.hom = i.hom ≫ b')
    (hc : G.map c ≫ m.hom = j.hom ≫ c') (hd : G.map d ≫ m.hom = k.hom ≫ d') :
    ∃ δ, Triangle.mk (biprod.lift a' b') (biprod.desc c' d') δ ∈ distTriang T := by
  obtain ⟨δ, hδ⟩ := h
  have := preservesBinaryBiproducts_of_preservesBinaryProducts G
  refine ⟨m.inv ≫ δ ≫ i.hom⟦(1 : ℤ)⟧', isomorphic_distinguished _ hδ _
    (Triangle.isoMk _ _ i.symm (biprod.mapIso j.symm k.symm ≪≫ (G.mapBiprod L R).symm) m.symm
      ?_ ?_ ?_)⟩
  · have ha' : i.inv ≫ G.map a = a' ≫ j.inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, ← ha, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    have hb' : i.inv ≫ G.map b = b' ≫ k.inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, ← hb, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    dsimp only [Triangle.mk_mor₁, Iso.symm_hom, Iso.trans_hom, biprod.mapIso_hom]
    rw [← cancel_mono (G.mapBiprod L R).hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    apply biprod.hom_ext
    · simp [← Functor.map_comp, ha']
    · simp [← Functor.map_comp, hb']
  · have hc' : j.inv ≫ G.map c = c' ≫ m.inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, ← hc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    have hd' : k.inv ≫ G.map d = d' ≫ m.inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, ← hd, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    dsimp only [Triangle.mk_mor₂, Iso.symm_hom, Iso.trans_hom, biprod.mapIso_hom]
    apply biprod.hom_ext'
    · simp [← Functor.map_comp, hc']
    · simp [← Functor.map_comp, hd']
  · simp [← Functor.map_comp]

/-- **Triangle of a difference.** Let two epimorphisms `a` and `b` have composites `a ≫ c` and `b ≫ d`
equal to `z`, and let the pair of `a` and `b` and the difference of `c` and `d` form a distinguished
triangle in `T`. If `a`, `b`, `z` correspond to maps `a'`, `b'`, `z'` of `T`, then the pair of `a'` and `b'`
and the difference of any two maps carrying `a'` and `b'` to `z'` form a distinguished triangle. -/
theorem exists_glued_difference_triangle {A T : Type*} [Category* A] [Preadditive A] [HasBinaryBiproducts A]
    [Category* T] [Preadditive T] [HasZeroObject T] [HasShift T ℤ]
    [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T] [HasBinaryBiproducts T]
    (G : A ⥤ T) [G.Additive] [G.Full] [G.Faithful] {X L R Z : A} {a : X ⟶ L} {b : X ⟶ R} {z : X ⟶ Z}
    [Epi a] [Epi b] {c : L ⟶ Z} {d : R ⟶ Z} (hac : a ≫ c = z) (hbd : b ≫ d = z)
    (h : ∃ δ, Triangle.mk (G.map (biprod.lift a b)) (G.map (biprod.desc c (-d))) δ ∈ distTriang T)
    {X' L' R' Z' : T} (i : G.obj X ≅ X') (j : G.obj L ≅ L') (k : G.obj R ≅ R') (m : G.obj Z ≅ Z')
    {a' : X' ⟶ L'} {b' : X' ⟶ R'} {z' : X' ⟶ Z'} (c' : L' ⟶ Z') (d' : R' ⟶ Z')
    (ha : G.map a ≫ j.hom = i.hom ≫ a') (hb : G.map b ≫ k.hom = i.hom ≫ b')
    (hz : G.map z ≫ m.hom = i.hom ≫ z') (hc : a' ≫ c' = z') (hd : b' ≫ d' = z') :
    ∃ δ, Triangle.mk (biprod.lift a' b') (biprod.desc c' (-d')) δ ∈ distTriang T := by
  have key : ∀ {P : A} {P' : T} (p : X ⟶ P) [Epi p] (q : P ⟶ Z) (n : G.obj P ≅ P') (p' : X' ⟶ P')
      (q' : P' ⟶ Z'), p ≫ q = z → G.map p ≫ n.hom = i.hom ≫ p' → p' ≫ q' = z' →
      G.map q ≫ m.hom = n.hom ≫ q' := by
    intro P P' p _ q n p' q' hpq hn hpq'
    obtain ⟨t, ht⟩ := G.map_surjective (n.hom ≫ q' ≫ m.inv)
    have hpt : p ≫ t = z := by
      apply G.map_injective
      rw [G.map_comp, ht, reassoc_of% hn, reassoc_of% hpq', ← reassoc_of% hz, Iso.hom_inv_id,
        Category.comp_id]
    have hqt : q = t := by rw [← cancel_epi p, hpq, hpt]
    rw [hqt, ht, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  refine exists_biprod_triangle G h i j k m ha hb (key a c j a' c' hac ha hc) ?_
  rw [G.map_neg, Preadditive.neg_comp, Preadditive.comp_neg, key b d k b' d' hbd hb hd]

end HodgeAtoms
