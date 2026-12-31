module
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.marked_conjugation
public section
open CategoryTheory Opposite
namespace HodgeAtoms

/-- A comparison at marked points gives a chart arrow whose projected label
is the prescribed loop transported to the actual endpoints. -/
theorem markedChartArrowWitness {C D H : Type*} [Category* C] [Category* D] [Category* H]
    (Φ : Cᵒᵖ ⥤ H) (P : C ⥤ D)
    {x y x' y' u v : C} {s t z : D} {X Y : H}
    (ex : x = x') (ey : y = y') (i : x' ≅ u) (j : y' ≅ v)
    (a : u ⟶ v) (g : z ⟶ z) (b : Φ.obj (op x) ⟶ X) (d : Φ.obj (op y) ⟶ Y)
    (l : Φ.obj (op u) ≅ X) (r : Φ.obj (op v) ≅ Y) (f : Y ⟶ X)
    (hl : l.hom = Φ.map (eqToIso ex ≪≫ i).hom.op ≫ b)
    (hr : r.hom = Φ.map (eqToIso ey ≪≫ j).hom.op ≫ d)
    (hf : f = r.inv ≫ Φ.map a.op ≫ l.hom)
    (hi : ∃ h, P.map i.hom = eqToHom h) (hj : ∃ h, P.map j.hom = eqToHom h)
    (ha : ∃ h h', P.map a = eqToHom h ≫ g ≫ eqToHom h')
    {M : Type*} (π : M → (s ⟶ t))
    (lift : ∀ h : x ⟶ y, Φ.map h.op ≫ b = d ≫ f →
      ∃ m : M, ∃ (p : s = P.obj x) (q : t = P.obj y),
        π m = eqToHom p ≫ P.map h ≫ eqToHom q.symm) :
    ∃ m : M, ∃ h h', π m = eqToHom h ≫ g ≫ eqToHom h' := by
  have sq := markedChartConjugation Φ (eqToIso ex ≪≫ i) (eqToIso ey ≪≫ j) a b d l r hl hr f hf
  obtain ⟨m,p,q,hm⟩ := lift _ sq
  obtain ⟨h,h',hh⟩ := markedArrowConjugation P ex ey i j a g hi hj ha p q
  exact ⟨m,h,h',hm.trans hh⟩

end HodgeAtoms
