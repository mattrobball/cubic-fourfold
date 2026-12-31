module
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.section_iso
public section
open CategoryTheory Opposite
namespace HodgeAtoms

/-- Chart evaluation along a section of a family of labels is natural
when the marked comparisons intertwine restriction along every arrow. -/
theorem markedLabelFamilyIso {C D H : Type*} [Category* C] [Category* D] [Category* H]
    (Φ : Cᵒᵖ ⥤ H) (U : Dᵒᵖ ⥤ C) (N : D ⥤ H)
    (K : H → Type*) (R : ∀ y, K y → K y → Type*)
    (x : ∀ y, K y → C)
    (map : ∀ y {k l : K y}, R y k l → (x y k ⟶ x y l))
    (push : ∀ {y y' : H}, (y ⟶ y') → K y → K y')
    (e : ∀ {y y' : H} (f : y ⟶ y') (k : K y), x y k ⟶ x y' (push f k))
    (b : ∀ y (k : K y), Φ.obj (op (x y k)) ⟶ y)
    (hl : ∀ y {k l : K y} (m : R y k l), Φ.map (map y m).op ≫ b y k = b y l)
    (hq : ∀ {y y' : H} (f : y ⟶ y') (k : K y),
      Φ.map (e f k).op ≫ b y k ≫ f = b y' (push f k))
    (he : ∀ {y y' : H} (f : y ⟶ y') (k : K y), IsIso (e f k))
    (k : ∀ z, K (N.obj z))
    (i : ∀ z, x (N.obj z) (k z) ≅ U.obj (op z))
    (hb : ∀ z, IsIso (b (N.obj z) (k z)))
    (hh : ∀ {z w : D} (f : z ⟶ w), Nonempty (R (N.obj w) (k w) (push (N.map f) (k z))))
    (h : ∀ {z w : D} (f : z ⟶ w) (m : R (N.obj w) (k w) (push (N.map f) (k z))),
      (i w).hom ≫ U.map f.op ≫ (i z).inv ≫ e (N.map f) (k z) = map (N.obj w) m) :
    ∃ c : U.rightOp ⋙ Φ ≅ N, ∀ z, c.hom.app z = Φ.map (i z).hom.op ≫ b (N.obj z) (k z) := by
  refine markedComparisonsNatIso Φ U N (fun z => x (N.obj z) (k z)) i
    (fun z => b (N.obj z) (k z)) hb ?_
  intro z w f
  obtain ⟨m⟩ := hh f
  exact ⟨_, e (N.map f) (k z), map (N.obj w) m, he _ _, h f m,
    (hl _ m).trans (hq _ _).symm⟩
end HodgeAtoms
