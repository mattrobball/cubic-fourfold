module
public import Mathlib.CategoryTheory.CommSq
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.label_family
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.chart_witness
public section
open CategoryTheory Opposite
namespace HodgeAtoms

/-- Component squares for chart evaluation along a section commute
when the marked comparisons intertwine restriction along every arrow. -/
theorem markedLabelFamilyComponents {C D H : Type*} [Category* C] [Category* D] [Category* H]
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
    ∃ c : U.rightOp ⋙ Φ ≅ N, ∀ z, CommSq (Φ.map (i z).hom.op) (c.hom.app z)
      (b (N.obj z) (k z)) (𝟙 (N.obj z)) := by
  obtain ⟨c,hc⟩ := markedLabelFamilyIso Φ U N K R x map push e b hl hq he k i hb hh h
  exact ⟨c, fun z => ⟨(hc z).symm.trans (Category.comp_id _).symm⟩⟩

/-- A comparison at marked points gives a chart arrow whose projected label
is the prescribed loop transported to the actual endpoints. -/
theorem markedChartSquareWitness {C D H : Type*} [Category* C] [Category* D] [Category* H]
    (Φ : Cᵒᵖ ⥤ H) (P : C ⥤ D)
    {x y u v : C} {s t z : D} {X Y : H}
    (i : x ≅ u) (j : y ≅ v)
    (a : u ⟶ v) (g : z ⟶ z) (b : Φ.obj (op x) ⟶ X) (d : Φ.obj (op y) ⟶ Y)
    (l : Φ.obj (op u) ≅ X) (r : Φ.obj (op v) ≅ Y) (f : Y ⟶ X)
    (hl : CommSq (Φ.map i.hom.op) l.hom b (𝟙 X))
    (hr : CommSq (Φ.map j.hom.op) r.hom d (𝟙 Y))
    (hf : CommSq r.hom (Φ.map a.op) f l.hom)
    (hi : ∃ h, P.map i.hom = eqToHom h) (hj : ∃ h, P.map j.hom = eqToHom h)
    (ha : ∃ h h', P.map a = eqToHom h ≫ g ≫ eqToHom h')
    {M : Type*} (π : M → (s ⟶ t))
    (lift : ∀ h : x ⟶ y, CommSq (Φ.map h.op) d b f →
      ∃ m : M, ∃ (p : s = P.obj x) (q : t = P.obj y),
        π m = eqToHom p ≫ P.map h ≫ eqToHom q.symm) :
    ∃ m : M, ∃ h h', π m = eqToHom h ≫ g ≫ eqToHom h' := by
  refine markedChartArrowWitness Φ P rfl rfl i j a g b d l r f ?_ ?_ ?_ hi hj ha π
    (fun h w => lift h ⟨w⟩)
  · simpa using hl.w.symm
  · simpa using hr.w.symm
  · rw [← hf.w, Iso.inv_hom_id_assoc]
end HodgeAtoms
