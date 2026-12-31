module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.boundary_heart

public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
namespace HodgeAtoms.Stack

/-- The actions on two pieces and on their common section determine the
action on the boundary of the signed normalization sequence. -/
theorem bigJFixed_boundary_pairing {C D : Type*} [Category* C] [Category* D]
    [HasShift C ℤ] [HasShift D ℤ] [Preadditive C] [HasZeroObject C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [HasBinaryBiproducts C]
    (H : C ⥤ C) [H.CommShift ℤ] [H.IsTriangulated] (F : C ⥤ D) [F.CommShift ℤ]
    (e : H ⋙ F ≅ F) [NatTrans.CommShift e.hom ℤ]
    {X L R Z : C} {a : X ⟶ L} {b : X ⟶ R} {c : L ⟶ Z} {d : R ⟶ Z} {u : X ⟶ Z}
    {δ : Z ⟶ X⟦(1 : ℤ)⟧}
    (h : Triangle.mk (biprod.lift a b) (biprod.desc c (-d)) δ ∈ distTriang C)
    (hac : a ≫ c = u) (hbd : b ≫ d = u)
    (x : X ⟶ H.obj X) (l : L ⟶ H.obj L) (r : R ⟶ H.obj R) (z : Z ⟶ H.obj Z)
    (ha : a ≫ l = x ≫ H.map a) (hb : b ≫ r = x ≫ H.map b) (hu : u ≫ z = x ≫ H.map u)
    (hl : ∀ f g : L ⟶ H.obj Z, a ≫ f = a ≫ g → f = g)
    (hr : ∀ f g : R ⟶ H.obj Z, b ≫ f = b ≫ g → f = g)
    (hz : ∀ f : X⟦(1 : ℤ)⟧ ⟶ H.obj Z, f = 0) :
    (F.map δ ≫ (F.commShiftIso 1).hom.app X) ≫ (F.map x ≫ e.hom.app X)⟦(1 : ℤ)⟧' =
      (F.map z ≫ e.hom.app Z) ≫ F.map δ ≫ (F.commShiftIso 1).hom.app X := by
  have hc : c ≫ z = l ≫ H.map c := hl _ _ (by
    rw [← Category.assoc,hac,hu,← Category.assoc,ha,Category.assoc,← H.map_comp,hac])
  have hd : d ≫ z = r ≫ H.map d := hr _ _ (by
    rw [← Category.assoc,hbd,hu,← Category.assoc,hb,Category.assoc,← H.map_comp,hbd])
  refine bigJFixed_boundary_lift H F e h x
    (biprod.desc (l ≫ H.map biprod.inl) (r ≫ H.map biprod.inr)) z ?_ ?_ hz
  · rw [biprod.lift_desc, ← Category.assoc, ← Category.assoc b, ha,hb,
      Category.assoc, Category.assoc, ← Preadditive.comp_add, ← H.map_comp, ← H.map_comp,
      ← H.map_add]
    congr 2
    ext <;> simp
  · ext
    · rw [biprod.inl_desc_assoc,biprod.inl_desc_assoc,hc,Category.assoc,← H.map_comp,
        biprod.inl_desc]
    · rw [biprod.inr_desc_assoc,biprod.inr_desc_assoc,Preadditive.neg_comp,hd,Category.assoc,
        ← H.map_comp,biprod.inr_desc,H.map_neg,Preadditive.comp_neg]

end HodgeAtoms.Stack
