module
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.unit_chart.api
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.component_squares
public section
open AlgebraicGeometry CategoryTheory Opposite HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- Transport an isomorphism of opposite section diagrams along a marked chart. -/
theorem rightOpWhiskerSquare {C D H B : Type*} [Category* C] [Category* D] [Category* H] [Category* B]
    (Φ : Cᵒᵖ ⥤ H) (U : Dᵒᵖ ⥤ C) (N : D ⥤ H)
    (c : U.rightOp ⋙ Φ ≅ N) (a b : B ⥤ D) (δ : a.op ⋙ U ≅ b.op ⋙ U) :
    ∃ α : b ⋙ N ≅ a ⋙ N, ∀ z, CommSq (c.hom.app (b.obj z))
      (Φ.map (δ.hom.app (op z)).op) (α.hom.app z) (c.hom.app (a.obj z)) := by
  obtain ⟨α,hα⟩ := rightOpWhiskerIso Φ U N c a b δ
  refine ⟨α, fun z => ⟨?_⟩⟩
  rw [hα, Iso.hom_inv_id_app_assoc]

section
open Pseudofunctor
variable {B : Type*} [Category* B] {F : LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat}
  {x y z w : F.CoGrothendieck}

/-- Read a triangle of total arrows using the category structure supplied by the category. -/
theorem coGrotMarkedPair (a : x ⟶ y) (b : y ⟶ z) (c : x ⟶ z) (h : a ≫ b = c) :
    @CategoryStruct.comp _ (Category.toCategoryStruct (obj := F.CoGrothendieck)) _ _ _ a b = c := h

/-- Read a three-arrow factorization using the category instance on the total category. -/
theorem coGrotMarkedTriple (a : x ⟶ y) (b : y ⟶ z) (c : z ⟶ w) (d : x ⟶ w)
    (h : a ≫ b ≫ c = d) :
    @CategoryStruct.comp _ (Category.toCategoryStruct (obj := F.CoGrothendieck)) _ _ _ a
      (@CategoryStruct.comp _ (Category.toCategoryStruct (obj := F.CoGrothendieck)) _ _ _ b c) = d := h

/-- A commuting square in a total category gives equality of the two composites of total arrows. -/
theorem coGrotMarkedSquare (a : x ⟶ y) (b : x ⟶ z) (c : y ⟶ w) (d : z ⟶ w)
    (h : CommSq a b c d) : a ≫ c = b ≫ d := h.w
end

end HodgeAtoms
