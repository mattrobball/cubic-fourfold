module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.common_cover
public import HodgeAtoms.Nodes.«def».stack_layer.edidin_graham_relative_mixed_spaces.induced_diagram
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.lift_with_cells

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms
attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "St" Z:max => StackInGroupoids.toSchPseudofunctor Z

/-- For two maps from Z to stacks over Q whose maps to the classifying stack
factor through two parameter stacks, the comparison of the two classifying maps
on Z through Q. -/
def pastedClassifyingCell {Z Z₁ Z₂ Q A C₁ C₂ : SchPseudofunctor.{0}}
    {g₁ : Z ⟶ Z₁} {g₂ : Z ⟶ Z₂} {f₁ : Z₁ ⟶ Q} {f₂ : Z₂ ⟶ Q} {q : Q ⟶ A}
    {z₁ : Z₁ ⟶ C₁} {z₂ : Z₂ ⟶ C₂} {c₁ : C₁ ⟶ A} {c₂ : C₂ ⟶ A}
    (m₁ : f₁ ≫ q ≅ z₁ ≫ c₁) (χ : g₁ ≫ f₁ ≅ g₂ ≫ f₂) (m₂ : f₂ ≫ q ≅ z₂ ≫ c₂) :
    (g₁ ≫ z₁) ≫ c₁ ≅ (g₂ ≫ z₂) ≫ c₂ :=
  Bicategory.associator g₁ z₁ c₁ ≪≫ Bicategory.whiskerLeftIso g₁ m₁.symm ≪≫
    (Bicategory.associator g₁ f₁ q).symm ≪≫ Bicategory.whiskerRightIso χ q ≪≫
    Bicategory.associator g₂ f₂ q ≪≫ Bicategory.whiskerLeftIso g₂ m₂ ≪≫
    (Bicategory.associator g₂ z₂ c₂).symm

/-- The pasted comparison of classifying maps at a point. -/
theorem pastedClassifyingCell_app {Z Z₁ Z₂ Q A C₁ C₂ : SchPseudofunctor.{0}}
    {g₁ : Z ⟶ Z₁} {g₂ : Z ⟶ Z₂} {f₁ : Z₁ ⟶ Q} {f₂ : Z₂ ⟶ Q} {q : Q ⟶ A}
    {z₁ : Z₁ ⟶ C₁} {z₂ : Z₂ ⟶ C₂} {c₁ : C₁ ⟶ A} {c₂ : C₂ ⟶ A}
    (m₁ : f₁ ≫ q ≅ z₁ ≫ c₁) (χ : g₁ ≫ f₁ ≅ g₂ ≫ f₂) (m₂ : f₂ ≫ q ≅ z₂ ≫ c₂) (V x) :
    cellAt (pastedClassifyingCell m₁ χ m₂).hom V x =
      cellAt m₁.inv V ((g₁.app V).toFunctor.obj x) ≫
        (q.app V).toFunctor.map (cellAt χ.hom V x) ≫
        cellAt m₂.hom V ((g₂.app V).toFunctor.obj x) := by
  have h : 𝟙 _ ≫ cellAt m₁.inv V ((g₁.app V).toFunctor.obj x) ≫ 𝟙 _ ≫
      (q.app V).toFunctor.map (cellAt χ.hom V x) ≫ 𝟙 _ ≫
      cellAt m₂.hom V ((g₂.app V).toFunctor.obj x) ≫ 𝟙 _ =
      cellAt m₁.inv V ((g₁.app V).toFunctor.obj x) ≫
        (q.app V).toFunctor.map (cellAt χ.hom V x) ≫
        cellAt m₂.hom V ((g₂.app V).toFunctor.obj x) := by
    simp only [Category.id_comp, Category.comp_id]
  exact h

/-- On the common space of two stable pairs, the comparison over the classifying
stack of the two classifying maps, through the given stack. -/
def commonClassifyingCell {K : Type} [Field K] {t : ℕ} {Q : StackOver (Spec (CommRingCat.of K))}
    (q : StackOver.Hom Q (quotientStackOver
      (Grp.X (TauCeti.SplitTorus.groupScheme K (ULift.{0} (Fin t))))
      (Over.mk (𝟙 (Spec (CommRingCat.of K)))))) {v d : ℤ}
    (a c : EdidinGrahamStablePair (K := K) t v d) :
    (((a.commonFst c q).left ≫ (StackOver.twoFibreProductSnd q a.classifying).left) ≫
        a.classifying.left : St (a.common c q).X ⟶ St (quotientStackOver
          (Grp.X (TauCeti.SplitTorus.groupScheme K (ULift.{0} (Fin t))))
          (Over.mk (𝟙 (Spec (CommRingCat.of K))))).X) ≅
      ((a.commonSnd c q).left ≫ (StackOver.twoFibreProductSnd q c.classifying).left) ≫
        c.classifying.left :=
  pastedClassifyingCell (twoFibreProductComm.{0, 1} q.left a.classifying.left)
    (twoFibreProductComm.{0, 1} (a.toQuotient q).left (c.toQuotient q).left)
    (twoFibreProductComm.{0, 1} q.left c.classifying.left)

/-- The comparison of the two classifying maps at a point of the common space. -/
theorem commonClassifyingCell_app {K : Type} [Field K] {t : ℕ}
    {Q : StackOver (Spec (CommRingCat.of K))}
    (q : StackOver.Hom Q (quotientStackOver
      (Grp.X (TauCeti.SplitTorus.groupScheme K (ULift.{0} (Fin t))))
      (Over.mk (𝟙 (Spec (CommRingCat.of K)))))) {v d : ℤ}
    (a c : EdidinGrahamStablePair (K := K) t v d) (V x) :
    cellAt (commonClassifyingCell q a c).hom V x =
      cellAt (twoFibreProductComm.{0, 1} q.left a.classifying.left).inv V
          (((a.commonFst c q).left.app V).toFunctor.obj x) ≫
        (q.left.app V).toFunctor.map (cellAt (twoFibreProductComm.{0, 1}
          (a.toQuotient q).left (c.toQuotient q).left).hom V x) ≫
        cellAt (twoFibreProductComm.{0, 1} q.left c.classifying.left).hom V
          (((a.commonSnd c q).left.app V).toFunctor.obj x) :=
  pastedClassifyingCell_app _ _ _ V x

end HodgeAtoms
