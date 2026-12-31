module
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.coherentActionUnderlyingMap.api
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.total.api
public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

set_option quotPrecheck false
local notation "St" => StackInGroupoids.toSchPseudofunctor

open CategoryTheory.Pseudofunctor (CoGrothendieck)
local notation "cm(" x ")" => CoGrothendieck.map x

local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2

/-- Restrict the equivariant arrow to identity labels and compare on total categories
after pullback to a test stack. -/
theorem bigJFixed_loop_underlying {S : Scheme.{0}} (T : Grp (Over S))
    (X : FppfSliceStack S) (A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val)
    (Y : FppfSliceStack S) (B : CoherentGroupPresheafAction (yonedaGrp.obj T) Y.val)
    (α : A.action ⟶ B.action) {W Q : StackInGroupoids.{0}}
    (j : St W ⟶ St Q) (p : St Q ⟶ St (OnBase X).X) :
    let i := coherentActionUnderlyingMap T X A Y B α
    ∃ l : X.val ⟶ Y.val,
      l ≍ (yonedaGrp.obj T).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft α ∧
      cm(j ≫ p ≫ i.left) ⋙ sliceExtensionTotalComparison Y.val =
        (cm(j ≫ p) ⋙ sliceExtensionTotalComparison X.val) ⋙ cm(l) := by
  intro i
  unfold i
  rw [coherentActionUnderlyingMap_eq]
  let l : X.val ⟶ Y.val := A.restrict ▸ B.restrict ▸
    (yonedaGrp.obj T).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft α
  refine ⟨l,?_,?_⟩
  · have h {F G F₁ G₁ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1}}
        (u : F₁ = F) (v : G₁ = G) (a : F₁ ⟶ G₁) : (show F ⟶ G from u ▸ v ▸ a) ≍ a := by
      subst F G
      rfl
    exact h A.restrict B.restrict ((yonedaGrp.obj T).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft α)
  · erw [CoGrothendieck.map_comp_eq,CoGrothendieck.map_comp_eq p,
      CoGrothendieck.map_comp_eq j p, CategoryTheory.Functor.assoc,
      CategoryTheory.Functor.assoc, StackOver.ofSliceMap_total_eq]
    rfl
end HodgeAtoms.Stack
