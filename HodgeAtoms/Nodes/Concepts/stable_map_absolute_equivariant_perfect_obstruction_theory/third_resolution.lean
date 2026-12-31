module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.cotangent_tower_comparison
public import StacksFrontier.Cotangent.Resolution

public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicTopology
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
open PresheafCotangent
universe u
set_option backward.isDefEq.respectTransparency false

/-- At each object the evaluated simplicial algebra is a polynomial resolution of the augmented algebra in the sense of Tag 08QI. -/
@[blueprint "HodgeAtoms.Stack.SectionwisePolynomialResolution"]
def SectionwisePolynomialResolution {E : Type u} [SmallCategory E]
    {P R : Eᵒᵖ ⥤ CommRingCat.{u}} (b : P ⟶ R)
    (Z : SimplicialObject (Over (Under.mk b))) : Prop :=
  ∀ U : Eᵒᵖ,
    let F : Under P ⥤ CommAlgCat.{u} (P.obj U) :=
      Under.post ((evaluation _ _).obj U) ⋙ (commAlgCatEquivUnder (P.obj U)).inverse
    let B := F.obj (Under.mk b)
    let W := Z ⋙ Over.post F
    let ε : W ⋙ Over.forget B ⟶ (Functor.const _).obj B := {
      app n := (W.obj n).hom
      naturality := fun _ _ θ => (Over.w (W.map θ)).trans (Category.comp_id _).symm }
    Stacks.CommAlgCat.IsResolution (P.obj U) B (W ⋙ Over.forget B) ε

end HodgeAtoms.Stack
