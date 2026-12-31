module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.third_resolution
import all HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.third_resolution

public noncomputable section
open CategoryTheory CategoryTheory.Limits
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
open PresheafCotangent
universe u
set_option backward.isDefEq.respectTransparency false

/-- Sectionwise resolution means the polynomial and trivial Kan conditions on the evaluated augmentation. -/
@[blueprint "HodgeAtoms.Stack.sectionwisePolynomialResolution_iff"]
theorem sectionwisePolynomialResolution_iff {E : Type u} [SmallCategory E]
    {P R : Eᵒᵖ ⥤ CommRingCat.{u}} (b : P ⟶ R)
    (Z : SimplicialObject (Over (Under.mk b))) :
    SectionwisePolynomialResolution b Z ↔
  ∀ U : Eᵒᵖ,
    let F : Under P ⥤ CommAlgCat.{u} (P.obj U) :=
      Under.post ((evaluation _ _).obj U) ⋙ (commAlgCatEquivUnder (P.obj U)).inverse
    let B := F.obj (Under.mk b)
    let W := Z ⋙ Over.post F
    let ε : W ⋙ Over.forget B ⟶ (Functor.const _).obj B := {
      app n := (W.obj n).hom
      naturality := fun _ _ θ => (Over.w (W.map θ)).trans (Category.comp_id _).symm }
    Stacks.CommAlgCat.IsResolution (P.obj U) B (W ⋙ Over.forget B) ε := Iff.rfl

end HodgeAtoms.Stack
