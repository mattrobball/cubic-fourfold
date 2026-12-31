module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_diagram_public.TorusFixedDiagram
import HodgeAtoms.Nodes.«def».stack_layer.homotopy_fixed_fiber.restrict_full.api
import HodgeAtoms.Nodes.«def».stack_layer.torus_reparametrizations_public.refine_lift.api

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms

/-- Passing to shrunk morphism types preserves fullness. -/
private theorem shrinkHoms_conj_full.{w, v₁, v₂, u₁, u₂} {E₁ : Type u₁} {E₂ : Type u₂}
    [Category.{v₁} E₁] [Category.{v₂} E₂] [LocallySmall.{w} E₁] [LocallySmall.{w} E₂]
    (R : E₁ ⥤ E₂) [R.Full] :
    ((ShrinkHoms.equivalence.{w} E₁).inverse ⋙ R ⋙
      (ShrinkHoms.equivalence.{w} E₂).functor).Full := by
  infer_instance

/-- The refinement transitions of the homotopy fixed stack diagram are full on every fibre. -/
@[blueprint "torus_fixed_refinement_open_closed_slice_full"]
theorem torusFixedRefinement_sliceFull
    {S : Scheme.{u}} {T : Grp (Over S)}
    (X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val)
    (D : TorusFixedDiagram X A) {i j : TorusReparametrizations T} (a : i ⟶ j)
    (U : (Over S)ᵒᵖ) :
    ((D.diagram.map ⟨a⟩).hom.app ⟨U⟩).toFunctor.Full := by
  obtain ⟨U⟩ := U
  have := X.property.2
  have : X.val.IsPrestack (Scheme.fppfTopology.over S) := inferInstance
  have hfull : (HomotopyFixedFiber.restrict i.overTarget (TorusReparametrizations.refine a)
      j.overTarget (TorusReparametrizations.refine_overTarget a) A (𝟙 U)).Full :=
    HomotopyFixedFiber.restrict_full _ _ _ _ A X.property.1
      (J := Scheme.fppfTopology.over S)
      (fun s => TorusReparametrizations.exists_refine_lift a s) U
  have transport : ∀ {C₁ C₂ D₁ D₂ : Cat.{u, u + 1}} (_ : C₁ = D₁) (_ : C₂ = D₂)
      (f : C₁ ⟶ C₂) (g : D₁ ⟶ D₂), HEq f g → g.toFunctor.Full → f.toFunctor.Full := by
    intro C₁ C₂ D₁ D₂ h₁ h₂ f g h hg
    subst h₁ h₂
    obtain rfl := eq_of_heq h
    exact hg
  refine transport (D.fiber_eq i U) (D.fiber_eq j U) _ _ (D.refine a U) ?_
  have := hfull
  have : (HomotopyFixedFiber.evaluate i.overTarget A U).Faithful :=
    homotopyFixedFiber_evaluate_faithful _ A X.property.1 U
  have : LocallySmall.{u} (HomotopyFixedFiber i.overTarget A U) :=
    locallySmall_of_faithful (HomotopyFixedFiber.evaluate i.overTarget A U)
  have : (HomotopyFixedFiber.evaluate j.overTarget A U).Faithful :=
    homotopyFixedFiber_evaluate_faithful _ A X.property.1 U
  have : LocallySmall.{u} (HomotopyFixedFiber j.overTarget A U) :=
    locallySmall_of_faithful (HomotopyFixedFiber.evaluate j.overTarget A U)
  exact shrinkHoms_conj_full _

end HodgeAtoms
