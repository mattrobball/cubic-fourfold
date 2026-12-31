module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.Concepts.quotient_slice_forget_torsor_comparison
import HodgeAtoms.Nodes.Concepts.quotient_classifying_slice_extension_comparison
public import HodgeAtoms.Nodes.def.stack_layer.stack_action_quotient_slice_map

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

private theorem combineTorsorMarkings {D C T S' : Type*}
    [Category* D] [Category* C] [Category* T] [Category* S']
    (c : D ⥤ C) (b : C ⥤ S') (p : T ⥤ S') (L : D ⥤ T) (K F : C ⥤ T)
    (hi : ∃ i : K ≅ F, ∀ y, p.IsHomLift (𝟙 (b.obj y)) (i.hom.app y))
    (hj : ∃ j : L ≅ c ⋙ K, ∀ x, p.IsHomLift (𝟙 (b.obj (c.obj x))) (j.hom.app x)) :
    ∃ e : L ≅ c ⋙ F, ∀ x, p.IsHomLift (𝟙 (b.obj (c.obj x))) (e.hom.app x) := by
  obtain ⟨i, hi⟩ := hi
  obtain ⟨j, hj⟩ := hj
  refine ⟨j ≪≫ Functor.isoWhiskerLeft c i, fun x => ?_⟩
  exact @IsHomLift.comp_of_lift_id _ _ _ _ p _ _ _ _ (j.hom.app x)
    (i.hom.app (c.obj x)) (hj x) (hi (c.obj x))

attribute [local irreducible] quotientSlice stackActionQuotientSlicePresentation
set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- On total categories the quotient's actual classifying map forgets the
equivariant functor and retains its torsor. The identification lies over
the identity in the scheme slice at every test. -/
@[blueprint "stack_action_quotient_forget_torsor_marking"]
theorem stackActionQuotientForgetTorsorMarking {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (X : FppfSliceStack S) (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val) :
    let P := stackActionQuotientSlicePresentation G X A
    let H := quotientSlice G.X (Over.mk (𝟙 S))
    let q := stackActionQuotientForget G X A
    let f : sliceExtension P.1 ⟶ sliceExtension H := q.left
    let c := sliceExtensionTotalComparison P.1
    let forget := Pseudofunctor.CoGrothendieck.forget H
    ∃ e : Pseudofunctor.CoGrothendieck.map f ⋙ sliceExtensionTotalComparison H ≅
        c ⋙ P.2.val.functor ⋙ Pseudofunctor.CoGrothendieck.forget _,
      ∀ x, forget.IsHomLift (𝟙 (c.obj x).base) (e.hom.app x) := by
  intro P H q f c forget
  exact combineTorsorMarkings c (Pseudofunctor.CoGrothendieck.forget P.1) forget
    (Pseudofunctor.CoGrothendieck.map f ⋙ sliceExtensionTotalComparison H)
    (Pseudofunctor.CoGrothendieck.map (stackActionQuotientSliceForget G X A))
    (P.2.val.functor ⋙ Pseudofunctor.CoGrothendieck.forget _)
    (quotientSliceForgetTorsorComparison G X A) (quotientClassifyingSliceExtensionComparison G X A)

end HodgeAtoms.Stack
