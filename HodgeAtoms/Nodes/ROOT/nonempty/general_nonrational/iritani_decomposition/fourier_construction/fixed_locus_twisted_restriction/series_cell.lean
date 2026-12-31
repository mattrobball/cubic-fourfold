module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arm_data
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.slice_of_stack_over_hom_lift
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.slice_of_stack_over_hom_lift.api

public section

set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms.Stack

set_option quotPrecheck false
local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
local notation "St" => StackInGroupoids.toSchPseudofunctor

/-- At a test stack over `F`, the slice map of a morphism over the base has the same values, up to
an isomorphism, as any map isomorphic to the morphism. -/
theorem bigJFixed_series_cell {S : Scheme.{0}} {F H : FppfSliceStack S} {Q : StackOver S}
    (ζ : StackOver.Hom Q (OnBase F)) (k : StackOver.Hom (OnBase F) (OnBase H))
    (g : StackInGroupoids.Hom (OnBase F).X (OnBase H).X)
    (h : Nonempty Cell((OnBase F).X,(OnBase H).X;k.left,g)) :
    Nonempty Cell(Q.X,(OnBase H).X;
      (@CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _ ζ
        (StackOver.ofSliceMap F.property.1 H.property.1 F.property.2 H.property.2
          (sliceMapOfStackOverHom (F := F) (H := H) k))).left, ζ.left.vcomp g) := by
  obtain ⟨c⟩ := ofSliceMap_sliceMapOfStackOverHom_iso (F := F) (H := H) (f := k)
  obtain ⟨d⟩ := h
  exact ⟨Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) ζ.left (c ≪≫ d)⟩

/-- At a test stack over `F` with a map to a fixed component, the equivariant inclusion of the
component agrees with the slice map of the component followed by its evaluation. -/
theorem bigJFixed_series_arm_cell {F : FppfSliceStack (Spec (CommRingCat.of ℂ))} {r : ℕ}
    {U : AffineEquivariantDMStack ℂ r} {D : StackOver (Spec (CommRingCat.of ℂ))}
    {ev : StackOver.Hom D U.toStackOver} {c : ConnectedComponents (StackPoints D.X)}
    (I : FixedComponentLocalizationInclusion U ev c) {Q : StackOver (Spec (CommRingCat.of ℂ))}
    (ζ : StackOver.Hom Q (OnBase F)) (a : StackOver.Hom (OnBase F) (OnBase I.stack)) :
    let T := TauCeti.SplitTorus.groupScheme ℂ (ULift.{0} (Fin r))
    let cmp := fun {A B C : StackOver (Spec (CommRingCat.of ℂ))} (f : StackOver.Hom A B)
      (g : StackOver.Hom B C) => @CategoryStruct.comp (Over (schemeStack _)) inferInstance _ _ _ f g
    let i₀ := (coherentActionUnderlyingMap T I.stack
      (trivialCoherentAction (yonedaGrp.obj T) I.stack.val) U.stack U.action I.equivariant).left
    Nonempty Cell(Q.X,(OnBase U.stack).X;(cmp ζ a).left.vcomp i₀,
      (cmp ζ (StackOver.ofSliceMap F.property.1 U.stack.property.1 F.property.2 U.stack.property.2
        (sliceMapOfStackOverHom (F := F) (H := U.stack) (cmp (cmp a I.component) ev)))).left) := by
  intro T cmp i₀
  let i := coherentActionUnderlyingMap T I.stack
    (trivialCoherentAction (yonedaGrp.obj T) I.stack.val) U.stack U.action I.equivariant
  have e := I.overEvaluation
  have h₁ : (cmp (cmp a I.component) ev).left = (cmp a (cmp I.component ev)).left :=
    congrArg Over.Hom.left
      (@Category.assoc (Over (schemeStack (Spec (CommRingCat.of ℂ)))) inferInstance _ _ _ _ a I.component ev)
  have h₂ : (cmp (cmp ζ a) i).left = (cmp ζ (cmp a i)).left :=
    congrArg Over.Hom.left
      (@Category.assoc (Over (schemeStack (Spec (CommRingCat.of ℂ)))) inferInstance _ _ _ _ ζ a i)
  obtain ⟨d⟩ := bigJFixed_series_cell ζ (H := U.stack) (cmp (cmp a I.component) ev) (a.left.vcomp i₀)
    ⟨eqToIso h₁ ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) a.left e.symm⟩
  exact ⟨eqToIso h₂ ≪≫ d.symm⟩

end HodgeAtoms.Stack
