module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.AlgebraicGeometry.Topologies.Fppf
public import StacksFrontier.AlgebraicGeometry.Stacks.AlgebraicStack
public import StacksFrontier.AlgebraicGeometry.Stacks.SeparationAxioms
public import StacksFrontier.AlgebraicGeometry.Spaces.UniversallyClosed
import StacksFrontier.AlgebraicGeometry.Spaces.ProperMorphismProperty
import StacksFrontier.AlgebraicGeometry.Stacks.RelativePropertyRelocalize

public section

open CategoryTheory Opposite AlgebraicGeometry

namespace HodgeAtoms.Stack.StacksBridge

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Properness over `S` of the structure morphism of an algebraic space over `U`, read over `S`,
does not change when the algebraic space over `U` is replaced by an isomorphic one. -/
@[blueprint "def.stack_layer.stacks_bridge.separated_isom_points.space_isProper_algebraicSpaceMap_iff_of_iso"]
theorem space_isProper_algebraicSpaceMap_iff_of_iso (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) (U : Stacks.AlgebraicGeometry.BigFppfOver B S hS)
    {F G : (Stacks.AlgebraicGeometry.BigFppfOver B U.left.obj U.left.property)ᵒᵖ ⥤ Type u}
    (hF : Stacks.AlgebraicGeometry.IsAlgebraicSpace B U.left.obj U.left.property F)
    (hG : Stacks.AlgebraicGeometry.IsAlgebraicSpace B U.left.obj U.left.property G) (e : F ≅ G) :
    Stacks.AlgebraicGeometry.Space.IsProper B S hS (Stacks.AlgebraicGeometry.algebraicSpaceMap B S hS U
        ((Stacks.AlgebraicGeometry.spacesOverSmallerBaseFunctor B U.left.obj S U.left.property hS U.hom).obj
          ⟨F, hF⟩)).hom ↔
      Stacks.AlgebraicGeometry.Space.IsProper B S hS (Stacks.AlgebraicGeometry.algebraicSpaceMap B S hS U
        ((Stacks.AlgebraicGeometry.spacesOverSmallerBaseFunctor B U.left.obj S U.left.property hS U.hom).obj
          ⟨G, hG⟩)).hom := by
  show Stacks.AlgebraicGeometry.Space.properProperty B S hS (Stacks.AlgebraicGeometry.algebraicSpaceMap B S hS U
        ((Stacks.AlgebraicGeometry.spacesOverSmallerBaseFunctor B U.left.obj S U.left.property hS U.hom).obj
          ⟨F, hF⟩)) ↔
      Stacks.AlgebraicGeometry.Space.properProperty B S hS (Stacks.AlgebraicGeometry.algebraicSpaceMap B S hS U
        ((Stacks.AlgebraicGeometry.spacesOverSmallerBaseFunctor B U.left.obj S U.left.property hS U.hom).obj
          ⟨G, hG⟩))
  haveI : (Stacks.AlgebraicGeometry.Space.properProperty B S hS).RespectsIso :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  rw [Stacks.AlgebraicGeometry.Stack.prop_algebraicSpaceMap_iff B S hS
      (Stacks.AlgebraicGeometry.Space.properProperty B S hS) U F hF,
    Stacks.AlgebraicGeometry.Stack.prop_algebraicSpaceMap_iff B S hS
      (Stacks.AlgebraicGeometry.Space.properProperty B S hS) U G hG]
  have hφ : (Stacks.CategoryTheory.OverShriek.relocalizePresheafFunctor U.hom).map e.hom ≫
        Stacks.CategoryTheory.OverShriek.relocalizeToYoneda U.hom G =
      Stacks.CategoryTheory.OverShriek.relocalizeToYoneda U.hom F :=
    Stacks.CategoryTheory.OverShriek.relocalizePresheafFunctor_map_comp_relocalizeToYoneda U.hom e.hom
  rw [← hφ]
  haveI : IsIso (ObjectProperty.homMk
        (X := (⟨(Stacks.CategoryTheory.OverShriek.relocalizePresheafFunctor U.hom).obj F,
            Stacks.AlgebraicGeometry.isAlgebraicSpace_viewOver B U.left.obj S U.left.property hS U.hom F hF⟩ :
          Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS))
        (Y := (⟨(Stacks.CategoryTheory.OverShriek.relocalizePresheafFunctor U.hom).obj G,
            Stacks.AlgebraicGeometry.isAlgebraicSpace_viewOver B U.left.obj S U.left.property hS U.hom G hG⟩ :
          Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS))
        ((Stacks.CategoryTheory.OverShriek.relocalizePresheafFunctor U.hom).map e.hom)) :=
    (ObjectProperty.isoMk
      (fun F : (Stacks.AlgebraicGeometry.BigFppfOver B S hS)ᵒᵖ ⥤ Type u => Stacks.AlgebraicGeometry.IsAlgebraicSpace B S hS F)
      (X := (⟨(Stacks.CategoryTheory.OverShriek.relocalizePresheafFunctor U.hom).obj F,
          Stacks.AlgebraicGeometry.isAlgebraicSpace_viewOver B U.left.obj S U.left.property hS U.hom F hF⟩ :
        Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS))
      (Y := (⟨(Stacks.CategoryTheory.OverShriek.relocalizePresheafFunctor U.hom).obj G,
          Stacks.AlgebraicGeometry.isAlgebraicSpace_viewOver B U.left.obj S U.left.property hS U.hom G hG⟩ :
        Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS))
      ((Stacks.CategoryTheory.OverShriek.relocalizePresheafFunctor U.hom).mapIso e)).isIso_hom
  refine (Stacks.AlgebraicGeometry.Space.properProperty B S hS).cancel_left_of_respectsIso
    (ObjectProperty.homMk
      (X := (⟨(Stacks.CategoryTheory.OverShriek.relocalizePresheafFunctor U.hom).obj F,
          Stacks.AlgebraicGeometry.isAlgebraicSpace_viewOver B U.left.obj S U.left.property hS U.hom F hF⟩ :
        Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS))
      (Y := (⟨(Stacks.CategoryTheory.OverShriek.relocalizePresheafFunctor U.hom).obj G,
          Stacks.AlgebraicGeometry.isAlgebraicSpace_viewOver B U.left.obj S U.left.property hS U.hom G hG⟩ :
        Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS))
      ((Stacks.CategoryTheory.OverShriek.relocalizePresheafFunctor U.hom).map e.hom))
    (ObjectProperty.homMk
      (X := (⟨(Stacks.CategoryTheory.OverShriek.relocalizePresheafFunctor U.hom).obj G,
          Stacks.AlgebraicGeometry.isAlgebraicSpace_viewOver B U.left.obj S U.left.property hS U.hom G hG⟩ :
        Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS))
      (Y := (⟨yoneda.obj U, Stacks.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS U⟩ : Stacks.AlgebraicGeometry.AlgebraicSpaces B S hS))
      (Stacks.CategoryTheory.OverShriek.relocalizeToYoneda U.hom G))

end HodgeAtoms.Stack.StacksBridge
