module

public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.stackActionQuotientProjection
public import StacksFrontier.CategoryTheory.Sites.Descent.IsStack.Defs
public import StacksFrontier.CategoryTheory.Sites.Stack.InheritedSite
import all HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.stackActionQuotientProjection
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.coherentEquivariantMapsFunctor
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice
import HodgeAtoms.Nodes.Concepts.coherent_equivariant_map_fibre_groupoid
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.groupoid
import TauCeti.CategoryTheory.FiberedCategory.Grothendieck
import StacksFrontier.CategoryTheory.FiberedInGroupoids.Comp
import StacksCore.CategoryTheory.FiberedInGroupoidsEquiv
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice_is_stack
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.pseudofunctor_is_stack_iff_forget
import StacksFrontier.CategoryTheory.Sites.InheritedTopology.StackOverStack.IsStack
import StacksFrontier.AlgebraicGeometry.Stacks.Localization.InheritedTopology

public section

open CategoryTheory CategoryTheory.Functor Opposite AlgebraicGeometry
open scoped Bicategory MonObj

universe u

namespace HodgeAtoms.Stack

/-- The projection from equivariant torsor maps has groupoid fibres when the action does. -/
theorem stackActionQuotientProjection_fibres_groupoid {S : Scheme.{u}} (G : Grp (Over S))
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩)) :
    ∀ U, IsGroupoid ((stackActionQuotientProjection G A).Fiber U) := by
  let T : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1} :=
    quotientSlice G.X (Over.mk (𝟙 S))
  let P : LocallyDiscrete T.CoGrothendieckᵒᵖ ⥤ᵖ Cat.{u + 1, u + 1} :=
    (((torsorTotalSpace G).op ⋙ coherentEquivariantMapsFunctor G A).toPseudofunctor.comp
    (𝟭 Cat.{u + 1, u + 1}).toPseudofunctor')
  have hT : ∀ U : Over S, IsGroupoid (T.obj ⟨op U⟩) := by
    intro U
    change IsGroupoid (QuotientStackObj G.X (Over.mk (𝟙 S)) U)
    infer_instance
  have hP : ∀ Q : T.CoGrothendieck, IsGroupoid (P.obj ⟨op Q⟩) := by
    intro Q
    change IsGroupoid (CoherentEquivariantMaps G A ((torsorTotalSpace G).obj Q))
    exact coherentEquivariantMapFibreGroupoid G A hF _
  letI : ∀ U : Over S, IsGroupoid (T.obj ⟨op U⟩) := hT
  letI : ∀ Q : T.CoGrothendieck, IsGroupoid (P.obj ⟨op Q⟩) := hP
  have h1 : (Pseudofunctor.CoGrothendieck.forget P).IsFiberedInGroupoids := inferInstance
  have h2 : (Pseudofunctor.CoGrothendieck.forget T).IsFiberedInGroupoids := inferInstance
  have hs1 : Stacks.CategoryTheory.Functor.IsFiberedInGroupoids
      (Pseudofunctor.CoGrothendieck.forget P) :=
    Stacks.CategoryTheory.Functor.IsFiberedInGroupoids.iff_isFibered_and_fiber_isGroupoid.mpr
      ((Functor.isFiberedInGroupoids_iff _).mp h1)
  have hs2 : Stacks.CategoryTheory.Functor.IsFiberedInGroupoids
      (Pseudofunctor.CoGrothendieck.forget T) :=
    Stacks.CategoryTheory.Functor.IsFiberedInGroupoids.iff_isFibered_and_fiber_isGroupoid.mpr
      ((Functor.isFiberedInGroupoids_iff _).mp h2)
  have hs := Stacks.CategoryTheory.Functor.IsFiberedInGroupoids.comp _ _ hs1 hs2
  exact hs.fiber_isGroupoid

/-- Descent for equivariant maps over torsors implies descent for the total projection. -/
theorem stackActionQuotientProjection_isStack_of_relative {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom]
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
    (h : let T : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1} :=
        quotientSlice G.X (Over.mk (𝟙 S))
      let P : LocallyDiscrete T.CoGrothendieckᵒᵖ ⥤ᵖ Cat.{u + 1, u + 1} :=
        (((torsorTotalSpace G).op ⋙ coherentEquivariantMapsFunctor G A).toPseudofunctor.comp
        (𝟭 Cat.{u + 1, u + 1}).toPseudofunctor')
      Stacks.CategoryTheory.Functor.IsStack (Pseudofunctor.CoGrothendieck.forget P)
        (Stacks.CategoryTheory.Functor.inheritedTopology
          (Pseudofunctor.CoGrothendieck.forget T) (Scheme.fppfTopology.{u}.over S))) :
    Stacks.CategoryTheory.Functor.IsStack (stackActionQuotientProjection G A)
      (Scheme.fppfTopology.{u}.over S) := by
  let T : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1} :=
    quotientSlice G.X (Over.mk (𝟙 S))
  let P : LocallyDiscrete T.CoGrothendieckᵒᵖ ⥤ᵖ Cat.{u + 1, u + 1} :=
    (((torsorTotalSpace G).op ⋙ coherentEquivariantMapsFunctor G A).toPseudofunctor.comp
    (𝟭 Cat.{u + 1, u + 1}).toPseudofunctor')
  have ht0 : T.IsStack (Scheme.fppfTopology.{u}.over S) :=
    quotientSlice_isStack G.X (Over.mk (𝟙 S))
  have ht : Stacks.CategoryTheory.Functor.IsStack (Pseudofunctor.CoGrothendieck.forget T)
      (Scheme.fppfTopology.{u}.over S) :=
    (pseudofunctor_isStack_iff_forget T (Scheme.fppfTopology.{u}.over S)).1 ht0
  have hi : Stacks.CategoryTheory.Functor.IsInheritedTopology.{u + 1}
      (Pseudofunctor.CoGrothendieck.forget T) (Scheme.fppfTopology.{u}.over S)
      (Stacks.CategoryTheory.Functor.inheritedTopology
        (Pseudofunctor.CoGrothendieck.forget T) (Scheme.fppfTopology.{u}.over S)) :=
    Stacks.CategoryTheory.Functor.isInheritedTopology_inheritedTopology
      (Pseudofunctor.CoGrothendieck.forget T) (Scheme.fppfTopology.{u}.over S)
  exact (Stacks.CategoryTheory.Functor.isStack_comp_of_isInheritedTopology ht hi h).1

/-- The projection of a morphism of equivariant torsor maps is the projection of its
base arrow. -/
theorem stackActionQuotientProjection_map_base {S : Scheme.{u}} (G : Grp (Over S))
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
    {x y : StackActionQuotientTotal G A} (φ : x ⟶ y) :
    (stackActionQuotientProjection G A).map φ =
      (Pseudofunctor.CoGrothendieck.forget (quotientSlice G.X (Over.mk (𝟙 S)))).map φ.base := by
  rfl

end HodgeAtoms.Stack
