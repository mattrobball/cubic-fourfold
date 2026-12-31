module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.pseudofunctor_is_stack_iff_forget
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
public import Mathlib.CategoryTheory.Sites.Over
public import StacksCore.CategoryTheory.FiberedInGroupoidsEquiv
public import StacksFrontier.CategoryTheory.Bicategory.CoGrothendieckInverseImage
public import StacksFrontier.CategoryTheory.FiberedCategory.HomLift
public import StacksFrontier.CategoryTheory.Sites.Descent.CoGrothendieckStack
public import StacksFrontier.CategoryTheory.Sites.Gerbe.Equivalence
public import StacksFrontier.CategoryTheory.Sites.Gerbe.EquivalenceStack
public import StacksFrontier.CategoryTheory.Sites.Stack.StackBridge
public import StacksFrontier.CategoryTheory.Sites.Stack.StackBridge.ReverseEffective
public import StacksFrontier.CategoryTheory.TwoFibreProduct.OverFunctoriality
public import TauCeti.CategoryTheory.FiberedCategory.Grothendieck

public section

open CategoryTheory AlgebraicGeometry Opposite

namespace HodgeAtoms.Stack

/-- Transport of the groupoid-fibre and stack conditions along an equivalence of total
categories over the base. -/
theorem normalSmallSliceStack
    {Base : Scheme.{0}}
    (G : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{0, 1})
    (Y : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{1, 2})
    (e : G.CoGrothendieck ≌ Y.CoGrothendieck)
    (hover : e.functor ⋙ Pseudofunctor.CoGrothendieck.forget Y =
      Pseudofunctor.CoGrothendieck.forget G)
    (hY : ∀ U : (Over Base)ᵒᵖ, IsGroupoid (Y.obj ⟨U⟩))
    (hStk : Y.IsStack (Scheme.fppfTopology.over Base)) :
    (∀ U : (Over Base)ᵒᵖ, IsGroupoid (G.obj ⟨U⟩)) ∧
      G.IsStack (Scheme.fppfTopology.over Base) := by
  let Q : Y.CoGrothendieck ⥤ Over Base :=
    Pseudofunctor.CoGrothendieck.forget Y
  haveI : ∀ U : Over Base, IsGroupoid (Y.obj ⟨op U⟩) := fun U => hY (op U)
  have hYfibT : Functor.IsFiberedInGroupoids (Pseudofunctor.CoGrothendieck.forget Y) :=
    Pseudofunctor.CoGrothendieck.isFiberedInGroupoids_forget
  have hQFib : (Stacks.CategoryTheory.Functor.IsFiberedInGroupoids Q) :=
    Stacks.CategoryTheory.Functor.IsFiberedInGroupoids.iff_isFibered_and_fiber_isGroupoid.mpr
      ((CategoryTheory.Functor.isFiberedInGroupoids_iff _).mp hYfibT)
  have hGGrp : ∀ U : (Over Base)ᵒᵖ, IsGroupoid (G.obj ⟨U⟩) := by
    intro U
    let U' := U.unop
    change IsGroupoid (G.obj ⟨op U'⟩)
    refine ⟨fun {X Y} f => ?_⟩
    let Ff : (⟨U', X⟩ : G.CoGrothendieck) ⟶ ⟨U', Y⟩ :=
      Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.vertHom G U' f
    have hGvert : (Pseudofunctor.CoGrothendieck.forget G).IsHomLift (𝟙 U') Ff := by
      apply CategoryTheory.IsHomLift.of_fac' _ _ _ rfl rfl
      rfl
    rw [← hover] at hGvert
    have hQvert : Q.IsHomLift (𝟙 U') (e.functor.map Ff) :=
      (Stacks.CategoryTheory.Functor.isHomLift_comp_iff e.functor Q (𝟙 U') Ff).mp hGvert
    have hIso1 : IsIso (e.functor.map Ff) :=
      hQFib.isIso_of_isHomLift_id _ hQvert
    haveI : IsIso (e.functor.map Ff) := hIso1
    have hIso2 : IsIso Ff := isIso_of_reflects_iso Ff e.functor
    haveI : IsIso Ff := hIso2
    have hIso3 : IsIso Ff.fiber :=
      Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.isIso_fiber_of_isIso Ff
    change IsIso (f ≫ (G.mapId ⟨op U'⟩).inv.toNatTrans.app Y) at hIso3
    haveI : IsIso (f ≫ (G.mapId ⟨op U'⟩).inv.toNatTrans.app Y) := hIso3
    exact IsIso.of_isIso_comp_right f
      ((G.mapId ⟨op U'⟩).inv.toNatTrans.app Y)
  haveI : ∀ U : Over Base, IsGroupoid (G.obj ⟨op U⟩) := fun U => hGGrp (op U)
  have hGfibT : Functor.IsFiberedInGroupoids (Pseudofunctor.CoGrothendieck.forget G) :=
    Pseudofunctor.CoGrothendieck.isFiberedInGroupoids_forget
  have hGFib : (Stacks.CategoryTheory.Functor.IsFiberedInGroupoids (Pseudofunctor.CoGrothendieck.forget G)) :=
    Stacks.CategoryTheory.Functor.IsFiberedInGroupoids.iff_isFibered_and_fiber_isGroupoid.mpr
      ((CategoryTheory.Functor.isFiberedInGroupoids_iff _).mp hGfibT)
  have hQStk : (Stacks.CategoryTheory.Functor.IsStack Q)
      (Scheme.fppfTopology.over Base) :=
    (HodgeAtoms.Stack.pseudofunctor_isStack_iff_forget Y _).mp hStk
  obtain ⟨eOver⟩ := Stacks.StacksRepresentableCFG.nonempty_isEquivalenceOver_of_isEquivalence
    hGFib hQFib _ hover (by infer_instance)
  have hQStkG : (Stacks.CategoryTheory.Functor.IsStackInGroupoids Q)
      (Scheme.fppfTopology.over Base) :=
    hQStk.isStackInGroupoids hQFib
  have hGStkG : (Stacks.CategoryTheory.Functor.IsStackInGroupoids (Pseudofunctor.CoGrothendieck.forget G))
      (Scheme.fppfTopology.over Base) :=
    (Stacks.CategoryTheory.Functor.IsStackInGroupoids.iff_of_isEquivalenceOver hover eOver).mpr
      hQStkG
  have hGStk : (Stacks.CategoryTheory.Functor.IsStack (Pseudofunctor.CoGrothendieck.forget G))
      (Scheme.fppfTopology.over Base) :=
    Stacks.CategoryTheory.Functor.isStack_of_isStackInGroupoids hGStkG
  exact ⟨hGGrp, (HodgeAtoms.Stack.pseudofunctor_isStack_iff_forget G _).mpr hGStk⟩

end HodgeAtoms.Stack
