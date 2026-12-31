module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.terminal_embedding
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.cone_arrow_descent
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.terminal_pullback
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.terminal_arrow

public section
open CategoryTheory Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open Pseudofunctor.CoGrothendieck
universe u

theorem regularSpecialization_centreArrow {Y' Y Z W : StackInGroupoids.{u}}
    {t : StackInGroupoids.Hom W Y'} {i : StackInGroupoids.Hom Y' Y}
    {w : StackInGroupoids.Hom W Z} {g : StackInGroupoids.Hom Z Y}
    (B : map w ⋙ map g ≅ map t ⋙ map i) (hB : ∀ x, (B.inv.app x).base = 𝟙 _)
    {j : W.toSchPseudofunctor.CoGrothendieck} {j₀ : Y'.toSchPseudofunctor.CoGrothendieck}
    {z : Z.toSchPseudofunctor.CoGrothendieck} {y : Y.toSchPseudofunctor.CoGrothendieck}
    (β : (map w).obj j ⟶ z) (β₀ : (map i).obj j₀ ⟶ y) [Mono β₀.base]
    (term : Nonempty (IsTerminal (CostructuredArrow.mk β₀)))
    (k : (map g).obj z ⟶ y)
    (r : j.base ⟶ j₀.base) (hr : r ≫ β₀.base = β.base ≫ k.base) :
    ∃ h : (map t).obj j ⟶ j₀, h.base = r ∧
      (map i).map h ≫ β₀ = B.inv.app j ≫ (map g).map β ≫ k := by
  obtain ⟨h,eq,_⟩ := (terminal_arrow_iff β₀).mp term ((map t).obj j)
    (B.inv.app j ≫ (map g).map β ≫ k)
  refine ⟨h,(cancel_mono β₀.base).mp ?_,eq⟩
  have H : h.base ≫ β₀.base = (B.inv.app j).base ≫ β.base ≫ k.base :=
    congrArg (fun f => f.base) eq
  rw [hB] at H
  exact H.trans ((Category.id_comp (show j.base ⟶ y.base from β.base ≫ k.base)).trans hr.symm)
end HodgeAtoms.Stack
