module

public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.equivariant_cover
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at.api

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- In a 2-Cartesian square of stacks, a point of the upper right corner maps to a point
in the image of the lower left corner exactly when it comes from the apex. -/
theorem stackPointsMap_mem_range_iff_of_isTwoCartesian {P A B C : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom P A) (q : StackInGroupoids.Hom P B)
    (f : StackInGroupoids.Hom A C) (g : StackInGroupoids.Hom B C)
    (sq : IsTwoCartesian p q f g) (x : StackPoints A) :
    stackPointsMap f x ∈ Set.range (stackPointsMap g) ↔ x ∈ Set.range (stackPointsMap p) := by
  constructor
  · rintro ⟨y, hy⟩
    exact mem_range_stackPointsMap_of_isTwoCartesian (isTwoCartesian_swap sq) y x hy
  · rintro ⟨z, hz⟩
    obtain ⟨sq', hapex, hfst, hsnd⟩ := sq
    refine ⟨stackPointsMap q z, ?_⟩
    have h1 := congrFun
      (stackPointsMap_comp_of_iso p f (q.vcomp g)
        (TwoCartesianSquareAt.mk sq' hapex hfst hsnd).comm) z
    have h2 := congrFun
      (stackPointsMap_comp_of_iso q g (q.vcomp g) (Iso.refl _)) z
    simp only [Function.comp_apply] at h1 h2
    rw [h2, ← h1, hz]

end HodgeAtoms.Stack
