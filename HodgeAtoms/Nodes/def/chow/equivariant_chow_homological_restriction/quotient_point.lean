module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test
public import HodgeAtoms.Nodes.«def».stack_layer.geometric_point
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_public.stackActionQuotient
import HodgeAtoms.Nodes.«def».chow.stack_points_empty_of_no_geometric_point
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_map_square
import Mathlib.AlgebraicGeometry.ResidueField

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r : ℕ}

local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))

/-- A stack with a torus action has a geometric point when its quotient has one. -/
theorem nonempty_geometricPoint_of_quotient (V : AffineEquivariantDMStack k r)
    (h : Nonempty (GeometricPoint (stackActionQuotient Tgrp V.stack V.action).X)) :
    Nonempty (GeometricPoint V.toStackOver.X) := by
  obtain ⟨z⟩ := h
  let := z.instField
  let T := Spec (CommRingCat.of z.K)
  obtain ⟨_, _, -, hl⟩ := stackActionQuotientMap_unit_isTwoCartesian Tgrp V.stack V.stack
    V.action V.action (𝟙 _)
  obtain ⟨W, g, -, -, hg, y, -⟩ := hl T ((z.point.app ⟨op T⟩).toFunctor.obj ⟨⟨𝟙 T⟩⟩)
  obtain ⟨w, -⟩ := g.surjective (Classical.arbitrary T)
  let i := W.fromSpecResidueField w
  by_contra hn
  exact (stackPoints_isEmpty_of_not_nonempty_geometricPoint V.toStackOver.X hn).false
    (StackPoints.mk (X := V.toStackOver.X)
      ⟨Spec (W.residueField w), ⟨W.residueField w, Field.toIsField _, ⟨Iso.refl _⟩⟩,
        (V.toStackOver.X.toSchPseudofunctor.map i.op.toLoc).toFunctor.obj y⟩)

end HodgeAtoms.Stack
