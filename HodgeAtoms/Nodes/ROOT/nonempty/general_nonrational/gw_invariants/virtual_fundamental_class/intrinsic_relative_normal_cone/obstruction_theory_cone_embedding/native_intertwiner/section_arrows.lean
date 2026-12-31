module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.native_intertwines
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_pointed_action_pullback_private.helpers_0
import StacksFrontier.CategoryTheory.Bicategory.CoGrothendieckInverseImageDescent

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Stack Limits TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max


open Pseudofunctor.CoGrothendieck (map mapCompIso)
open HodgeAtoms.Cones
set_option quotPrecheck false

local notation "fibre(" Z ", " T ")" => (Z).toSchPseudofunctor.obj ⟨op T⟩
local notation "atTest(" φ ", " T ")" => ((φ).app ⟨op T⟩).toFunctor
local notation "pullScalar(" A ", " q ", " p ", " f ", " c ", " x ")" =>
  scalarActionPullbackAt q p (A).action f c ((A).restrictSection f c) x

/-- A commuting square in a total category whose vertical sides lie in fibres gives the square of
fibre components. -/
theorem coGrothendieck_fiber_square.{w, x} {C : Type*} [Category* C]
    (E : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{w, x}) {T' T : C} (f : T' ⟶ T)
    {a' b' : E.obj ⟨op T'⟩} {a b : E.obj ⟨op T⟩} (m' : a' ⟶ b') (m : a ⟶ b)
    (k : b' ⟶ (E.map f.op.toLoc).toFunctor.obj b) (l : a' ⟶ (E.map f.op.toLoc).toFunctor.obj a)
    (h : (Pseudofunctor.CoGrothendieck.ι E T').map m' ≫
        (⟨f, k⟩ : (Pseudofunctor.CoGrothendieck.ι E T').obj b' ⟶
          (Pseudofunctor.CoGrothendieck.ι E T).obj b) =
      (⟨f, l⟩ : (Pseudofunctor.CoGrothendieck.ι E T').obj a' ⟶
          (Pseudofunctor.CoGrothendieck.ι E T).obj a) ≫
        (Pseudofunctor.CoGrothendieck.ι E T).map m) :
    m' ≫ k = l ≫ (E.map f.op.toLoc).toFunctor.map m := by
  rw [Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.ι_map_comp_eq,
    Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.comp_ι_map_eq] at h
  obtain ⟨_, h⟩ := (Pseudofunctor.CoGrothendieck.Hom.ext_iff _ _).mp h
  exact (h.trans (Category.comp_id _))

end HodgeAtoms.Stack
