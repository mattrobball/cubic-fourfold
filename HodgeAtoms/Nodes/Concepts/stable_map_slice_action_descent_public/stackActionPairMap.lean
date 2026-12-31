module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_descent_public.stackActionPair
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.total_proj

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Limits Opposite
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Bicategory MonObj
open CategoricalPullback

namespace HodgeAtoms

universe u r




/-- Pair a stack arrow with two presentations of the same group point. -/
def stackActionPairMap {S : Scheme.{u}} (T : Grp (Over S)) (M : StackOver S)
    (V : LocallyDiscrete Scheme.{u}ᵒᵖ)
    {a b : M.X.toSchPseudofunctor.obj V} (φ : a ⟶ b)
    (ga : (yonedaGrp.obj T).obj (op (Over.mk (M.str a))))
    (gb : (yonedaGrp.obj T).obj (op (Over.mk (M.str b))))
    (h : (ga : Over.mk (M.str a) ⟶ T.X).left = (gb : Over.mk (M.str b) ⟶ T.X).left) :
    stackActionPair T M V a ga ⟶ stackActionPair T M V b gb where
  fst := eqToHom (congrArg (fun (g : V.as.unop ⟶ T.X.left) => ULift.up (Discrete.mk g)) h)
  snd := φ
  w := Discrete.hom_eq













end HodgeAtoms
