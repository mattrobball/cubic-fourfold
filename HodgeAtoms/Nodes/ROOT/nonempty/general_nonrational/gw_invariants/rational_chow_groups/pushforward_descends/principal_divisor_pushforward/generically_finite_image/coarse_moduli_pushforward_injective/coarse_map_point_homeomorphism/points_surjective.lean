module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Field.Defs
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.coarse_moduli_space_dm_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.stack_points_map_continuous
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import HodgeAtoms.Nodes.def.stack_layer.spec_of_field.api
import HodgeAtoms.Nodes.def.stack_layer.presheaf_pseudofunctor
import HodgeAtoms.Nodes.«def».chow.stack_points.api.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.geometric_point_bijection.api
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

@[blueprint "coarse_map_point_homeomorphism_points_surjective"]
theorem coarseMap_pointsBijective_surjective {K : Type u} [Field K]
    {Z : StackOver (Spec (CommRingCat.of K))}
    (hZ : IsDeligneMumford Z.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Z ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Z)
    (M : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))))
    (π : StackOver.Hom Z (StackOver.ofAlgSpace M))
    (hCoarse : coarseModuliSpaceDMStack Z hZ.1 hZ.2.1 hZ.2.2 M.left π.left) :
    Function.Surjective (Classical.choose (stackPoints_map_continuous π.left)) := by
  classical
  intro q
  refine StackPoints.ind ?_ q
  intro a
  obtain ⟨K, hK, ⟨e⟩⟩ := (IsSpecOfField.iff a.S).mp a.isSpecOfField
  let k := (K : Type u)
  letI : Field k := hK.toField
  let L := AlgebraicClosure k
  letI : Field L := inferInstance
  letI : IsAlgClosed L := AlgebraicClosure.isAlgClosed k
  let SL := Spec (CommRingCat.of L)
  let i : SL ⟶ Spec K := Spec.map (CommRingCat.ofHom (algebraMap k L))
  let j : SL ⟶ a.S := i ≫ e.inv
  let hSL : IsSpecOfField SL := IsSpecOfField.ofSpec (CommRingCat.of L) (Field.toIsField L)
  let xL := ((StackOver.ofAlgSpace M).toOver.left.toSchPseudofunctor.map j.op.toLoc).toFunctor.obj a.x
  obtain ⟨zObj, hc⟩ := hCoarse.2.exists_obj L (pt M.left.obj xL)
  let xM := (π.left.app (.mk (op SL))).toFunctor.obj zObj
  have hx : pt M.left.obj xM = pt M.left.obj xL := by
    simpa [xM] using hc
  let xM' := ((StackOver.ofAlgSpace M).toOver.left.toSchPseudofunctor.map
    (𝟙 SL).op.toLoc).toFunctor.obj xM
  have hx' : pt M.left.obj xM' = pt M.left.obj xL := by
    change pt M.left.obj
      (((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} M.left.obj).map (𝟙 SL).op.toLoc).toFunctor.obj xM) = _
    rw [pt_map (F := M.left.obj) (g := 𝟙 SL) (M := xM)]
    simpa using hx
  have subM : ∀ {A B : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} M.left.obj).obj (.mk (op SL))}
      (f g : A ⟶ B), f = g := fun f g => Subsingleton.elim f g
  have hIso : xM' ≅ xL := by
    exact ⟨homOfEq M.left.obj hx', homOfEq M.left.obj hx'.symm, subM _ _, subM _ _⟩
  let m : StackFieldPoint (StackOver.ofAlgSpace M).toOver.left.toSchPseudofunctor := ⟨SL, hSL, xM⟩
  have hEq : StackPoints.mk m = StackPoints.mk a := by
    exact StackPoints.mk_eq_of_pullback_iso hSL a.isSpecOfField hSL (𝟙 SL) j hIso
  let z : StackFieldPoint Z.toOver.left.toSchPseudofunctor := ⟨SL, hSL, zObj⟩
  have hmap := (Classical.choose_spec (stackPoints_map_continuous π.left)).2 z
  have hEq' : (Quot.mk _ m : StackPoints (StackOver.ofAlgSpace M).toOver.left) = StackPoints.mk a :=
    (StackPoints.mk_eq_quot_mk m).symm.trans hEq
  refine ⟨Quot.mk _ z, ?_⟩
  have hmap' : Classical.choose (stackPoints_map_continuous π.left) (Quot.mk _ z) =
      Quot.mk _ m := by
    simpa [z, m, xM] using hmap
  exact hmap'.trans hEq'

end HodgeAtoms.Stack
