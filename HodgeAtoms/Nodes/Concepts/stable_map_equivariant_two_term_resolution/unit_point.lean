module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.move_iso
public import HodgeAtoms.Nodes.Concepts.coherent_action_realization.from_labelled.api
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_class
import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_descent
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.faces_support
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.api
import StacksFrontier.CategoryTheory.Limits.FilteredColimitCatTwoFibreProduct

public noncomputable section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck (map)
open HodgeAtoms.Stack
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory MonObj Pseudofunctor.StrongTrans
namespace HodgeAtoms
universe u
set_option backward.isDefEq.respectTransparency false
variable {S : Scheme.{u}} {T : Grp (Over S)}
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u,u+1}}
    (hG : ∀ X : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨X⟩))
    (hs : F.IsStack (Scheme.fppfTopology.over S))
    (act : StrictSliceGroupAction T F)

/-- The group point extracted from the unit section of a stack action on a slice extension is the identity. -/
theorem frameUnitGroupPoint
    (a : DmStackGroupAction (G := T.X) (StackOver.ofSlice F hG hs).X (StackOver.ofSlice F hG hs).toBase) :
    let M := StackOver.ofSlice F hG hs
    let Z := (groupSchemeActionProduct T.X M).X.toSchPseudofunctor
    let q := groupSchemeActionProjectionPseudofunctor T.X M
    let P := map q ⋙ sliceExtensionTotalComparison F
    let t : ∀ z : Z.CoGrothendieck, (yonedaGrp.obj T).obj (op (P.obj z).base) :=
      fun z => sliceExtensionActionGroupPoint hG hs z.base z.fiber
    ∀ x : M.X.toSchPseudofunctor.CoGrothendieck, t ((map a.unitMap).obj x) = 1 := by
  intro M Z q P t x
  have hpair : (a.unitMap.app ⟨op x.base⟩).toFunctor.obj x.fiber =
      stackActionPair T (StackOver.ofSlice F hG hs) ⟨op x.base⟩ x.fiber 1 := by
    have hsnd : ((a.unitMap.app ⟨op x.base⟩).toFunctor.obj x.fiber).snd = x.fiber := by
      have h := congrArg (fun k => (k.app ⟨op x.base⟩).toFunctor.obj x.fiber) a.unitMap_snd
      exact h
    have hone : (1 : (yonedaGrp.obj T).obj (op (Over.mk (SliceExtension.g x.fiber)))).left =
        SliceExtension.g x.fiber ≫ (Over.forget S).map (η[T.X]) := rfl
    have hbase : (((StackOver.ofSlice F hG hs).toBase.app ⟨op x.base⟩).toFunctor.obj
        x.fiber).down.as = SliceExtension.g x.fiber := rfl
    have hdown : (((a.unitMap.app ⟨op x.base⟩).toFunctor.obj x.fiber).fst).down.as =
        (1 : (yonedaGrp.obj T).obj (op (Over.mk (SliceExtension.g x.fiber)))).left := by
      have h := congrArg (fun k : StackInGroupoids.Hom (StackOver.ofSlice F hG hs).X
          (schemeStack T.X.left) =>
        (((k.app ⟨op x.base⟩).toFunctor.obj x.fiber).down.as)) a.unitMap_fst
      rw [vcomp_schemeStack_point, vcomp_schemeStack_point, schemeStackMap_point_down_as] at h
      rw [hone, ← hbase]
      exact h
    refine Stacks.CategoryTheory.Cat.categoricalPullback_obj_ext ?_ ?_ ?_
    · let eX := Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T.X.left)
        (⟨op x.base⟩ : LocallyDiscrete Scheme.{u}ᵒᵖ).as
      have e1 : ∀ z : (schemeStack T.X.left).toSchPseudofunctor.obj ⟨op x.base⟩,
          z = eX.symm z.down.as := fun z => (eX.symm_apply_apply z).symm
      exact (e1 (((a.unitMap.app ⟨op x.base⟩).toFunctor.obj x.fiber).fst)).trans
        ((congrArg eX.symm hdown).trans
          (e1 ((stackActionPair T (StackOver.ofSlice F hG hs) ⟨op x.base⟩ x.fiber 1).fst)).symm)
    · exact hsnd
    · have hs : ∀ b₁ b₂ : (schemeStack S).toSchPseudofunctor.obj ⟨op x.base⟩,
          Subsingleton (b₁ ⟶ b₂) := by
        rw [schemeStack_toSchPseudofunctor]
        intro b₁ b₂
        infer_instance
      exact (hs _ _).elim _ _
  change sliceExtensionActionGroupPoint hG hs x.base
      ((a.unitMap.app ⟨op x.base⟩).toFunctor.obj x.fiber) = 1
  rw [hpair]
  have hpair2 := sliceExtensionActionGroupPoint_pair T hG hs ⟨op x.base⟩ x.fiber
    (1 : (yonedaGrp.obj T).obj (op (Over.mk (SliceExtension.g x.fiber))))
  exact hpair2.trans (by exact map_one _)

end HodgeAtoms
