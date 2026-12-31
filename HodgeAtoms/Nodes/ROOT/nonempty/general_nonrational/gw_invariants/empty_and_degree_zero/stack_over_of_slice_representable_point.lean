module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.equivariant_qcoh_derived_category
public import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.inclFibre
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.pullObj_mk
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.Hom
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.point_trans_public.pointTrans
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat


@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open scoped Bicategory

namespace HodgeAtoms

universe u

/-- An object over an `S`-scheme induces the map from its representable stack by pullback. -/
@[blueprint "stack_over_of_slice_representable_point"]
theorem stackOver_ofSlice_representablePoint {S A : Scheme.{u}} (a : A ⟶ S)
    (F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    (hG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hS : F.IsStack (Scheme.fppfTopology.over S))
    (x : F.obj ⟨op (Over.mk a)⟩) :
    let AStack : StackOver S := schemeOverStack (Over.mk a)
    ∃ f : StackOver.Hom AStack (StackOver.ofSlice F hG hS),
      ∀ (T : Scheme.{u}) (g : T ⟶ S) (y : Over.mk g ⟶ Over.mk a),
        ((f.left.app ⟨op T⟩).toFunctor.obj ⟨⟨y.left⟩⟩) =
          (inclFibre (F := F) T g).obj ((F.map y.op.toLoc).toFunctor.obj x) := by
  let AStack : StackOver S := schemeOverStack (Over.mk a)
  have h : ∃ f : StackOver.Hom AStack (StackOver.ofSlice F hG hS),
      ∀ (T : Scheme.{u}) (g : T ⟶ S) (y : Over.mk g ⟶ Over.mk a),
        ((f.left.app ⟨op T⟩).toFunctor.obj ⟨⟨y.left⟩⟩) =
          (inclFibre (F := F) T g).obj ((F.map y.op.toLoc).toFunctor.obj x) := by
    let η : StackInGroupoids.Hom (schemeOverStack (Over.mk a)).X
        (StackOver.ofSlice F hG hS).X :=
      pointTrans (StackOver.ofSlice F hG hS).X.toSchPseudofunctor A
        ((inclFibre (F := F) A a).obj x)
    refine ⟨StackOver.Hom.mk' η ?_, ?_⟩
    · intro T z
      obtain ⟨⟨y⟩⟩ := z
      let y' : T ⟶ A := y
      change HodgeAtoms.Nodes.def.stack_layer.slice_extension.SliceExtension.g
          ((η.app (.mk (op T))).toFunctor.obj ⟨⟨y'⟩⟩) = (yoneda.map a).app (op T) y'
      change HodgeAtoms.Nodes.def.stack_layer.slice_extension.SliceExtension.g
          ((HodgeAtoms.Nodes.def.stack_layer.slice_extension.SliceExtension.pull y').obj
            ((inclFibre (F := F) A a).obj x)) =
        (yoneda.map a).app (op T) y'
      rw [HodgeAtoms.Nodes.def.stack_layer.slice_extension.SliceExtension.pullObj_g]
      have hbase : HodgeAtoms.Nodes.def.stack_layer.slice_extension.SliceExtension.g
          ((inclFibre (F := F) A a).obj x) = a := by
        rfl
      rw [hbase]
      rfl
    · intro T g y
      change ((η.app ⟨op T⟩).toFunctor.obj ⟨⟨y.left⟩⟩) = _
      change (HodgeAtoms.Nodes.def.stack_layer.slice_extension.SliceExtension.pull y.left).obj
          (HodgeAtoms.Nodes.def.stack_layer.slice_extension.SliceExtension.mk a x) =
        HodgeAtoms.Nodes.def.stack_layer.slice_extension.SliceExtension.mk g
          ((F.map y.op.toLoc).toFunctor.obj x)
      rw [← HodgeAtoms.Stack.pullObj_mk y x]
      rfl
  exact h

end HodgeAtoms
