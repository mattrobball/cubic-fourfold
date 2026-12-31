module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.g

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite HodgeAtoms.Stack
open scoped Pseudofunctor.StrongTrans Bicategory MonObj

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false

/-- If a strong transformation between slice stacks is injective on objects at every
stage, then its extension to stacks over the base is injective on objects at every
stage: two extended objects with the same image have the same structure map to the
base, and then the same fibre object by injectivity at that structure map. -/
theorem ofSliceMap_obj_injective {S : Scheme.{0}}
    {F H : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    (hFG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hHG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (H.obj ⟨U⟩))
    (hFS : F.IsStack (Scheme.fppfTopology.over S))
    (hHS : H.IsStack (Scheme.fppfTopology.over S))
    (α : F ⟶ H) (h : ∀ b, Function.Injective (α.app b).toFunctor.obj)
    (b : LocallyDiscrete Scheme.{0}ᵒᵖ) :
    Function.Injective ((StackOver.ofSliceMap hFG hHG hFS hHS α).left.app b).toFunctor.obj := by
  obtain ⟨⟨W⟩⟩ := b
  intro x y hxy
  obtain ⟨gx, xf, rfl⟩ :
      ∃ (g : W ⟶ S) (z : F.obj ⟨op (Over.mk g)⟩),
        HodgeAtoms.Nodes.def.stack_layer.slice_extension.SliceExtension.mk g z = x :=
    ⟨HodgeAtoms.Nodes.def.stack_layer.slice_extension.SliceExtension.g x,
      (HodgeAtoms.Nodes.def.stack_layer.slice_extension.SliceExtension.base_eq x).symm ▸ x.1.fiber,
      HodgeAtoms.Nodes.def.stack_layer.slice_extension.SliceExtension.mk_eta x⟩
  obtain ⟨gy, yf, rfl⟩ :
      ∃ (g : W ⟶ S) (z : F.obj ⟨op (Over.mk g)⟩),
        HodgeAtoms.Nodes.def.stack_layer.slice_extension.SliceExtension.mk g z = y :=
    ⟨HodgeAtoms.Nodes.def.stack_layer.slice_extension.SliceExtension.g y,
      (HodgeAtoms.Nodes.def.stack_layer.slice_extension.SliceExtension.base_eq y).symm ▸ y.1.fiber,
      HodgeAtoms.Nodes.def.stack_layer.slice_extension.SliceExtension.mk_eta y⟩
  rw [StackOver.ofSliceMap_app_mk, StackOver.ofSliceMap_app_mk] at hxy
  have hsig :
      (⟨Over.mk gx, (α.app ⟨op (Over.mk gx)⟩).toFunctor.obj xf⟩ :
        Σ U : Over S, H.obj ⟨op U⟩) =
      ⟨Over.mk gy, (α.app ⟨op (Over.mk gy)⟩).toFunctor.obj yf⟩ :=
    congrArg (fun a : (HodgeAtoms.Nodes.def.stack_layer.slice_extension.totalProj H).Fiber W =>
      (⟨a.1.base, a.1.fiber⟩ : Σ U : Over S, H.obj ⟨op U⟩)) hxy
  have hbase : Over.mk gx = Over.mk gy := congrArg Sigma.fst hsig
  have hg : gx = gy := by
    injection hbase with _ hg
  subst hg
  have hfib : (α.app ⟨op (Over.mk gx)⟩).toFunctor.obj xf =
      (α.app ⟨op (Over.mk gx)⟩).toFunctor.obj yf :=
    eq_of_heq (Sigma.mk.inj_iff.mp hsig).2
  have hfy : xf = yf := h _ hfib
  subst hfy
  rfl

end HodgeAtoms
