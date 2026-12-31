module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.torus_torsor_derived_unit_split.test_scheme_torsor
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_realization.quotient_stack_by_group_scheme.finite_type_atlas.api
import HodgeAtoms.Nodes.def.stack_layer.slice_extension.is_prestack_public.g_eq_of_hom
import HodgeAtoms.Nodes.def.stack_layer.slice_extension.is_prestack

public noncomputable section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.Stack
open HodgeAtoms.Stack HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u
variable {S U T : Scheme.{u}} (G : Over S) [GrpObj G] [IsAffineHom G.hom]
    [Smooth G.hom] [LocallyOfFiniteType G.hom] [QuasiCompact G.hom]

set_option backward.isDefEq.respectTransparency false in
/-- The base map of the trivial torsor on a scheme point of the base is that point. -/
theorem frameQuotientAtlasBase (x : T ⟶ S) :
    SliceExtension.g (((quotientAtlasMap G (Over.mk (𝟙 S))).app ⟨op T⟩).toFunctor.obj
      ⟨⟨x⟩⟩) = x := by
  obtain ⟨_,_,_,_,h⟩ := quotientAtlasMap_point G (Over.mk (𝟙 S)) x
  rw [h]
  exact Category.comp_id x

variable (t : (schemeStack U).toSchPseudofunctor ⟶
      (quotientStackOver G (Over.mk (𝟙 S))).X.toSchPseudofunctor)

omit [Smooth G.hom] [LocallyOfFiniteType G.hom] [QuasiCompact G.hom] in
set_option backward.isDefEq.respectTransparency false in
/-- The structure map of the value of a quotient chart is obtained by composition with its structure map at the identity. -/
theorem frameQuotientPointBase (p : T ⟶ U) :
    SliceExtension.g ((t.app ⟨op T⟩).toFunctor.obj ⟨⟨p⟩⟩) =
      p ≫ SliceExtension.g ((t.app ⟨op U⟩).toFunctor.obj ⟨⟨𝟙 U⟩⟩) := by
  let F := quotientSlice G (Over.mk (𝟙 S))
  let y := (t.app ⟨op U⟩).toFunctor.obj ⟨⟨𝟙 U⟩⟩
  have h : SliceExtension.g ((t.app ⟨op T⟩).toFunctor.obj ⟨⟨p ≫ 𝟙 U⟩⟩) =
      SliceExtension.g (((sliceExtension F).map p.op.toLoc).toFunctor.obj y) :=
    HodgeAtoms.Stack.SliceExtension.g_eq_of_hom (F := F)
      ((t.naturality p.op.toLoc).hom.toNatTrans.app ⟨⟨𝟙 U⟩⟩)
  rw [Category.comp_id, sliceExtension_map_obj] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
/-- In the fibre product with the trivial torsor atlas the first point is determined by the second and the base of the test chart. -/
theorem frameQuotientProjection
    (z : twoFiberProduct.Fiber.{u+1,u} (quotientAtlasMap G (Over.mk (𝟙 S))) t (op T)) :
    z.fst = ULift.up (Discrete.mk (z.snd.down.as ≫
      SliceExtension.g ((t.app ⟨op U⟩).toFunctor.obj ⟨⟨𝟙 U⟩⟩))) := by
  rcases z with ⟨⟨⟨x⟩⟩,⟨⟨p⟩⟩,i⟩
  have h := HodgeAtoms.Stack.SliceExtension.g_eq_of_hom
    (F := quotientSlice G (Over.mk (𝟙 S))) i.hom
  have hx : x = p ≫ SliceExtension.g ((t.app ⟨op U⟩).toFunctor.obj ⟨⟨𝟙 U⟩⟩) :=
    (frameQuotientAtlasBase G x).symm.trans (h.trans (frameQuotientPointBase G t p))
  exact congrArg (fun a => ULift.up (Discrete.mk a)) hx

end HodgeAtoms
