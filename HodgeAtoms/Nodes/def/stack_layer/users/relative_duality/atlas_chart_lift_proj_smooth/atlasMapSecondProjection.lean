module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.atlas_str
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt

public section

open CategoryTheory Bicategory AlgebraicGeometry Limits TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

@[blueprint "HodgeAtoms.Stack.atlasMapSecondProjection"]
theorem atlasMapSecondProjection
    {X S : StackInGroupoids.{u}} (p : StackInGroupoids.Hom X S)
    (V : SmoothAtlas S.toSchPseudofunctor)
    (A : SmoothAtlas (twoFibreProductStack p V.map).toSchPseudofunctor) :
    A.map ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p V.map =
      Pseudofunctor.ofPresheafMap (yoneda.map
        ((⟨twoFibreProductStack p V.map,
          TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p V.map⟩ : StackOver V.U).atlasStr A)) := by
  let atlasA : A.U ⟶ V.U :=
    (⟨twoFibreProductStack p V.map,
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p V.map⟩ : StackOver V.U).atlasStr A
  apply strongTrans_eq_of_pt
  intro T' x
  obtain ⟨⟨f⟩⟩ := x
  set x₀ := (A.map.app ⟨op A.U⟩).toFunctor.obj
    (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩) with hx₀
  have hnat := (Cat.Hom.toNatIso (A.map.naturality f.op.toLoc)).app
    (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩)
  have iso : ((twoFibreProductStack p V.map).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj x₀
      ≅ (A.map.app ⟨op T'⟩).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T' ⟶ A.U)) from ⟨⟨f⟩⟩) := hnat.symm
  have hz : ((schemeStack V.U).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
        ((((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p V.map).app ⟨op A.U⟩).toFunctor.obj x₀))
      = (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p V.map).app ⟨op T'⟩).toFunctor.obj
          (((twoFibreProductStack p V.map).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj x₀)) := by
    have hnat₂ := (Cat.Hom.toNatIso
      ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p V.map).naturality f.op.toLoc)).app x₀
    exact pt_injective (P := yoneda.obj V.U) (hom_eq (yoneda.obj V.U) hnat₂.hom).symm
  calc pt (yoneda.obj V.U)
          (((A.map.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p V.map)).app
            ⟨op T'⟩).toFunctor.obj ⟨⟨f⟩⟩)
      = pt (yoneda.obj V.U)
          (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p V.map).app
            ⟨op T'⟩).toFunctor.obj ((A.map.app ⟨op T'⟩).toFunctor.obj ⟨⟨f⟩⟩)) := rfl
    _ = pt (yoneda.obj V.U)
          (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p V.map).app
            ⟨op T'⟩).toFunctor.obj
            (((twoFibreProductStack p V.map).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj x₀)) := by
        symm
        exact hom_eq (yoneda.obj V.U)
          (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p V.map).app ⟨op T'⟩).toFunctor.mapIso iso).hom
    _ = pt (yoneda.obj V.U)
          (((schemeStack V.U).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
            ((((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p V.map).app ⟨op A.U⟩).toFunctor.obj x₀))) := by
        rw [hz]
    _ = f ≫ pt (yoneda.obj V.U)
          ((((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p V.map).app ⟨op A.U⟩).toFunctor.obj x₀)) :=
        (pt_map (F := yoneda.obj V.U) f _).symm
    _ = f ≫ atlasA := rfl
    _ = pt (yoneda.obj V.U)
          (((Pseudofunctor.ofPresheafMap (yoneda.map atlasA)).app ⟨op T'⟩).toFunctor.obj ⟨⟨f⟩⟩) := rfl
end HodgeAtoms.Stack
