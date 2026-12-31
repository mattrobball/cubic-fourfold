module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.Deformation.AlgebraExtension.Basic
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ULiftEssentialImage
import Mathlib.Algebra.Ring.Shrink

open CategoryTheory
open Stacks.Deformation (AlgebraExtension)

namespace HodgeAtoms.Stack

universe u v w z

/-- The ring of sections of the middle term of a square-zero algebra extension is small
whenever the base ring and coefficient module of sections are small. -/
public theorem affineObstruction_extension_small
    {C : Type v} [Category.{w} C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
    {A O : Sheaf J CommRingCat.{u}} {a : A ⟶ O}
    {M : SheafOfModules.{u}
      ((sheafCompose J (forget₂ CommRingCat.{u} RingCat.{u})).obj O)}
    (P : AlgebraExtension a M) (U : Cᵒᵖ)
    [Small.{z} (M.val.obj U)] [Small.{z} (O.obj.obj U)] :
    ∃ R : CommRingCat.{z}, Nonempty (R ≃+* P.extension.obj.obj U) := by
  haveI : Small.{z} (P.extension.obj.obj U) := by
    let f : M.val.obj U →+ P.extension.obj.obj U :=
      { toFun := fun m => P.incl m
        map_zero' := P.incl_zero
        map_add' := fun m n => P.incl_add m n }
    let g : P.extension.obj.obj U →+ O.obj.obj U :=
      (P.reduction.hom.app U).hom.toAddMonoidHom
    refine Stacks.AddMonoidHom.small_of_ker_le_range f g ?_
    intro b hb
    exact P.exists_incl b (by simpa [g] using hb)
  refine ⟨CommRingCat.of (Shrink.{z} (P.extension.obj.obj U)), ?_⟩
  exact ⟨Shrink.ringEquiv (P.extension.obj.obj U)⟩

end HodgeAtoms.Stack
