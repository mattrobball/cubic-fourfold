module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.structure_sheaf_linear_picard_stack
public import Mathlib.CategoryTheory.Bicategory.Grothendieck

@[expose] public section

universe v u v' u' w

open CategoryTheory Opposite Bicategory
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {O : Sheaf J CommRingCat.{w}}
  {P : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{max v' w, max u' w}}
  (L : StructureSheafLinearPicardStack J O P)



theorem scalarAction_transport (c : C) {s t : O.obj.obj (op c)}
    (h : s = t) {x y : P.obj ⟨op c⟩} (k : x ⟶ y) :
    (L.scalar c s).map k ≫ eqToHom (congrArg (fun r => (L.scalar c r).obj y) h) =
      eqToHom (congrArg (fun r => (L.scalar c r).obj x) h) ≫ (L.scalar c t).map k := by
  subst t
  simp


end HodgeAtoms
