module

public import Mathlib.CategoryTheory.Bicategory.Grothendieck
public import HodgeAtoms.Nodes.«def».structure_sheaf_linear_picard_stack
import Mathlib.Topology.Sheaves.Presheaf
import TauCeti.AlgebraicGeometry.Stack.Basic

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Bicategory
open TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack






/-- Scalar multiplication on an arrow of a total Picard stack, using the
restriction of the scalar from its target to its source. -/
abbrev normalPicardScaledArrow {D : Type*} [Category* D] {J : GrothendieckTopology D}
    {O : Sheaf J CommRingCat.{1}} {P : LocallyDiscrete Dᵒᵖ ⥤ᵖ Cat}
    (L : StructureSheafLinearPicardStack J O P) {x y : P.CoGrothendieck} (f : x ⟶ y)
    (s : O.obj.obj (op y.base)) :
    (⟨x.base, (L.scalar x.base (O.obj.map f.base.op s)).obj x.fiber⟩ : P.CoGrothendieck) ⟶
      ⟨y.base, (L.scalar y.base s).obj y.fiber⟩ :=
  ⟨f.base, (L.scalar x.base (O.obj.map f.base.op s)).map f.fiber ≫
    (L.scalarRestriction f.base s).inv.app y.fiber⟩









end HodgeAtoms.Stack
