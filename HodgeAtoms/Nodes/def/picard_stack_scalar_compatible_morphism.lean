module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.structure_sheaf_linear_picard_stack
public import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.picard_stack_additive_morphism

@[expose] public section

open CategoryTheory Opposite MonoidalCategory

namespace HodgeAtoms.Stack

universe v u v' u' w

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {O : Sheaf J CommRingCat.{w}}
  {P Q : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v', u'}}
  (LP : StructureSheafLinearPicardStack J O P)
  (LQ : StructureSheafLinearPicardStack J O Q)
  (F : PicardStackMorphism P Q
    (fun c => LP.monoidal c.as.unop) (fun c => LQ.monoidal c.as.unop)
    (fun c => LP.symmetric c.as.unop) (fun c => LQ.symmetric c.as.unop)
    (fun f => LP.restrictionMonoidal f) (fun f => LQ.restrictionMonoidal f))

set_option quotPrecheck false

local notation "F₀(" c ")" => (F.toStrongTrans.app ⟨op c⟩).toFunctor
local notation "rP(" f ")" => (P.map (f).op.toLoc).toFunctor
local notation "rQ(" f ")" => (Q.map (f).op.toLoc).toFunctor
local notation "rF(" f ")" => (F.toStrongTrans.naturality (f).op.toLoc).hom.toNatTrans

/-- Compatibility data for an additive morphism with the multiplicative scalar action,
including its action on the Picard unit. -/
@[blueprint "picard_stack_scalar_compatible_morphism"]
structure PicardStackScalarCompatibility where
  scalarIso (c : C) (s : O.obj.obj (op c)) :
    LP.scalar c s ⋙ F₀(c) ≅ F₀(c) ⋙ LQ.scalar c s
  restriction {c d : C} (f : d ⟶ c) (s : O.obj.obj (op c)) (p : P.obj ⟨op c⟩) :
    F₀(d).map ((LP.scalarRestriction f s).hom.app p) ≫
        (scalarIso d (O.obj.map f.op s)).hom.app (rP(f).obj p) ≫
        (LQ.scalar d (O.obj.map f.op s)).map (rF(f).app p) =
      rF(f).app ((LP.scalar c s).obj p) ≫
        rQ(f).map ((scalarIso c s).hom.app p) ≫
        (LQ.scalarRestriction f s).hom.app (F₀(c).obj p)
  one (c : C) (p : P.obj ⟨op c⟩) :
    (scalarIso c 1).hom.app p ≫ (LQ.scalarOne c).hom.app (F₀(c).obj p) =
      F₀(c).map ((LP.scalarOne c).hom.app p)
  zero (c : C) (p : P.obj ⟨op c⟩) :
    letI := LP.monoidal c
    letI := LQ.monoidal c
    letI := LP.symmetric c
    letI := LQ.symmetric c
    letI := F.braided ⟨op c⟩
    (scalarIso c 0).hom.app p ≫ (LQ.scalarZero c).hom.app (F₀(c).obj p) =
      F₀(c).map ((LP.scalarZero c).hom.app p) ≫ Functor.OplaxMonoidal.η F₀(c)
  mul (c : C) (s t : O.obj.obj (op c)) (p : P.obj ⟨op c⟩) :
    (scalarIso c (s * t)).hom.app p ≫ (LQ.scalarMul c s t).hom.app (F₀(c).obj p) =
      F₀(c).map ((LP.scalarMul c s t).hom.app p) ≫
        (scalarIso c s).hom.app ((LP.scalar c t).obj p) ≫
        (LQ.scalar c s).map ((scalarIso c t).hom.app p)
  scalarOnUnit (c : C) (s : O.obj.obj (op c)) :
    letI := LP.monoidal c
    letI := LQ.monoidal c
    letI := LP.symmetric c
    letI := LQ.symmetric c
    letI := F.braided ⟨op c⟩
    letI := LP.scalarMonoidal c s
    letI := LQ.scalarMonoidal c s
    (scalarIso c s).hom.app (𝟙_ (P.obj ⟨op c⟩)) ≫
        (LQ.scalar c s).map (Functor.OplaxMonoidal.η F₀(c)) ≫
        Functor.OplaxMonoidal.η (LQ.scalar c s) =
      F₀(c).map (Functor.OplaxMonoidal.η (LP.scalar c s)) ≫
        Functor.OplaxMonoidal.η F₀(c)

end HodgeAtoms.Stack
