module

public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import HodgeAtoms.Nodes.«def».stack_layer.cat_object_universe_lift
public import HodgeAtoms.Nodes.«def».stack_layer.cat_universe_lift
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.trivialization
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_pseudofunctor_public.abelianQuotientStack

public section

universe w v u

open CategoryTheory Bicategory Opposite
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- Trivializations of the images of a quotient chart, compatible with restriction
on the sections corresponding to the identity of the acting group. -/
structure TrivialTorsorChartData
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    (A B : Sheaf J AddCommGrpCat.{w}) (d : A ⟶ B)
    (chart : let F := B.obj ⋙ forget AddCommGrpCat
      ((CategoryTheory.Pseudofunctor.ofPresheaf.{w + 1} F).comp (catObjectULift.{max u v})).comp
        (catULift.{max u v}) ⟶ abelianQuotientStack J A B d) where
  trivialization :
    let F := B.obj ⋙ forget AddCommGrpCat
    let sections := ((CategoryTheory.Pseudofunctor.ofPresheaf.{w + 1} F).comp
      (catObjectULift.{max u v})).comp (catULift.{max u v})
    ∀ (U : C) (b : sections.obj ⟨op U⟩),
      QuotientObject.Trivialization J A B d U ((chart.app ⟨op U⟩).toFunctor.obj b)
        (pt F (show ULift.{max u v}
          ((CategoryTheory.Pseudofunctor.ofPresheaf.{w + 1} F).obj ⟨op U⟩) from b).down)
  naturality :
    let F := B.obj ⋙ forget AddCommGrpCat
    let sections := ((CategoryTheory.Pseudofunctor.ofPresheaf.{w + 1} F).comp
      (catObjectULift.{max u v})).comp (catULift.{max u v})
    ∀ {U V : C} (g : V ⟶ U) (b : sections.obj ⟨op U⟩) (W : (Over V)ᵒᵖ),
      ((chart.naturality g.op.toLoc).hom.toNatTrans.app b).toIso.hom.hom.hom.app W
          ((trivialization V ((sections.map g.op.toLoc).toFunctor.obj b)).iso.hom.hom.hom.app W
            (abelianSheafToGrpSheafObjEquiv (A.over V) W 1)) =
        (trivialization U b).iso.hom.hom.hom.app (op ((Over.map g).obj W.unop))
          (abelianSheafToGrpSheafObjEquiv (A.over U) (op ((Over.map g).obj W.unop)) 1)

end HodgeAtoms.Stack
