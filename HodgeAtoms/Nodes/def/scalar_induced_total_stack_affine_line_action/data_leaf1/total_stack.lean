module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_coherence

@[expose] public section

open CategoryTheory Opposite Bicategory
open scoped Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (ι cartesianLift)

namespace HodgeAtoms.Stack

universe v₀ u₀ v u

variable {C : Type u₀} [Category.{v₀} C]
  {X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v, u}}
  (P : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{v, u})

@[blueprint "total_stack"]
def totalStack : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v, u} :=
  LocallyDiscrete.mkPseudofunctor
    (fun b => Cat.of (Pseudofunctor.CoGrothendieck ((ι X b.unop).op.toPseudofunctor.comp P)))
    (fun u => (totalStackMap P u.unop).toCatHom)
    (fun b => Cat.Hom.isoMk (totalStackMapId P b.unop))
    (fun u v => Cat.Hom.isoMk (totalStackMapComp P u.unop v.unop))
    (fun u v w => (totalStack_coherence P).1 u.unop v.unop w.unop)
    (fun u => (totalStack_coherence P).2.1 u.unop)
    (fun u => (totalStack_coherence P).2.2 u.unop)

end HodgeAtoms.Stack
