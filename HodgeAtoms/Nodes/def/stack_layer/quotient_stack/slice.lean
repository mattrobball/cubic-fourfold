module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.coherence_associator
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.coherence_left_unitor
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.coherence_right_unitor
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.pullback_comp_iso
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.pullback_id_iso
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped MonObj Bicategory

universe u

namespace HodgeAtoms.Stack

open QuotientStack

variable {S : Scheme.{u}}

/-- The quotient stack `[P/G]` on the slice `Sch/S = Over S`: the pseudofunctor whose fibre over
`T` is the groupoid of fppf `G`-torsors over `T` with a `G`-equivariant map to `P`, restriction
being base change (Stacks Project, tag 04UV). -/
@[expose, blueprint "def.stack_layer.quotient_stack.slice"]
def quotientSlice (G P : Over S) [GrpObj G] [ModObj G P] :
    LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1} :=
  LocallyDiscrete.mkPseudofunctor
    (fun T => Cat.of (QuotientStackObj G P T.unop))
    (fun g => (pullbackFunctor (G := G) (P := P) g.unop).toCatHom)
    (fun T => Cat.Hom.isoMk (pullbackIdIso (G := G) (P := P) T.unop))
    (fun f g => Cat.Hom.isoMk (pullbackCompIso (G := G) (P := P) g.unop f.unop))
    (fun f g h => by exact pullback_associator (G := G) (P := P) f g h)
    (fun f => by exact pullback_left_unitor (G := G) (P := P) f)
    (fun f => by exact pullback_right_unitor (G := G) (P := P) f)

end HodgeAtoms.Stack
