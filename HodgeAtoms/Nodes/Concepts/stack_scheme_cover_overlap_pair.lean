module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.scheme_stack_map_to_scheme_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Limits
open CartesianMonoidalCategory MonoidalCategory
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- On the Čech overlap of the base-changed cover, the ordered pair of
lifts is (second, first), matching the left torsor map (g,e) ↦ (ge,e). -/
@[blueprint "stack_scheme_cover_overlap_pair"]
def stackSchemeCoverOverlapPair {Z : StackInGroupoids.{u}} {E B : Scheme.{u}}
    (z : StackInGroupoids.Hom Z (schemeStack B)) (b : E ⟶ B) :
    let p : StackInGroupoids.Hom (twoFibreProductStack z (schemeStackMap b)) Z :=
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} z (schemeStackMap b)
    StackInGroupoids.Hom (twoFibreProductStack p p) (schemeStack (pullback b b)) :=
  let p : StackInGroupoids.Hom (twoFibreProductStack z (schemeStackMap b)) Z :=
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} z (schemeStackMap b)
  let lift : StackInGroupoids.Hom (twoFibreProductStack z (schemeStackMap b)) (schemeStack E) :=
    TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} z (schemeStackMap b)
  let first : StackInGroupoids.Hom (twoFibreProductStack p p) (schemeStack E) :=
    (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p p).vcomp lift
  let second : StackInGroupoids.Hom (twoFibreProductStack p p) (schemeStack E) :=
    (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p p).vcomp lift
  schemeStackMapToSchemePullback b b second first (by
    apply strongTrans_eq_of_pt (P := yoneda.obj B)
    intro V x
    exact (Discrete.eq_of_hom x.snd.iso.inv).trans
      ((Discrete.eq_of_hom ((z.app _).toFunctor.map x.iso.inv)).trans
        (Discrete.eq_of_hom x.fst.iso.hom)))

end HodgeAtoms.Stack
