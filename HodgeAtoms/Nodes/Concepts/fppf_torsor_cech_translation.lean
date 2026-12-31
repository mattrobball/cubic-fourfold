module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stack_scheme_cover_overlap_pair
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.fppf_torsor

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Limits
open CartesianMonoidalCategory MonoidalCategory
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- The unique translation between the two lifts together with the initial
lift, constructed by inverting the specified torsor shear. -/
@[blueprint "fppf_torsor_cech_translation"]
def fppfTorsorCechTranslation {S : Scheme.{u}} {G E B : Over S}
    [GrpObj G] [ModObj G E] (π : E ⟶ B) [h : IsFppfGTorsor (G := G) π] {Z : StackInGroupoids.{u}}
    (z : StackInGroupoids.Hom Z (schemeStack B.left)) :
    let p : StackInGroupoids.Hom (twoFibreProductStack z (schemeStackMap π.left)) Z :=
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} z (schemeStackMap π.left)
    StackInGroupoids.Hom (twoFibreProductStack p p) (schemeStack (G ⊗ E).left) :=
  (stackSchemeCoverOverlapPair z π.left).vcomp (schemeStackMap (inv (fppfTorsorMap π h.actOver)))

end HodgeAtoms.Stack
