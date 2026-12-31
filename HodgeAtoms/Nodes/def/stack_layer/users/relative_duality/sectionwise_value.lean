module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.sectionwise_naturality

/-!
# The section-pair sheaf morphism of a global function

New-layer restatement (stacks over all schemes of a universe `u`, no base) of the old
`sectionwiseValue` (stated there over `Spec ℂ` at universe 0; nothing in it uses the complex
numbers).
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- For a morphism `g : X' ⟶ X` of Deligne–Mumford stacks, an object `V` of `X_et` and a global
function `s` on the algebraic space of `V`, the morphism of sheaves of types on `X'_et` from the
section-pair sheaf `u_g(V)` to the underlying sheaf of the structure sheaf `O_{X'}`: at `W`, a
section pair `(φ, α)` goes to the image under the sheafification unit of the pullback `φ^* s`. -/
@[blueprint "def.stack_layer.users.relative_duality.sectionwise_value"]
def sectionwiseValue {X X' : StackInGroupoids.{u}} (g : StackInGroupoids.Hom X' X)
    (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (s : globalFunctions V.V.obj) :
    (sectionPairFunctor g hX hX').obj V ⟶
      (sheafCompose (etaleTopology X'.toSchPseudofunctor) (forget CommRingCat.{u + 1})).obj
        (structureSheafCommRing X'.toSchPseudofunctor) :=
  ⟨{ app := fun W => TypeCat.ofHom (fun p : ((sectionPairFunctor g hX hX').obj V).obj.obj W =>
      ((sheafificationAdjunction (etaleTopology X'.toSchPseudofunctor) CommRingCat.{u + 1}).unit.app
        (structurePresheaf X'.toSchPseudofunctor)).app W (globalFunctionsMap p.1.hom s))
     naturality := by
       intro W W' f
       ext p
       exact (sectionwiseNaturality g hX hX' V f.unop s p).symm }⟩

end HodgeAtoms.Stack
