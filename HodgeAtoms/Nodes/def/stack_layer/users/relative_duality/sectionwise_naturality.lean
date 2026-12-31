module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_functor
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comm_ring
import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api

/-!
# Naturality of pulled-back global functions on section pairs

New-layer restatement (stacks over all schemes of a universe `u`, no base) of the old
`sectionwiseNaturality` (stated there over `Spec ℂ` at universe 0; nothing in it uses the complex
numbers).
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Let `V` be an object of `X_et`, `s` a global function on `V`, and `p = (φ, η)` a section-pair
of `u_g(V)` at `W` in `X'_et`. Pulling `s` back along `φ` and passing to the structure sheaf of
`X'_et` (through the sheafification unit) is natural in `W`: restricting along `f : W' ⟶ W` gives
the pullback of `s` along the restricted section-pair. -/
@[blueprint "def.stack_layer.users.relative_duality.sectionwise_naturality"]
theorem sectionwiseNaturality {X X' : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    {W W' : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor}
    (f : W' ⟶ W) (s : globalFunctions V.V.obj)
    (p : ((sectionPairFunctor g hX hX').obj V).obj.obj (Opposite.op W)) :
    ((structureSheafCommRing X'.toSchPseudofunctor).obj.map f.op)
        (((sheafificationAdjunction (etaleTopology X'.toSchPseudofunctor) CommRingCat.{u + 1}).unit.app
          (structurePresheaf X'.toSchPseudofunctor)).app (Opposite.op W)
            (globalFunctionsMap p.1.hom s)) =
      (((sheafificationAdjunction (etaleTopology X'.toSchPseudofunctor) CommRingCat.{u + 1}).unit.app
          (structurePresheaf X'.toSchPseudofunctor)).app (Opposite.op W')
        (globalFunctionsMap ((((sectionPairFunctor g hX hX').obj V).obj.map f.op) p).1.hom s)) := by
  have h := ConcreteCategory.congr_hom
    (((sheafificationAdjunction (etaleTopology X'.toSchPseudofunctor) CommRingCat.{u + 1}).unit.app
      (structurePresheaf X'.toSchPseudofunctor)).naturality f.op) (globalFunctionsMap p.1.hom s)
  exact h.symm.trans (congrArg
    (((sheafificationAdjunction (etaleTopology X'.toSchPseudofunctor) CommRingCat.{u + 1}).unit.app
      (structurePresheaf X'.toSchPseudofunctor)).app (Opposite.op W'))
    (globalFunctionsMap_comp_apply f.φ.hom p.1.hom s))

end HodgeAtoms.Stack
