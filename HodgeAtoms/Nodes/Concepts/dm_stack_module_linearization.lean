module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback

@[expose] public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Stack

universe u

namespace HodgeAtoms

/-- A `G`-linearization of a sheaf of modules `M` on a Deligne–Mumford stack `X` over `S`
equipped with a left `G`-action: an isomorphism `pr^* M ≅ act^* M` of sheaves of modules on
`G ×_S X` satisfying the unit law on `X` and the cocycle law on `(G ×_S G) ×_S X`. -/
@[blueprint "dm_stack_module_linearization"]
structure DmStackModuleLinearization
    (S : Scheme.{u}) (G : Over S) [GrpObj G]
    {X : StackInGroupoids.{u}}
    {toBase : StackInGroupoids.Hom X (schemeStack S)}
    (hX : IsDeligneMumford X)
    (action : DmStackGroupAction (S := S) (G := G) X toBase)
    (hProd : IsDeligneMumford (Stack.groupSchemeActionProduct G ⟨X, toBase⟩).X)
    (hTriple : IsDeligneMumford (tripDom (S := S) (G := G) toBase))
    (M : SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))) where
  /-- The linearization isomorphism `pr^* M ≅ act^* M` on `G ×_S X`. -/
  lin :
    (dmModulePullback
      (Stack.groupSchemeActionProjectionPseudofunctor (S := S) (G := G) ⟨X, toBase⟩)
      hX hProd).obj M ≅
    (dmModulePullback action.smul hX hProd).obj M
  /-- The unit law on `X`. -/
  unit : twoTermUnitLaw S G hX action hProd lin
  /-- The cocycle law on `(G ×_S G) ×_S X`. -/
  cocycle : twoTermCocycleLaw S G hX action hProd hTriple lin

end HodgeAtoms
