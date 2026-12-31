module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.postcomposition_map_laws

/-!
# The section-pair functor `u_g : X_et ⥤ Sh(X′_et)`

New-layer restatement (stacks over all schemes of a universe `u`, no base) of the old
`sectionPairFunctor` (stated there over `Spec ℂ` at universe 0; nothing in it uses the complex
numbers). On objects it sends `V` to the section-pair sheaf `P_{g,V}`; on morphisms it uses
postcomposition, whose identity and composition laws give the functor laws.
-/

@[expose] public section
noncomputable section
open CategoryTheory TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The section-pair functor `u_g : X_et ⥤ Sh(X′_et)` of a morphism `g : X′ ⟶ X` of
Deligne–Mumford stacks. -/
@[blueprint "def.stack_layer.users.relative_duality.section_pair_functor"]
def sectionPairFunctor {X X' : StackInGroupoids.{u}} (g : StackInGroupoids.Hom X' X)
    (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X') :
    AlgebraicSpaceEtaleObject X.toSchPseudofunctor ⥤
      Sheaf (etaleTopology X'.toSchPseudofunctor) (Type (u + 1)) where
  obj V := ⟨sectionPairPresheaf g V hX hX', private_decl% (sectionPairPresheaf_isSheaf g V hX hX')⟩
  map h := sectionPairPostcomposition g h hX hX'
  map_id V := (sectionPairPostcomposition_laws g hX hX').1 V
  map_comp h k := (sectionPairPostcomposition_laws g hX hX').2 h k

end HodgeAtoms.Stack
