module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.fixed_obstruction_descent_iso

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

/-- `δ'` restricts `δ` over the change of group coordinates `coord` when there is a morphism
`h` between the action products with `h` followed by the group projection `g` equal to `g'`
followed by `coord`, and invertible projection and action comparison cells for `h`, such that
`δ'` is `fixedObstructionDescentIso` for those cells applied to `δ`. The coordinate condition
is on `h`; `δ'` itself is only an isomorphism between derived pullbacks on `TF`. -/
@[blueprint "is_restricted_action_groupoid_iso"]
def IsRestrictedActionGroupoidIso
    {F X TF TX U V : StackInGroupoids.{u}}
    (i : StackInGroupoids.Hom F X) (coord : StackInGroupoids.Hom U V)
    (g : StackInGroupoids.Hom TX V) (g' : StackInGroupoids.Hom TF U)
    (p a : StackInGroupoids.Hom TX X) (p' a' : StackInGroupoids.Hom TF F)
    (hX : IsDeligneMumford X) (hF : IsDeligneMumford F)
    (hTX : IsDeligneMumford TX) (hTF : IsDeligneMumford TF)
    (K : DerivedCategory (DifferentialStackModules X))
    (δ : (dmStackDerivedPullback p hX hTX).obj K ≅ (dmStackDerivedPullback a hX hTX).obj K)
    (δ' : (dmStackDerivedPullback p' hF hTF).obj ((dmStackDerivedPullback i hX hF).obj K) ≅
      (dmStackDerivedPullback a' hF hTF).obj ((dmStackDerivedPullback i hX hF).obj K)) : Prop :=
  ∃ h : StackInGroupoids.Hom TF TX,
    h.vcomp g = g'.vcomp coord ∧
    ∃ (before : (p' ≫ i : TF.toSchPseudofunctor ⟶ X.toSchPseudofunctor) ≅ h ≫ p)
      (after : (a' ≫ i : TF.toSchPseudofunctor ⟶ X.toSchPseudofunctor) ≅ h ≫ a),
      δ' = fixedObstructionDescentIso i h p a p' a' before after hX hF hTX hTF K δ

end HodgeAtoms
