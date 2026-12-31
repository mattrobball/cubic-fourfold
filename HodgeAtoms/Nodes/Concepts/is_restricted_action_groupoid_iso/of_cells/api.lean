module

public import HodgeAtoms.Nodes.Concepts.is_restricted_action_groupoid_iso
import all HodgeAtoms.Nodes.Concepts.is_restricted_action_groupoid_iso

/-!
# Restricted isomorphisms of action groupoids from comparison cells
-/

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

/-- An isomorphism of the form `fixedObstructionDescentIso`, for a map `h` over the change of group
coordinates, is a restriction. -/
theorem isRestrictedActionGroupoidIso_of_eq
    {F X TF TX U V : StackInGroupoids.{u}}
    {i : StackInGroupoids.Hom F X} {coord : StackInGroupoids.Hom U V}
    {g : StackInGroupoids.Hom TX V} {g' : StackInGroupoids.Hom TF U}
    {p a : StackInGroupoids.Hom TX X} {p' a' : StackInGroupoids.Hom TF F}
    {hX : IsDeligneMumford X} {hF : IsDeligneMumford F}
    {hTX : IsDeligneMumford TX} {hTF : IsDeligneMumford TF}
    {K : DerivedCategory (DifferentialStackModules X)}
    {δ : (dmStackDerivedPullback p hX hTX).obj K ≅ (dmStackDerivedPullback a hX hTX).obj K}
    {δ' : (dmStackDerivedPullback p' hF hTF).obj ((dmStackDerivedPullback i hX hF).obj K) ≅
      (dmStackDerivedPullback a' hF hTF).obj ((dmStackDerivedPullback i hX hF).obj K)}
    (h : StackInGroupoids.Hom TF TX) (hh : h.vcomp g = g'.vcomp coord)
    (before : (p' ≫ i : TF.toSchPseudofunctor ⟶ X.toSchPseudofunctor) ≅ h ≫ p)
    (after : (a' ≫ i : TF.toSchPseudofunctor ⟶ X.toSchPseudofunctor) ≅ h ≫ a)
    (e : δ' = fixedObstructionDescentIso i h p a p' a' before after hX hF hTX hTF K δ) :
    IsRestrictedActionGroupoidIso i coord g g' p a p' a' hX hF hTX hTF K δ δ' :=
  ⟨h, hh, before, after, e⟩

end HodgeAtoms
