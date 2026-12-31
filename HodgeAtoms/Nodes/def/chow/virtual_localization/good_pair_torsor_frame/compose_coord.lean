module

public import HodgeAtoms.Nodes.Concepts.is_restricted_action_groupoid_iso
import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc
import HodgeAtoms.Nodes.Concepts.is_restricted_action_groupoid_iso.definition.api
public import HodgeAtoms.Nodes.Concepts.is_restricted_action_groupoid_iso.composition

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory Pseudofunctor.StrongTrans.homCategory
set_option backward.isDefEq.respectTransparency false

local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

variable {F L X TF TL TX : StackInGroupoids.{u}}
  (j : StackInGroupoids.Hom F L) (i : StackInGroupoids.Hom L X) (m : StackInGroupoids.Hom F X)
  (c : Cell(F, X; j.vcomp i, m))
  (hX : IsDeligneMumford X) (hL : IsDeligneMumford L) (hF : IsDeligneMumford F)
  (hTX : IsDeligneMumford TX) (hTL : IsDeligneMumford TL) (hTF : IsDeligneMumford TF)

/-- Compose restrictions over different group coordinates, identifying the resulting coordinate
with a specified map. -/
theorem IsRestrictedActionGroupoidIso.comp_coord {U V W : StackInGroupoids.{u}}
    {coord : StackInGroupoids.Hom U V}
    {g : StackInGroupoids.Hom TX V} {gL : StackInGroupoids.Hom TL U} {gF : StackInGroupoids.Hom TF W}
    {ρ : StackInGroupoids.Hom W U} {π : StackInGroupoids.Hom W V}
    (hπ : ρ.vcomp coord = π)
    {p a : StackInGroupoids.Hom TX X} {pL aL : StackInGroupoids.Hom TL L}
    {pF aF : StackInGroupoids.Hom TF F}
    {K : DerivedCategory (DifferentialStackModules X)}
    {δ : (dmStackDerivedPullback p hX hTX).obj K ≅ (dmStackDerivedPullback a hX hTX).obj K}
    {δL : (dmStackDerivedPullback pL hL hTL).obj ((dmStackDerivedPullback i hX hL).obj K) ≅
      (dmStackDerivedPullback aL hL hTL).obj ((dmStackDerivedPullback i hX hL).obj K)}
    (hδ : IsRestrictedActionGroupoidIso i coord g gL p a pL aL hX hL hTX hTL K δ δL)
    {δF : (dmStackDerivedPullback pF hF hTF).obj
        ((dmStackDerivedPullback j hL hF).obj ((dmStackDerivedPullback i hX hL).obj K)) ≅
      (dmStackDerivedPullback aF hF hTF).obj
        ((dmStackDerivedPullback j hL hF).obj ((dmStackDerivedPullback i hX hL).obj K))}
    (hδF : IsRestrictedActionGroupoidIso j ρ gL gF pL aL pF aF hL hF hTL hTF
      ((dmStackDerivedPullback i hX hL).obj K) δL δF) :
    IsRestrictedActionGroupoidIso m π g gF p a pF aF hX hF hTX hTF K δ
      ((dmStackDerivedPullback pF hF hTF).mapIso (restrictionComparison j i m c hX hL hF K) ≪≫
        δF ≪≫
        ((dmStackDerivedPullback aF hF hTF).mapIso
          (restrictionComparison j i m c hX hL hF K)).symm) := by
  obtain ⟨w, hw, b, d, rfl⟩ := (isRestrictedActionGroupoidIso_iff ..).mp hδF
  have h := IsRestrictedActionGroupoidIso.comp j i m c hX hL hF hTX hTL hTF w hw b d hδ
  obtain ⟨z, hz, v, u, hu⟩ := (isRestrictedActionGroupoidIso_iff ..).mp h
  exact (isRestrictedActionGroupoidIso_iff ..).mpr
    ⟨z, hz.trans ((HodgeAtoms.Stack.strongTrans_vcomp_assoc _ _ _).trans
      (congrArg (fun l => gF.vcomp l) hπ)), v, u, hu⟩

end HodgeAtoms
