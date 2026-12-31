module

public import HodgeAtoms.Nodes.Concepts.is_restricted_action_groupoid_iso
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame.compose_coord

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

/-- Compose restrictions over different group coordinates when the intermediate complex is
identified with the first pullback by an equality. -/
theorem IsRestrictedActionGroupoidIso.comp_coord_transport {U V W : StackInGroupoids.{u}}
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
    {E : DerivedCategory (DifferentialStackModules L)}
    (e : E = (dmStackDerivedPullback i hX hL).obj K)
    {ε : (dmStackDerivedPullback pL hL hTL).obj E ≅ (dmStackDerivedPullback aL hL hTL).obj E}
    (he : δL = e ▸ ε)
    {δF : (dmStackDerivedPullback pF hF hTF).obj
        ((dmStackDerivedPullback j hL hF).obj E) ≅
      (dmStackDerivedPullback aF hF hTF).obj
        ((dmStackDerivedPullback j hL hF).obj E)}
    (hδF : IsRestrictedActionGroupoidIso j ρ gL gF pL aL pF aF hL hF hTL hTF
      E ε δF) :
    IsRestrictedActionGroupoidIso m π g gF p a pF aF hX hF hTX hTF K δ
      ((dmStackDerivedPullback pF hF hTF).mapIso (restrictionComparison j i m c hX hL hF K ≪≫
          (dmStackDerivedPullback j hL hF).mapIso (eqToIso e).symm) ≪≫
        δF ≪≫
        ((dmStackDerivedPullback aF hF hTF).mapIso
          (restrictionComparison j i m c hX hL hF K ≪≫
          (dmStackDerivedPullback j hL hF).mapIso (eqToIso e).symm)).symm) := by
  subst E
  subst δL
  simpa only [eqToIso_refl, Iso.refl_symm, Functor.mapIso_refl, Iso.trans_refl] using
    IsRestrictedActionGroupoidIso.comp_coord j i m c hX hL hF hTX hTL hTF hπ hδ hδF

end HodgeAtoms
