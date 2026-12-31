module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.descent_compare
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.differential_square_iso
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.common_target_unit

/-!
# The unit law of a descended isomorphism of modules

The law is stated for an action map equal to the projection, for arbitrary stacks in place of the
action products of the target, and for arbitrary modules.
-/

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

local notation "Mod(" X ")" =>
  SheafOfModules (ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)))

/-- The unit law for the isomorphism descended from two maps of modules: the square of the unit
sections, with a cell `ηa` from the action along the unit to the identity, is enough, when the maps
of modules agree along the unit. -/
theorem twoTermUnitLaw_of_fixedModuleDescentIso {S : Scheme.{u}} {G : Over S} [GrpObj G]
    {F X X' : StackInGroupoids.{u}} {toBase : StackInGroupoids.Hom F (schemeStack S)}
    (hF : IsDeligneMumford F) (hX : IsDeligneMumford X)
    (action : DmStackGroupAction (G := G) F toBase)
    (hD : IsDeligneMumford (groupSchemeActionProduct G ⟨F, toBase⟩).X)
    (hX' : IsDeligneMumford X') (i : StackInGroupoids.Hom F X)
    {M : Mod(X)} {N : Mod(X')} {P : Mod(X)}
    (lin : (dmModulePullback (groupSchemeActionProjectionPseudofunctor G ⟨F, toBase⟩)
        hF hD).obj ((dmModulePullback i hX hF).obj M) ≅
      (dmModulePullback action.smul hF hD).obj ((dmModulePullback i hX hF).obj M))
    {q : StackInGroupoids.Hom (groupSchemeActionProduct G ⟨F, toBase⟩).X F}
    {v : StackInGroupoids.Hom F (groupSchemeActionProduct G ⟨F, toBase⟩).X}
    (hv : v = action.unitMap) (hs : q = action.smul)
    (hq : q = groupSchemeActionProjectionPseudofunctor G ⟨F, toBase⟩)
    (j : StackInGroupoids.Hom (groupSchemeActionProduct G ⟨F, toBase⟩).X X')
    (p a : StackInGroupoids.Hom X' X)
    (before : Cell((groupSchemeActionProduct G ⟨F, toBase⟩).X, X; q.vcomp i, j.vcomp p))
    (after : Cell((groupSchemeActionProduct G ⟨F, toBase⟩).X, X; q.vcomp i, j.vcomp a))
    (uX : StackInGroupoids.Hom X X') (cu : Cell(F, X'; v.vcomp j, i.vcomp uX))
    {o : StackInGroupoids.Hom X X} (ηp : Cell(X, X; uX.vcomp p, o)) (ηa : Cell(X, X; uX.vcomp a, o))
    (hunit : pasteSquareCells before cu ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) i ηp =
      pasteSquareCells after cu ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) i ηa)
    (pIso : (dmModulePullback p hX hX').obj M ≅ N) (aIso : (dmModulePullback a hX hX').obj M ≅ N)
    (hlin : HEq lin.hom (fixedModuleDescentIso i j p a q q before after hX hF hX' hD M
      (pIso ≪≫ aIso.symm)).hom)
    (d : (dmModulePullback uX hX' hX).obj N ⟶ P) [IsIso d]
    (hφ : (dmModulePullbackComp uX a hX hX' hX).inv.app M ≫
        (dmModulePullback uX hX' hX).map aIso.hom ≫ d =
      (etalePullbackTwoIso hX hX (ηa ≪≫ ηp.symm)).hom.app M ≫
        (dmModulePullbackComp uX p hX hX' hX).inv.app M ≫
          (dmModulePullback uX hX' hX).map pIso.hom ≫ d) :
    twoTermUnitLaw S G hF action hD lin := by
  have h := map_fixedModuleDescentIso_eq_id hF hX hD hX' hF hX i q j p a before after v uX i cu
    (ηa ≪≫ ηp.symm)
    (cell_whisker_quotient i (pasteSquareCells before cu) (pasteSquareCells after cu) ηp ηa hunit)
    pIso aIso d hφ
  subst hv
  exact twoTermUnitLaw_of_map_eq_id hF action hD lin hs hq _ hlin h

end HodgeAtoms
