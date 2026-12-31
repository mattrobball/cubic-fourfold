module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.conormal_pasting_ext
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.common_target_unit
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.descent_compare

/-!
# The unit law of the conormal linearization
-/

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

/-- The unit law for the quotient of two base changes of conormal modules, for an action that is
the projection: the square of the unit sections is enough. -/
theorem twoTermUnitLaw_of_dmConormalBaseChange {S : Scheme.{u}} {G : Over S} [GrpObj G]
    {F X X' : StackInGroupoids.{u}} {toBase : StackInGroupoids.Hom F (schemeStack S)}
    (hF : IsDeligneMumford F) (hX : IsDeligneMumford X)
    (action : DmStackGroupAction (G := G) F toBase)
    (hD : IsDeligneMumford (groupSchemeActionProduct G ⟨F, toBase⟩).X)
    (hX' : IsDeligneMumford X') (i : StackInGroupoids.Hom F X)
    (lin : (dmModulePullback (groupSchemeActionProjectionPseudofunctor G ⟨F, toBase⟩)
        hF hD).obj (dmConormalModule i hX hF) ≅
      (dmModulePullback action.smul hF hD).obj (dmConormalModule i hX hF))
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
    [IsIso (dmConormalBaseChange hF hX hD hX' i p q j before)]
    [IsIso (dmConormalBaseChange hF hX hD hX' i a q j after)]
    [IsIso (dmConormalBaseChange hD hX' hF hX j uX v i cu)]
    (hlin : HEq lin.hom (asIso (dmConormalBaseChange hF hX hD hX' i p q j before) ≪≫
      (asIso (dmConormalBaseChange hF hX hD hX' i a q j after)).symm).hom) :
    twoTermUnitLaw S G hF action hD lin := by
  have h := map_dmConormalBaseChange_quotient_eq_id hF hX hD hX' hF hX i q j p a before after v uX
    i cu (ηa ≪≫ ηp.symm)
    (cell_whisker_quotient i (pasteSquareCells before cu) (pasteSquareCells after cu) ηp ηa hunit)
  subst hv
  exact twoTermUnitLaw_of_map_eq_id hF action hD lin hs hq _ hlin h

end HodgeAtoms
