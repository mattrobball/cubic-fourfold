module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.trivial_lin_laws_api
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.fixing_pastes
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.linearization_public.dmConormalBaseChange
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.conormal_square_iso
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.conormal_pasting_ext
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.conormal_cocycle
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.conormal_unit

/-!
# The laws of the isomorphism on the conormal module for the trivial action
-/

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2
local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

variable {S : Scheme.{u}} {G : Grp (Over S)} [Flat G.X.hom] {F X : FppfSliceStack S}
  (i : StackOver.Hom (OnBase F) (OnBase X)) (hi : IsClosedImmersion i.left)
  (hF : IsDeligneMumford (OnBase F).X) (hX : IsDeligneMumford (OnBase X).X)
  (hGF : IsDeligneMumford (groupSchemeActionProduct G.X (OnBase F)).X)
  (hGX : IsDeligneMumford (groupSchemeActionProduct G.X (OnBase X)).X)
  (hGGF : IsDeligneMumford (tripDom (S := S) (G := G.X) (OnBase F).toBase))
  (act : StackInGroupoids.Hom (groupSchemeActionProduct G.X (OnBase X)).X (OnBase X).X)
  (hOver : Pseudofunctor.StrongTrans.vcomp act (OnBase X).toBase =
    (groupSchemeActionProduct G.X (OnBase X)).toBase)
  (fix : Cell((groupSchemeActionProduct G.X (OnBase F)).X, (OnBase X).X;
    (groupSchemeActionProjectionPseudofunctor G.X (OnBase F)).vcomp i.left,
    (groupSchemeActionProductMap G.X i).left.vcomp act))

include hi

/-- The conormal base change along the unit square of the action products is an isomorphism. -/
theorem isIso_dmConormalBaseChange_unitProductSquareCell
    (hb₁ : IsIso (dmConormalBaseChange hF hX hGF hGX i.left
      (groupSchemeActionProjectionPseudofunctor G.X (OnBase X))
      (groupSchemeActionProjectionPseudofunctor G.X (OnBase F))
      (groupSchemeActionProductMap G.X i).left (actionProductProjectionCell G i))) :
    IsIso (dmConormalBaseChange hGF hGX hF hX (groupSchemeActionProductMap G.X i).left
      (trivialDmStackGroupAction G X).unitMap (trivialDmStackGroupAction G F).unitMap i.left
      (unitProductSquareCell G i)) :=
  isIso_dmConormalBaseChange_of_paste hF hX hGF hGX hF hX i.left _ _ _ _ _ i.left
    (actionProductProjectionCell G i) (unitProductSquareCell G i) hb₁
    (isIso_dmConormalBaseChange_of_eq_id hF hX i.left hi
      (trivialDmStackGroupAction G F).unitMap_snd (trivialDmStackGroupAction G X).unitMap_snd _)

/-- The conormal base change along the square of projections to the last two factors is an
isomorphism. -/
theorem isIso_dmConormalBaseChange_faceDropProductSquareCell
    (hGGX : IsDeligneMumford (tripDom (S := S) (G := G.X) (OnBase X).toBase))
    (hb₁ : IsIso (dmConormalBaseChange hF hX hGF hGX i.left
      (groupSchemeActionProjectionPseudofunctor G.X (OnBase X))
      (groupSchemeActionProjectionPseudofunctor G.X (OnBase F))
      (groupSchemeActionProductMap G.X i).left (actionProductProjectionCell G i))) :
    IsIso (dmConormalBaseChange hGF hGX hGGF hGGX (groupSchemeActionProductMap G.X i).left
      (trivialDmStackGroupAction G X).faceDrop (trivialDmStackGroupAction G F).faceDrop
      (tripActionProductMap G i) (faceDropProductSquareCell G i)) :=
  isIso_dmConormalBaseChange_of_paste hF hX hGF hGX hGGF hGGX i.left _ _ _ _ _
    (tripActionProductMap G i) (actionProductProjectionCell G i) (faceDropProductSquareCell G i) hb₁
    (isIso_dmConormalBaseChange_tripActionProductMap i hi hF hX hGGF hGGX
      (trivialDmStackGroupAction G F).faceDrop_snd (trivialDmStackGroupAction G X).faceDrop_snd _)

/-- The isomorphism on the conormal module given by the projection square and the fixing square
satisfies the unit law, when the fixing cell agrees with the identity cell along the unit. -/
theorem trivialAction_conormal_unitLaw
    [hb₁ : IsIso (dmConormalBaseChange hF hX hGF hGX i.left
      (groupSchemeActionProjectionPseudofunctor G.X (OnBase X))
      (groupSchemeActionProjectionPseudofunctor G.X (OnBase F))
      (groupSchemeActionProductMap G.X i).left (actionProductProjectionCell G i))]
    [IsIso (dmConormalBaseChange hF hX hGF hGX i.left act
      (groupSchemeActionProjectionPseudofunctor G.X (OnBase F))
      (groupSchemeActionProductMap G.X i).left fix)]
    (ηa : Cell((OnBase X).X, (OnBase X).X; (trivialDmStackGroupAction G X).unitMap.vcomp act,
      Pseudofunctor.StrongTrans.id (OnBase X).X.toSchPseudofunctor))
    (hunit : IsFixingUnitCompatible G i act fix ηa) :
    twoTermUnitLaw S G.X hF (trivialDmStackGroupAction G F) hGF
      (trivialActionLinIso G F hF hGF
        (asIso (dmConormalBaseChange hF hX hGF hGX i.left
          (groupSchemeActionProjectionPseudofunctor G.X (OnBase X))
          (groupSchemeActionProjectionPseudofunctor G.X (OnBase F))
          (groupSchemeActionProductMap G.X i).left (actionProductProjectionCell G i)) ≪≫
        (asIso (dmConormalBaseChange hF hX hGF hGX i.left act
          (groupSchemeActionProjectionPseudofunctor G.X (OnBase F))
          (groupSchemeActionProductMap G.X i).left fix)).symm)) := by
  haveI := isIso_dmConormalBaseChange_unitProductSquareCell i hi hF hX hGF hGX hb₁
  exact twoTermUnitLaw_of_dmConormalBaseChange hF hX (trivialDmStackGroupAction G F) hGF hGX
    i.left _ rfl (trivialDmStackGroupAction_smul_eq_proj G F).symm rfl
    (groupSchemeActionProductMap G.X i).left
    (groupSchemeActionProjectionPseudofunctor G.X (OnBase X)) act
    (actionProductProjectionCell G i) fix (trivialDmStackGroupAction G X).unitMap
    (unitProductSquareCell G i) (eqToIso (trivialDmStackGroupAction G X).unitMap_snd) ηa hunit
    (trivialActionLinIso_hom_heq G F hF hGF _)

/-- The isomorphism on the conormal module given by the projection square and the fixing square
satisfies the cocycle law, when the fixing cell is multiplicative. -/
theorem trivialAction_conormal_cocycleLaw
    [hb₁ : IsIso (dmConormalBaseChange hF hX hGF hGX i.left
      (groupSchemeActionProjectionPseudofunctor G.X (OnBase X))
      (groupSchemeActionProjectionPseudofunctor G.X (OnBase F))
      (groupSchemeActionProductMap G.X i).left (actionProductProjectionCell G i))]
    [IsIso (dmConormalBaseChange hF hX hGF hGX i.left act
      (groupSchemeActionProjectionPseudofunctor G.X (OnBase F))
      (groupSchemeActionProductMap G.X i).left fix)]
    (ηm : Cell(tripDom (S := S) (G := G.X) (OnBase X).toBase, (OnBase X).X;
      (trivialDmStackGroupAction G X).mulWhisker.vcomp act,
      (coherentActionWhiskerMap G act hOver).vcomp act))
    (hmul : IsFixingMulCompatible G i act hOver fix ηm) :
    twoTermCocycleLaw S G.X hF (trivialDmStackGroupAction G F) hGF hGGF
      (trivialActionLinIso G F hF hGF
        (asIso (dmConormalBaseChange hF hX hGF hGX i.left
          (groupSchemeActionProjectionPseudofunctor G.X (OnBase X))
          (groupSchemeActionProjectionPseudofunctor G.X (OnBase F))
          (groupSchemeActionProductMap G.X i).left (actionProductProjectionCell G i)) ≪≫
        (asIso (dmConormalBaseChange hF hX hGF hGX i.left act
          (groupSchemeActionProjectionPseudofunctor G.X (OnBase F))
          (groupSchemeActionProductMap G.X i).left fix)).symm)) := by
  have hGGX : IsDeligneMumford (tripDom (S := S) (G := G.X) (OnBase X).toBase) :=
    tripDom_isDeligneMumford G hX
  haveI := isIso_dmConormalBaseChange_faceDropProductSquareCell i hi hF hX hGF hGX hGGF hGGX hb₁
  exact twoTermCocycleLaw_of_dmConormalBaseChange hF hX (trivialDmStackGroupAction G F) hGF hGX
    hGGF hGGX i.left _ rfl rfl rfl (trivialDmStackGroupAction_smul_eq_proj G F).symm rfl _ _ act
    (actionProductProjectionCell G i) fix (tripActionProductMap G i) (mulProductSquareCell G i)
    (actionWhiskerProductSquareCell G i act hOver fix) (faceDropProductSquareCell G i)
    ((trivialDmStackGroupAction G F).mulWhisker_snd.trans
      (trivialDmStackGroupAction G F).faceDrop_snd.symm)
    (((trivialDmStackGroupAction G F).mulWhisker_snd.trans
      (trivialDmStackGroupAction G F).faceDrop_snd.symm).trans
        (trivialAction_actWhisker_snd G F).symm)
    (trivialAction_actWhisker_snd G F)
    (eqToIso ((trivialDmStackGroupAction G X).mulWhisker_snd.trans
      (trivialDmStackGroupAction G X).faceDrop_snd.symm)) ηm
    (coherentActionWhiskerMap_sndIso G act hOver) (coherentAction_hmr_cell_eq G i) hmul
    (coherentAction_hbr_cell_eq G i act hOver fix) (trivialActionLinIso_inv_heq G F hF hGF _)

end HodgeAtoms
