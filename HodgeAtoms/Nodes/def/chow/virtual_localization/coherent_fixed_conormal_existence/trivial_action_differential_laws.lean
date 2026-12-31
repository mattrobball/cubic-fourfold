module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.trivial_lin_laws_api
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.fixing_pastes
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.laws_of_differentials
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.base_differentials
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.linearization_public.dmBaseDifferentials
public import HodgeAtoms.Nodes.Concepts.fixed_module_descent_iso
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.linearization_laws.triple_map

/-!
# The laws of the isomorphism on the pulled back differentials for the trivial action
-/

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2
local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

variable {S : Scheme.{u}} {G : Grp (Over S)} {F X : FppfSliceStack S}
  (hX : IsDeligneMumford (OnBase X).X)
  (hGX : IsDeligneMumford (groupSchemeActionProduct G.X (OnBase X)).X)
  (i : StackOver.Hom (OnBase F) (OnBase X))
  (hF : IsDeligneMumford (OnBase F).X)
  (hGF : IsDeligneMumford (groupSchemeActionProduct G.X (OnBase F)).X)
  (hGGF : IsDeligneMumford (tripDom (S := S) (G := G.X) (OnBase F).toBase))
  (act : StackInGroupoids.Hom (groupSchemeActionProduct G.X (OnBase X)).X (OnBase X).X)
  (hOver : Pseudofunctor.StrongTrans.vcomp act (OnBase X).toBase =
    (groupSchemeActionProduct G.X (OnBase X)).toBase)
  (fix : Cell((groupSchemeActionProduct G.X (OnBase F)).X, (OnBase X).X;
    (groupSchemeActionProjectionPseudofunctor G.X (OnBase F)).vcomp i.left,
    (groupSchemeActionProductMap G.X i).left.vcomp act))
  (p : (dmModulePullback (groupSchemeActionProjectionPseudofunctor G.X (OnBase X)) hX hGX).obj
    (dmBaseDifferentials hX (OnBase X).toBase) ≅
      dmBaseDifferentials hGX (actFst (S := S) (G := G.X) (OnBase X).toBase))
  (a : (dmModulePullback act hX hGX).obj (dmBaseDifferentials hX (OnBase X).toBase) ≅
    dmBaseDifferentials hGX (actFst (S := S) (G := G.X) (OnBase X).toBase))
  (hp : DmRelativeDifferentialOnSections (schemeStack_isDeligneMumford S) hX
    (schemeStack_isDeligneMumford G.X.left) hGX (OnBase X).toBase
    (actFst (S := S) (G := G.X) (OnBase X).toBase)
    (groupSchemeActionProjectionPseudofunctor G.X (OnBase X)) p.hom)
  (ha : DmRelativeDifferentialOnSections (schemeStack_isDeligneMumford S) hX
    (schemeStack_isDeligneMumford G.X.left) hGX (OnBase X).toBase
    (actFst (S := S) (G := G.X) (OnBase X).toBase) act a.hom)

include hOver hp ha

/-- The isomorphism on the pulled back differentials given by the projection and the action
satisfies the unit law, when the fixing cell agrees with the identity cell along the unit. -/
theorem trivialAction_differential_unitLaw
    (ηa : Cell((OnBase X).X, (OnBase X).X; (trivialDmStackGroupAction G X).unitMap.vcomp act,
      Pseudofunctor.StrongTrans.id (OnBase X).X.toSchPseudofunctor))
    (hunit : IsFixingUnitCompatible G i act fix ηa) :
    twoTermUnitLaw S G.X hF (trivialDmStackGroupAction G F) hGF
      (trivialActionLinIso G F hF hGF
        (fixedModuleDescentIso i.left (groupSchemeActionProductMap G.X i).left
          (groupSchemeActionProjectionPseudofunctor G.X (OnBase X)) act
          (groupSchemeActionProjectionPseudofunctor G.X (OnBase F))
          (groupSchemeActionProjectionPseudofunctor G.X (OnBase F))
          (actionProductProjectionCell G i) fix hX hF hGX hGF
          (dmBaseDifferentials hX (OnBase X).toBase) (p ≪≫ a.symm))) := by
  exact twoTermUnitLaw_of_differentials hF hX (trivialDmStackGroupAction G F) hGF hGX
    (schemeStack_isDeligneMumford G.X.left) (schemeStack_isDeligneMumford S)
    (actFst (S := S) (G := G.X) (OnBase X).toBase) (OnBase X).toBase
    i.left _ rfl (trivialDmStackGroupAction_smul_eq_proj G F).symm rfl
    (groupSchemeActionProductMap G.X i).left
    (groupSchemeActionProjectionPseudofunctor G.X (OnBase X)) act
    (actionProductProjectionCell G i) fix (trivialDmStackGroupAction G X).unitMap
    (unitProductSquareCell G i) (eqToIso (trivialDmStackGroupAction G X).unitMap_snd) ηa hunit
    p a (trivialActionLinIso_hom_heq G F hF hGF _) hp ha
    (eqToIso (trivialDmStackGroupAction G X).unitMap_fst) (actionProductBaseCell G X act hOver)
    (exists_unitMap_differential (G := G) (X := X) hX hGX p hp)

/-- The isomorphism on the pulled back differentials given by the projection and the action
satisfies the cocycle law, when the fixing cell is multiplicative. -/
theorem trivialAction_differential_cocycleLaw
    (ηm : Cell(tripDom (S := S) (G := G.X) (OnBase X).toBase, (OnBase X).X;
      (trivialDmStackGroupAction G X).mulWhisker.vcomp act,
      (coherentActionWhiskerMap G act hOver).vcomp act))
    (hmul : IsFixingMulCompatible G i act hOver fix ηm) :
    twoTermCocycleLaw S G.X hF (trivialDmStackGroupAction G F) hGF hGGF
      (trivialActionLinIso G F hF hGF
        (fixedModuleDescentIso i.left (groupSchemeActionProductMap G.X i).left
          (groupSchemeActionProjectionPseudofunctor G.X (OnBase X)) act
          (groupSchemeActionProjectionPseudofunctor G.X (OnBase F))
          (groupSchemeActionProjectionPseudofunctor G.X (OnBase F))
          (actionProductProjectionCell G i) fix hX hF hGX hGF
          (dmBaseDifferentials hX (OnBase X).toBase) (p ≪≫ a.symm))) := by
  have hGGX : IsDeligneMumford (tripDom (S := S) (G := G.X) (OnBase X).toBase) :=
    tripDom_isDeligneMumford G hX
  exact twoTermCocycleLaw_of_differentials hF hX (trivialDmStackGroupAction G F) hGF hGX
    hGGF hGGX (gSq_isDeligneMumford G) (schemeStack_isDeligneMumford G.X.left)
    (schemeStack_isDeligneMumford S) (tripFst (S := S) (G := G.X) (OnBase X).toBase)
    (actFst (S := S) (G := G.X) (OnBase X).toBase) (OnBase X).toBase
    i.left _ rfl rfl rfl (trivialDmStackGroupAction_smul_eq_proj G F).symm rfl
    (groupSchemeActionProductMap G.X i).left
    (groupSchemeActionProjectionPseudofunctor G.X (OnBase X)) act
    (actionProductProjectionCell G i) fix (tripActionProductMap G i) (mulProductSquareCell G i)
    (actionWhiskerProductSquareCell G i act hOver fix) (faceDropProductSquareCell G i)
    ((trivialDmStackGroupAction G F).mulWhisker_snd.trans
      (trivialDmStackGroupAction G F).faceDrop_snd.symm)
    (trivialAction_actWhisker_eq_mulWhisker G F).symm (trivialAction_actWhisker_snd G F)
    (eqToIso ((trivialDmStackGroupAction G X).mulWhisker_snd.trans
      (trivialDmStackGroupAction G X).faceDrop_snd.symm)) ηm
    (coherentActionWhiskerMap_sndIso G act hOver) (coherentAction_hmr_cell_eq G i) hmul
    (coherentAction_hbr_cell_eq G i act hOver fix) p a
    (trivialActionLinIso_inv_heq G F hF hGF _) hp ha
    (eqToIso (trivialDmStackGroupAction G X).mulWhisker_fst)
    (coherentActionWhiskerMap_fstIso G act hOver)
    (actionProductBaseCell G X (groupSchemeActionProjectionPseudofunctor G.X (OnBase X)) rfl)
    (actionProductBaseCell G X act hOver)
    (exists_faceDrop_differential (G := G) (X := X) hX hGX hGGX p hp)

end HodgeAtoms
