module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.action_squares_cartesian
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.linearization_public.dmBaseDifferentials
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.differential_square_iso
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change.is_two_cartesian_with_cell_of_is_fiberwise_equiv
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.linearization_laws.triple_map
import HodgeAtoms.Nodes.Concepts.dm_relative_differential_on_square

/-!
# Differentials over the group: the unit map and the projection of the triple product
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

/-- A square whose horizontal maps are identities is 2-Cartesian. -/
private theorem isTwoCartesian_of_eq_id {X B : StackInGroupoids.{u}} (p : StackInGroupoids.Hom X B)
    {g : StackInGroupoids.Hom X X} (hg : g = Pseudofunctor.StrongTrans.id X.toSchPseudofunctor) :
    IsTwoCartesian g p p (Pseudofunctor.StrongTrans.id B.toSchPseudofunctor) := by
  subst hg
  obtain ⟨sq, h₁, h₂, h₃, -⟩ := (isTwoCartesianWithCell_of_isFiberwiseEquiv
    (c := Bicategory.leftUnitor (B := SchPseudofunctor.{u}) p ≪≫
      (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) p).symm)
    (StackInGroupoids.Hom.isFiberwiseEquiv_id X)
    (StackInGroupoids.Hom.isFiberwiseEquiv_id B)).exists_square
  exact ⟨sq, h₁, h₂, h₃⟩

/-- The square over `S` of a map `G × X ⟶ X` over `S`. -/
noncomputable def actionProductBaseCell {S : Scheme.{u}} (G : Grp (Over S)) (X : FppfSliceStack S)
    (act : StackInGroupoids.Hom (groupSchemeActionProduct G.X (OnBase X)).X (OnBase X).X)
    (hOver : Pseudofunctor.StrongTrans.vcomp act (OnBase X).toBase =
      (groupSchemeActionProduct G.X (OnBase X)).toBase) :
    Cell((groupSchemeActionProduct G.X (OnBase X)).X, schemeStack S; act.vcomp (OnBase X).toBase,
      (actFst (S := S) (G := G.X) (OnBase X).toBase).vcomp (groupToBase (S := S) (G := G.X))) :=
  eqToIso hOver ≪≫
    (twoFibreProductComm.{u, u + 1} (groupToBase (S := S) (G := G.X)) (OnBase X).toBase).symm

variable {S : Scheme.{u}} {G : Grp (Over S)} {X : FppfSliceStack S}
  (hX : IsDeligneMumford (OnBase X).X)
  (hGX : IsDeligneMumford (groupSchemeActionProduct G.X (OnBase X)).X)

/-- The differential of the unit map `X ⟶ G × X` over the unit of `G` is an isomorphism. -/
theorem exists_unitMap_differential
    (p : (dmModulePullback (groupSchemeActionProjectionPseudofunctor G.X (OnBase X)) hX hGX).obj
      (dmBaseDifferentials hX (OnBase X).toBase) ≅
        dmBaseDifferentials hGX (actFst (S := S) (G := G.X) (OnBase X).toBase))
    (hp : DmRelativeDifferentialOnSections (schemeStack_isDeligneMumford S) hX
      (schemeStack_isDeligneMumford G.X.left) hGX (OnBase X).toBase
      (actFst (S := S) (G := G.X) (OnBase X).toBase)
      (groupSchemeActionProjectionPseudofunctor G.X (OnBase X)) p.hom) :
    ∃ d : (dmModulePullback (trivialDmStackGroupAction G X).unitMap hGX hX).obj
        (dmBaseDifferentials hGX (actFst (S := S) (G := G.X) (OnBase X).toBase)) ⟶
          dmBaseDifferentials hX (OnBase X).toBase,
      DmRelativeDifferentialOnSections (schemeStack_isDeligneMumford G.X.left) hGX
        (schemeStack_isDeligneMumford S) hX (actFst (S := S) (G := G.X) (OnBase X).toBase)
        (OnBase X).toBase (trivialDmStackGroupAction G X).unitMap d ∧ IsIso d := by
  obtain ⟨d, hd, -⟩ := dmRelativeDifferentialOnSquare (schemeStack_isDeligneMumford G.X.left) hGX
    (schemeStack_isDeligneMumford S) hX (actFst (S := S) (G := G.X) (OnBase X).toBase)
    (OnBase X).toBase (trivialDmStackGroupAction G X).unitMap _
    (eqToIso (trivialDmStackGroupAction G X).unitMap_fst)
  refine ⟨d, hd, isIso_dmRelativeDifferential_of_comp (schemeStack_isDeligneMumford S)
    (schemeStack_isDeligneMumford G.X.left) (schemeStack_isDeligneMumford S) hX hGX hX
    (OnBase X).toBase (actFst (S := S) (G := G.X) (OnBase X).toBase) (OnBase X).toBase
    (trivialDmStackGroupAction G X).unitMap
    (groupSchemeActionProjectionPseudofunctor G.X (OnBase X))
    (Pseudofunctor.StrongTrans.id (schemeStack S).toSchPseudofunctor) ?_
    (isTwoCartesian_of_eq_id _ (trivialDmStackGroupAction G X).unitMap_snd) hd hp⟩
  exact Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
      (eqToIso (trivialDmStackGroupAction G X).unitMap_snd) (OnBase X).toBase ≪≫
    Bicategory.leftUnitor (B := SchPseudofunctor.{u}) (OnBase X).toBase ≪≫
      (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) (OnBase X).toBase).symm

/-- The differential of the projection `(G × G) × X ⟶ G × X` to the last two factors is an
isomorphism. -/
theorem exists_faceDrop_differential
    (hGGX : IsDeligneMumford (tripDom (S := S) (G := G.X) (OnBase X).toBase))
    (p : (dmModulePullback (groupSchemeActionProjectionPseudofunctor G.X (OnBase X)) hX hGX).obj
      (dmBaseDifferentials hX (OnBase X).toBase) ≅
        dmBaseDifferentials hGX (actFst (S := S) (G := G.X) (OnBase X).toBase))
    (hp : DmRelativeDifferentialOnSections (schemeStack_isDeligneMumford S) hX
      (schemeStack_isDeligneMumford G.X.left) hGX (OnBase X).toBase
      (actFst (S := S) (G := G.X) (OnBase X).toBase)
      (groupSchemeActionProjectionPseudofunctor G.X (OnBase X)) p.hom) :
    ∃ d : (dmModulePullback (trivialDmStackGroupAction G X).faceDrop hGX hGGX).obj
        (dmBaseDifferentials hGX (actFst (S := S) (G := G.X) (OnBase X).toBase)) ⟶
          (sheafDifferentialPair (inducedEtaleRingedToposMorphism
            (tripFst (S := S) (G := G.X) (OnBase X).toBase)
            (gSq_isDeligneMumford G) hGGX).structureMap).1,
      DmRelativeDifferentialOnSections (schemeStack_isDeligneMumford G.X.left) hGX
        (gSq_isDeligneMumford G) hGGX (actFst (S := S) (G := G.X) (OnBase X).toBase)
        (tripFst (S := S) (G := G.X) (OnBase X).toBase) (trivialDmStackGroupAction G X).faceDrop d ∧
      IsIso d := by
  obtain ⟨d, hd, -⟩ := dmRelativeDifferentialOnSquare (schemeStack_isDeligneMumford G.X.left) hGX
    (gSq_isDeligneMumford G) hGGX (actFst (S := S) (G := G.X) (OnBase X).toBase)
    (tripFst (S := S) (G := G.X) (OnBase X).toBase) (trivialDmStackGroupAction G X).faceDrop _
    (eqToIso (trivialDmStackGroupAction G X).faceDrop_fst)
  have cart : ∀ {q : StackInGroupoids.Hom (tripDom (S := S) (G := G.X) (OnBase X).toBase)
      (OnBase X).X} (_ : q = TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
        (gSqToS (S := S) (G := G.X)) (OnBase X).toBase),
      IsTwoCartesian q (tripFst (S := S) (G := G.X) (OnBase X).toBase) (OnBase X).toBase
        (gSqToS (S := S) (G := G.X)) := by
    intro q hq
    subst hq
    exact isTwoCartesian_snd_fst (gSqToS (S := S) (G := G.X)) (OnBase X).toBase
  refine ⟨d, hd, isIso_dmRelativeDifferential_of_comp (gSq_isDeligneMumford G)
    (schemeStack_isDeligneMumford G.X.left) (schemeStack_isDeligneMumford S) hGGX hGX hX
    (tripFst (S := S) (G := G.X) (OnBase X).toBase)
    (actFst (S := S) (G := G.X) (OnBase X).toBase) (OnBase X).toBase
    (trivialDmStackGroupAction G X).faceDrop
    (groupSchemeActionProjectionPseudofunctor G.X (OnBase X)) (gSqToS (S := S) (G := G.X)) ?_
    (cart (trivialDmStackGroupAction G X).faceDrop_snd) hd hp⟩
  exact Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
      (eqToIso (trivialDmStackGroupAction G X).faceDrop_snd) (OnBase X).toBase ≪≫
    (twoFibreProductComm.{u, u + 1} (gSqToS (S := S) (G := G.X)) (OnBase X).toBase).symm

end HodgeAtoms
