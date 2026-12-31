module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_specification
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.action_squares_cartesian
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_specification.linearization.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.action_flat_squares
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.lin_laws
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.shear_pasting
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.shear_equivalence
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.projection_cartesian
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.dm_conormal_base_change_iso.base_change_iso

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory.Pseudofunctor
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2
local notation "BaseAct(" G "," F ")" => trivialCoherentAction (yonedaGrp.obj G) (F).val

variable {S : Scheme.{u}} {G : Grp (Over S)} [Flat G.X.hom]
  {F X : FppfSliceStack S} (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
  (α : (BaseAct(G,F)).action ⟶ A.action)
  (i : StackOver.Hom (OnBase F) (OnBase X))
  (e : CoGrothendieck.map i.left ⋙ sliceExtensionTotalComparison X.val ≅
    sliceExtensionTotalComparison F.val ⋙ CoGrothendieck.map
      (show F.val ⟶ X.val from (BaseAct(G,F)).restrict ▸ A.restrict ▸
        (yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft α))
  (vertical : ∀ z, (CoGrothendieck.forget X.val).IsHomLift
    (𝟙 ((sliceExtensionTotalComparison F.val).obj z).base) (e.hom.app z))
  (hi : Stack.IsClosedImmersion i.left)
  (hF : IsDeligneMumford (OnBase F).X) (hX : IsDeligneMumford (OnBase X).X)
  (hGF : IsDeligneMumford (groupSchemeActionProduct G.X (OnBase F)).X)
  (hGX : IsDeligneMumford (groupSchemeActionProduct G.X (OnBase X)).X)
  (hGGF : IsDeligneMumford (tripDom (G := G.X) (OnBase F).toBase))

include hi in
/-- The base changes of the conormal module along the projection square and along the fixing
square are isomorphisms. -/
theorem coherentFixedConormal_isIso_baseChanges :
    let prF := groupSchemeActionProjectionPseudofunctor G.X (OnBase F)
    let prX := groupSchemeActionProjectionPseudofunctor G.X (OnBase X)
    let j := (groupSchemeActionProductMap G.X i).left
    let act := (coherentActionMorphism A).left
    let fix : (prF ≫ i.left : (groupSchemeActionProduct G.X (OnBase F)).X.toSchPseudofunctor ⟶
      (OnBase X).X.toSchPseudofunctor) ≅ j ≫ act :=
      Bicategory.whiskerRightIso (trivialCoherentActionUnitCell G F) i.left ≪≫
        coherentActionMorphismCell (BaseAct(G,F)) A α i e vertical
    let before : (prF ≫ i.left : (groupSchemeActionProduct G.X (OnBase F)).X.toSchPseudofunctor ⟶
      (OnBase X).X.toSchPseudofunctor) ≅ j ≫ prX :=
      eqToIso (groupSchemeActionProductMap_projections G.X i).2.symm
    IsIso (dmConormalBaseChange hF hX hGF hGX i.left prX prF j before) ∧
      IsIso (dmConormalBaseChange hF hX hGF hGX i.left act prF j fix) := by
  intro prF prX j act fix before
  obtain ⟨hFlatPr, hFlatAct, hCartBefore, hCartFix, -, -⟩ :=
    coherentFixedConormal_flat_squares A α i e vertical
  exact ⟨isIso_of_isDmConormalBaseChange hF hX hGF hGX i.left prX prF j before hi hFlatPr
      hCartBefore _ (dmConormalBaseChange_spec hF hX hGF hGX i.left prX prF j before),
    isIso_of_isDmConormalBaseChange hF hX hGF hGX i.left act prF j fix hi hFlatAct hCartFix
      _ (dmConormalBaseChange_spec hF hX hGF hGX i.left act prF j fix)⟩

/-- The relative differentials of the target pull back along the projection and along the
action to the relative differentials of the product over the group. -/
theorem coherentFixedConormal_exists_differentials :
    ∃ (p : (dmModulePullback (groupSchemeActionProjectionPseudofunctor G.X (OnBase X)) hX hGX).obj
          (dmBaseDifferentials hX (OnBase X).toBase) ≅
          dmBaseDifferentials hGX (actFst (G := G.X) (OnBase X).toBase))
      (a : (dmModulePullback (coherentActionMorphism A).left hX hGX).obj
          (dmBaseDifferentials hX (OnBase X).toBase) ≅
          dmBaseDifferentials hGX (actFst (G := G.X) (OnBase X).toBase)),
      DmRelativeDifferentialOnSections (schemeStack_isDeligneMumford S) hX
        (schemeStack_isDeligneMumford G.X.left) hGX (OnBase X).toBase
        (actFst (G := G.X) (OnBase X).toBase)
        (groupSchemeActionProjectionPseudofunctor G.X (OnBase X)) p.hom ∧
      DmRelativeDifferentialOnSections (schemeStack_isDeligneMumford S) hX
        (schemeStack_isDeligneMumford G.X.left) hGX (OnBase X).toBase
        (actFst (G := G.X) (OnBase X).toBase) (coherentActionMorphism A).left a.hom := by
  obtain ⟨p, hp⟩ := (dmRelativeDifferentialBaseChange (schemeStack_isDeligneMumford S) hX
    (schemeStack_isDeligneMumford G.X.left) hGX (OnBase X).toBase
    (actFst (G := G.X) (OnBase X).toBase) (groupToBase (G := G.X))
    (groupSchemeActionProjectionPseudofunctor G.X (OnBase X))
    (isTwoCartesian_groupSchemeActionProjection (G := G.X) (toBaseX := (OnBase X).toBase))).exists
  obtain ⟨a, ha⟩ := (dmRelativeDifferentialBaseChange (schemeStack_isDeligneMumford S) hX
    (schemeStack_isDeligneMumford G.X.left) hGX (OnBase X).toBase
    (actFst (G := G.X) (OnBase X).toBase) (groupToBase (G := G.X))
    (coherentActionMorphism A).left
    (isTwoCartesian_of_actionShear_isEquivalence (coherentActionMorphism A).left
      (coherentActionMorphism A).w (coherentActionShear_isEquivalence A))).exists
  exact ⟨p, a, hp, ha⟩

/-- Linearizations of the conormal module and of the pulled back differentials which are given by
the base change isomorphisms satisfy the linearization clause of the coherent fixed conormal
specification. -/
theorem coherentFixedConormal_linearizationClause_of_heq
    (fix : (groupSchemeActionProjectionPseudofunctor G.X (OnBase F) ≫ i.left :
        (groupSchemeActionProduct G.X (OnBase F)).X.toSchPseudofunctor ⟶
          (OnBase X).X.toSchPseudofunctor) ≅
        (groupSchemeActionProductMap G.X i).left ≫ (coherentActionMorphism A).left)
    (hfix : fix = Bicategory.whiskerRightIso (trivialCoherentActionUnitCell G F) i.left ≪≫
      coherentActionMorphismCell (BaseAct(G,F)) A α i e vertical)
    (p : (dmModulePullback (groupSchemeActionProjectionPseudofunctor G.X (OnBase X)) hX hGX).obj
          (dmBaseDifferentials hX (OnBase X).toBase) ≅
          dmBaseDifferentials hGX (actFst (G := G.X) (OnBase X).toBase))
    (a : (dmModulePullback (coherentActionMorphism A).left hX hGX).obj
          (dmBaseDifferentials hX (OnBase X).toBase) ≅
          dmBaseDifferentials hGX (actFst (G := G.X) (OnBase X).toBase))
    (hp : DmRelativeDifferentialOnSections (schemeStack_isDeligneMumford S) hX
        (schemeStack_isDeligneMumford G.X.left) hGX (OnBase X).toBase
        (actFst (G := G.X) (OnBase X).toBase)
        (groupSchemeActionProjectionPseudofunctor G.X (OnBase X)) p.hom)
    (ha : DmRelativeDifferentialOnSections (schemeStack_isDeligneMumford S) hX
        (schemeStack_isDeligneMumford G.X.left) hGX (OnBase X).toBase
        (actFst (G := G.X) (OnBase X).toBase) (coherentActionMorphism A).left a.hom)
    [hb₁ : IsIso (dmConormalBaseChange hF hX hGF hGX i.left
      (groupSchemeActionProjectionPseudofunctor G.X (OnBase X))
      (groupSchemeActionProjectionPseudofunctor G.X (OnBase F))
      (groupSchemeActionProductMap G.X i).left (actionProductProjectionCell G i))]
    [hb₂ : IsIso (dmConormalBaseChange hF hX hGF hGX i.left (coherentActionMorphism A).left
      (groupSchemeActionProjectionPseudofunctor G.X (OnBase F))
      (groupSchemeActionProductMap G.X i).left
      fix)]
    (cLin : DmStackModuleLinearization S G.X hF (trivialDmStackGroupAction G F) hGF hGGF
        (dmConormalModule i.left hX hF))
    (dLin : DmStackModuleLinearization S G.X hF (trivialDmStackGroupAction G F) hGF hGGF
        ((dmModulePullback i.left hX hF).obj (dmBaseDifferentials hX (OnBase X).toBase)))
    (hcLin :
      HEq cLin.lin
        (asIso (dmConormalBaseChange hF hX hGF hGX i.left
          (groupSchemeActionProjectionPseudofunctor G.X (OnBase X))
          (groupSchemeActionProjectionPseudofunctor G.X (OnBase F))
          (groupSchemeActionProductMap G.X i).left (actionProductProjectionCell G i)) ≪≫
        (asIso (dmConormalBaseChange hF hX hGF hGX i.left (coherentActionMorphism A).left
          (groupSchemeActionProjectionPseudofunctor G.X (OnBase F))
          (groupSchemeActionProductMap G.X i).left fix)).symm))
    (hdLin :
      HEq dLin.lin
        (fixedModuleDescentIso i.left (groupSchemeActionProductMap G.X i).left
          (groupSchemeActionProjectionPseudofunctor G.X (OnBase X)) (coherentActionMorphism A).left
          (groupSchemeActionProjectionPseudofunctor G.X (OnBase F))
          (groupSchemeActionProjectionPseudofunctor G.X (OnBase F))
          (actionProductProjectionCell G i) fix hX hF hGX hGF
          (dmBaseDifferentials hX (OnBase X).toBase) (p ≪≫ a.symm))) :
      IsCoherentFixedConormalLinearization A α i e vertical hF hX hGF hGX hGGF
        ⟨dmConormalModule i.left hX hF,
          (dmModulePullback i.left hX hF).obj (dmBaseDifferentials hX (OnBase X).toBase),
          dmConormalDifferential hF hX (schemeStack_isDeligneMumford S) i.left (OnBase X).toBase,
          cLin, dLin⟩ := by
  subst hfix
  rw [IsCoherentFixedConormalLinearization_def]
  exact ⟨hb₁, hb₂, hcLin, p, a, hp, ha, hdLin⟩

end HodgeAtoms
