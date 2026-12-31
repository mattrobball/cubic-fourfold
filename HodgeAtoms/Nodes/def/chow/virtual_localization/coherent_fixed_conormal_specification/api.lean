module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_specification
import all HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_specification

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

/-- The defining condition of IsCoherentFixedConormal. -/
theorem IsCoherentFixedConormal_def (D : EquivariantConormalDifferentialData hF (trivialDmStackGroupAction G F) hGF hGGF) :
    IsCoherentFixedConormal A α i e vertical hF hX hGF hGX hGGF D ↔
    let prF := groupSchemeActionProjectionPseudofunctor G.X (OnBase F)
    let prX := groupSchemeActionProjectionPseudofunctor G.X (OnBase X)
    let j := (groupSchemeActionProductMap G.X i).left
    let act := (coherentActionMorphism A).left
    let fix : (prF ≫ i.left : (groupSchemeActionProduct G.X (OnBase F)).X.toSchPseudofunctor ⟶
      (OnBase X).X.toSchPseudofunctor) ≅ j ≫ act := Bicategory.whiskerRightIso (trivialCoherentActionUnitCell G F) i.left ≪≫
      coherentActionMorphismCell (BaseAct(G,F)) A α i e vertical
    let before : (prF ≫ i.left : (groupSchemeActionProduct G.X (OnBase F)).X.toSchPseudofunctor ⟶
      (OnBase X).X.toSchPseudofunctor) ≅ j ≫ prX :=
      eqToIso (groupSchemeActionProductMap_projections G.X i).2.symm
    let Ω := dmBaseDifferentials hX (OnBase X).toBase
    let C := dmConormalModule i.left hX hF
    let fst := actFst (G := G.X) (OnBase X).toBase
    let base := groupToBase (G := G.X)
    Flat G.X.hom ∧ Stack.IsClosedImmersion i.left ∧ D.conormal = C ∧ D.differentials = (dmModulePullback i.left hX hF).obj Ω ∧
      HEq D.differential (dmConormalDifferential hF hX (schemeStack_isDeligneMumford S)
        i.left (OnBase X).toBase) ∧
      (SheafOfModules.isQuasicoherent (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing (OnBase F).X.toSchPseudofunctor))) C ∧
      (SheafOfModules.isQuasicoherent (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing (OnBase F).X.toSchPseudofunctor))) ((dmModulePullback i.left hX hF).obj Ω) ∧
      (∀ e' vertical', fix = Bicategory.whiskerRightIso (trivialCoherentActionUnitCell G F) i.left ≪≫
        coherentActionMorphismCell (BaseAct(G,F)) A α i e' vertical') ∧
      IsFlatMorphismDMStacks prX ∧ IsFlatMorphismDMStacks act ∧
      IsTwoCartesianWithCell (F := (OnBase F).X) (X := (OnBase X).X)
        (F' := (groupSchemeActionProduct G.X (OnBase F)).X) (X' := (groupSchemeActionProduct G.X (OnBase X)).X) i.left prX prF j before ∧ IsTwoCartesianWithCell (F := (OnBase F).X) (X := (OnBase X).X)
        (F' := (groupSchemeActionProduct G.X (OnBase F)).X) (X' := (groupSchemeActionProduct G.X (OnBase X)).X) i.left act prF j fix ∧
      IsTwoCartesian prX fst (OnBase X).toBase base ∧ IsTwoCartesian act fst (OnBase X).toBase base ∧
      IsCoherentFixedConormalLinearization A α i e vertical hF hX hGF hGX hGGF D := by
  rfl

end HodgeAtoms
