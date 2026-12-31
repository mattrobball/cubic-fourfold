module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_differential
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_specification.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.chart_qc

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory.Pseudofunctor
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option quotPrecheck false

local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2
local notation "BaseAct(" G "," F ")" => trivialCoherentAction (yonedaGrp.obj G) (F).val

/-- Both the conormal module and the pulled-back differentials in
`coherentFixedConormalDifferential` are quasi-coherent sheaves of modules on `F_et`. -/
theorem coherentFixedConormalDifferential_isQuasicoherent
    {S : Scheme.{u}} {G : Grp (Over S)} [Flat G.X.hom]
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
    (hGGF : IsDeligneMumford (tripDom (G := G.X) (OnBase F).toBase)) :
    let D := coherentFixedConormalDifferential A α i e vertical hi hF hX hGF hGX hGGF
    (SheafOfModules.isQuasicoherent (ringCatSheaf
      (structureSheafCommRing (OnBase F).X.toSchPseudofunctor))) D.conormal ∧
    (SheafOfModules.isQuasicoherent (ringCatSheaf
      (structureSheafCommRing (OnBase F).X.toSchPseudofunctor))) D.differentials := by
  dsimp only
  have hspec := (IsCoherentFixedConormal_def A α i e vertical hF hX hGF hGX hGGF _).mp
    (coherentFixedConormalDifferential_spec A α i e vertical hi hF hX hGF hGX hGGF)
  obtain ⟨_, _, hc, hd, _⟩ := hspec
  rw [hc, hd]
  exact dmConormal_and_pullbackDifferentials_isQuasicoherent (OnBase X).toBase i.left hi hF hX

end HodgeAtoms
