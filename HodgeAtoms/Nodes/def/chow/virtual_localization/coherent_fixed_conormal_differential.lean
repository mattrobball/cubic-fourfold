module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence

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

/-- The conormal differential of a coherently fixed closed substack, equipped with
the linearizations determined by its fixing modification. -/
@[blueprint "coherent_fixed_conormal_differential"]
def coherentFixedConormalDifferential : EquivariantConormalDifferentialData hF (trivialDmStackGroupAction G F) hGF hGGF :=
  (coherentFixedConormalExistence A α i e vertical hi hF hX hGF hGX hGGF).exists.choose

theorem coherentFixedConormalDifferential_spec :
    IsCoherentFixedConormal A α i e vertical hF hX hGF hGX hGGF
      (coherentFixedConormalDifferential A α i e vertical hi hF hX hGF hGX hGGF) :=
  (coherentFixedConormalExistence A α i e vertical hi hF hX hGF hGX hGGF).exists.choose_spec

end HodgeAtoms
