module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_specification
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_specification.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.action_flat_squares
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.linearization_clause
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.lin_laws
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.uniqueness
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.fix_independent
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.chart_qc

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

include hi
/-- Flat base change and the coherence of the fixing modification supply the
specified sheaves and linearizations, uniquely. -/
@[blueprint "coherent_fixed_conormal_existence"]
theorem coherentFixedConormalExistence :
    ∃! D : EquivariantConormalDifferentialData hF (trivialDmStackGroupAction G F) hGF hGGF, IsCoherentFixedConormal A α i e vertical hF hX hGF hGX hGGF D := by
  obtain ⟨hb₁, hb₂⟩ :=
    coherentFixedConormal_isIso_baseChanges A α i e vertical hi hF hX hGF hGX
  obtain ⟨p, a, hp, ha⟩ := coherentFixedConormal_exists_differentials A hX hGX
  obtain ⟨cLin, dLin, hcLin, hdLin⟩ :=
    coherentFixedConormal_exists_linearizations A α i e vertical hi hF hX hGF hGX hGGF _ rfl
      (hb₁ := hb₁) (hb₂ := hb₂) p a hp ha
  have hLin := coherentFixedConormal_linearizationClause_of_heq A α i e vertical hF hX hGF
    hGX hGGF _ rfl p a hp ha (hb₁ := hb₁) (hb₂ := hb₂) cLin dLin hcLin hdLin
  obtain ⟨hFlatPr, hFlatAct, hCartBefore, hCartFix, hCartPr, hCartAct⟩ :=
    coherentFixedConormal_flat_squares A α i e vertical
  obtain ⟨hCqc, hΩqc⟩ :=
    dmConormal_and_pullbackDifferentials_isQuasicoherent (OnBase X).toBase i.left hi hF hX
  have hD := (IsCoherentFixedConormal_def A α i e vertical hF hX hGF hGX hGGF
    ⟨dmConormalModule i.left hX hF,
      (dmModulePullback i.left hX hF).obj (dmBaseDifferentials hX (OnBase X).toBase),
      dmConormalDifferential hF hX (schemeStack_isDeligneMumford S) i.left (OnBase X).toBase,
      cLin, dLin⟩).mpr
    ⟨inferInstance, hi, rfl, rfl, HEq.rfl, hCqc, hΩqc,
      fun e' vertical' =>
        coherentFixedCell_eq_of_isClosedImmersion A α i hi e e' vertical vertical',
      hFlatPr, hFlatAct, hCartBefore, hCartFix, hCartPr, hCartAct, hLin⟩
  exact ⟨_, hD, fun _ hD' => IsCoherentFixedConormal.unique A α i e vertical
    hF hX hGF hGX hGGF hD hD'⟩

end HodgeAtoms
