module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_specification
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_specification.api

/-!
# The data of the conormal differential, written out
-/

public section

open CategoryTheory Opposite Limits AlgebraicGeometry CartesianMonoidalCategory MonoidalCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory.Pseudofunctor
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

attribute [local instance] CategoryTheory.uliftCategory

local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2
local notation "BaseAct(" G "," F ")" => trivialCoherentAction (yonedaGrp.obj G) (F).val
local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

/-- Data whose modules and map are known, with a property `P`, are given by two linearizations. -/
private theorem equivariantConormalDifferentialData_exists_eq {S : Scheme.{u}} {G : Over S} [GrpObj G]
    {F : StackInGroupoids.{u}} {b : StackInGroupoids.Hom F (schemeStack S)} {hF : IsDeligneMumford F}
    {ρ : DmStackGroupAction (G := G) F b}
    {hP : IsDeligneMumford (groupSchemeActionProduct G ⟨F, b⟩).X}
    {hT : IsDeligneMumford (tripDom (G := G) b)}
    (P : EquivariantConormalDifferentialData hF ρ hP hT → Prop)
    (D : EquivariantConormalDifferentialData hF ρ hP hT)
    (C N : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing F.toSchPseudofunctor)))
    (d : C ⟶ N) (hC : D.conormal = C) (hN : D.differentials = N) (hd : HEq D.differential d) (h : P D) :
    ∃ (cl : DmStackModuleLinearization S G hF ρ hP hT C)
      (dl : DmStackModuleLinearization S G hF ρ hP hT N), D = ⟨C, N, d, cl, dl⟩ ∧ P ⟨C, N, d, cl, dl⟩ := by
  subst hC
  subst hN
  obtain rfl := eq_of_heq hd
  exact ⟨D.conormalLinearization, D.differentialsLinearization, rfl, h⟩

/-- Data with the specification of the conormal differential are the conormal module, the restricted
differentials and the conormal differential, with two linearizations given by the two squares. -/
theorem isCoherentFixedConormal_exists_eq {S : Scheme.{u}} {G : Grp (Over S)} [Flat G.X.hom]
    {F X : FppfSliceStack S} (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (α : (BaseAct(G,F)).action ⟶ A.action)
    (i : StackOver.Hom (OnBase F) (OnBase X))
    (e : CoGrothendieck.map i.left ⋙ sliceExtensionTotalComparison X.val ≅
      sliceExtensionTotalComparison F.val ⋙ CoGrothendieck.map
        (show F.val ⟶ X.val from (BaseAct(G,F)).restrict ▸ A.restrict ▸
          (yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft α))
    (vertical : ∀ z, (CoGrothendieck.forget X.val).IsHomLift
      (𝟙 ((sliceExtensionTotalComparison F.val).obj z).base) (e.hom.app z))
    (hF : IsDeligneMumford (OnBase F).X) (hX : IsDeligneMumford (OnBase X).X)
    (hGF : IsDeligneMumford (groupSchemeActionProduct G.X (OnBase F)).X)
    (hGX : IsDeligneMumford (groupSchemeActionProduct G.X (OnBase X)).X)
    (hGGF : IsDeligneMumford (tripDom (G := G.X) (OnBase F).toBase))
    (D : EquivariantConormalDifferentialData hF (trivialDmStackGroupAction G F) hGF hGGF)
    (hD : IsCoherentFixedConormal A α i e vertical hF hX hGF hGX hGGF D) :
    ∃ (cl : DmStackModuleLinearization S G.X hF (trivialDmStackGroupAction G F) hGF hGGF
        (dmConormalModule i.left hX hF))
      (dl : DmStackModuleLinearization S G.X hF (trivialDmStackGroupAction G F) hGF hGGF
        ((dmModulePullback i.left hX hF).obj (dmBaseDifferentials hX (OnBase X).toBase))),
      D = ⟨dmConormalModule i.left hX hF,
        (dmModulePullback i.left hX hF).obj (dmBaseDifferentials hX (OnBase X).toBase),
        dmConormalDifferential hF hX (schemeStack_isDeligneMumford S) i.left (OnBase X).toBase,
        cl, dl⟩ ∧
      IsCoherentFixedConormalLinearization A α i e vertical hF hX hGF hGX hGGF
        ⟨dmConormalModule i.left hX hF,
          (dmModulePullback i.left hX hF).obj (dmBaseDifferentials hX (OnBase X).toBase),
          dmConormalDifferential hF hX (schemeStack_isDeligneMumford S) i.left (OnBase X).toBase,
          cl, dl⟩ := by
  have h := (IsCoherentFixedConormal_def A α i e vertical hF hX hGF hGX hGGF D).mp hD
  exact equivariantConormalDifferentialData_exists_eq
    (fun D => IsCoherentFixedConormalLinearization A α i e vertical hF hX hGF hGX hGGF D) D _ _ _
    h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2.2.2.2.2.2

end HodgeAtoms
