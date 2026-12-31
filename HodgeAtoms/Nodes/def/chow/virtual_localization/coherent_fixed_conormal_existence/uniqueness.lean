module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_specification
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_specification.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_specification.linearization.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change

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

/-- Equivariant conormal differential data agree when their modules, their differentials and
the isomorphisms of their linearizations agree. -/
theorem equivariantConormalDifferentialData_ext_of_heq
    {D D' : EquivariantConormalDifferentialData hF (trivialDmStackGroupAction G F) hGF hGGF}
    (hc : D'.conormal = D.conormal) (hd : D'.differentials = D.differentials)
    (hdf : HEq D'.differential D.differential)
    (hCLin_eq : HEq D'.conormalLinearization.lin D.conormalLinearization.lin)
    (hDLin_eq : HEq D'.differentialsLinearization.lin D.differentialsLinearization.lin) :
    D' = D := by
  cases D with
  | mk c1 d1 df1 cl1 dl1 =>
    cases D' with
    | mk c2 d2 df2 cl2 dl2 =>
      dsimp only at hc hd hdf hCLin_eq hDLin_eq
      subst hc; subst hd
      have hdf : df2 = df1 := eq_of_heq hdf
      have hcl : cl2 = cl1 := by
        cases cl1; cases cl2; congr; exact eq_of_heq hCLin_eq
      have hdl : dl2 = dl1 := by
        cases dl1; cases dl2; congr; exact eq_of_heq hDLin_eq
      subst hdf; subst hcl; subst hdl; rfl

/-- The linearization clause determines the isomorphisms of both linearizations. -/
theorem IsCoherentFixedConormalLinearization.lin_heq
    {D D' : EquivariantConormalDifferentialData hF (trivialDmStackGroupAction G F) hGF hGGF}
    (hCartPr : IsTwoCartesian (groupSchemeActionProjectionPseudofunctor G.X (OnBase X))
      (actFst (G := G.X) (OnBase X).toBase) (OnBase X).toBase (groupToBase (G := G.X)))
    (hCartAct : IsTwoCartesian (coherentActionMorphism A).left
      (actFst (G := G.X) (OnBase X).toBase) (OnBase X).toBase (groupToBase (G := G.X)))
    (hLin : IsCoherentFixedConormalLinearization A α i e vertical hF hX hGF hGX hGGF D)
    (hLin' : IsCoherentFixedConormalLinearization A α i e vertical hF hX hGF hGX hGGF D') :
    HEq D'.conormalLinearization.lin D.conormalLinearization.lin ∧
      HEq D'.differentialsLinearization.lin D.differentialsLinearization.lin := by
  rw [IsCoherentFixedConormalLinearization_def] at hLin hLin'
  rcases hLin with ⟨h₁, h₂, hCLin, p, a, hp, ha, hDLin⟩
  rcases hLin' with ⟨h₁', h₂', hCLin', p', a', hp', ha', hDLin'⟩
  have hh₁ : h₁' = h₁ := Subsingleton.elim _ _
  have hh₂ : h₂' = h₂ := Subsingleton.elim _ _
  subst hh₁; subst hh₂
  -- `p' = p` and `a' = a` by uniqueness in `dmRelativeDifferentialBaseChange`.
  have hp_eq : p' = p := by
    refine (dmRelativeDifferentialBaseChange (schemeStack_isDeligneMumford S) hX
      (schemeStack_isDeligneMumford G.X.left) hGX (OnBase X).toBase
      (actFst (G := G.X) (OnBase X).toBase) (groupToBase (G := G.X))
      (groupSchemeActionProjectionPseudofunctor G.X (OnBase X)) hCartPr).unique ?_ ?_
    · exact hp'
    · exact hp
  have ha_eq : a' = a := by
    refine (dmRelativeDifferentialBaseChange (schemeStack_isDeligneMumford S) hX
      (schemeStack_isDeligneMumford G.X.left) hGX (OnBase X).toBase
      (actFst (G := G.X) (OnBase X).toBase) (groupToBase (G := G.X))
      (coherentActionMorphism A).left hCartAct).unique ?_ ?_
    · exact ha'
    · exact ha
  subst hp_eq; subst ha_eq
  exact ⟨hCLin'.trans hCLin.symm, hDLin'.trans hDLin.symm⟩

/-- At most one equivariant conormal differential satisfies the coherent fixed conormal
specification. -/
theorem IsCoherentFixedConormal.unique
    {D D' : EquivariantConormalDifferentialData hF (trivialDmStackGroupAction G F) hGF hGGF}
    (hD : IsCoherentFixedConormal A α i e vertical hF hX hGF hGX hGGF D)
    (hD' : IsCoherentFixedConormal A α i e vertical hF hX hGF hGX hGGF D') : D' = D := by
  rw [IsCoherentFixedConormal_def] at hD hD'
  obtain ⟨-, -, hCon, hDiffs, hDiff, -, -, -, -, -, -, -, hCartPr, hCartAct, hLin⟩ := hD
  obtain ⟨-, -, hCon', hDiffs', hDiff', -, -, -, -, -, -, -, -, -, hLin'⟩ := hD'
  obtain ⟨hc, hd⟩ := IsCoherentFixedConormalLinearization.lin_heq A α i e vertical
    hF hX hGF hGX hGGF hCartPr hCartAct hLin hLin'
  exact equivariantConormalDifferentialData_ext_of_heq hF hGF hGGF (hCon'.trans hCon.symm)
    (hDiffs'.trans hDiffs.symm) (hDiff'.trans hDiff.symm) hc hd

end HodgeAtoms
