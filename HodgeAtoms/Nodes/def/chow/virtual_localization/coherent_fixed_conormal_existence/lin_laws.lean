module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.action_cells
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.linearization_public.dmConormalBaseChange
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.linearization_public.dmBaseDifferentials
public import HodgeAtoms.Nodes.Concepts.dm_stack_module_linearization
public import HodgeAtoms.Nodes.Concepts.fixed_module_descent_iso
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.trivial_lin_laws_api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.trivial_action_conormal_laws
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.trivial_action_differential_laws

/-!
# The linearizations of the conormal module and of the differentials on a fixed locus
-/

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Pseudofunctor
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2
local notation "BaseAct(" G "," F ")" => trivialCoherentAction (yonedaGrp.obj G) (F).val
local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

/-- The isomorphisms on the conormal module and on the pulled back differentials given by the
projection square and the fixing square of a coherent action morphism are linearizations for the
trivial action on the fixed locus. -/
theorem coherentFixedConormal_exists_linearizations {S : Scheme.{u}} {G : Grp (Over S)}
    [Flat G.X.hom] {F X : FppfSliceStack S}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (α : (BaseAct(G, F)).action ⟶ A.action) (i : StackOver.Hom (OnBase F) (OnBase X))
    (e : CoGrothendieck.map i.left ⋙ sliceExtensionTotalComparison X.val ≅
      sliceExtensionTotalComparison F.val ⋙ CoGrothendieck.map
        (show F.val ⟶ X.val from (BaseAct(G, F)).restrict ▸ A.restrict ▸
          (yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft α))
    (vertical : ∀ z, (CoGrothendieck.forget X.val).IsHomLift
      (𝟙 ((sliceExtensionTotalComparison F.val).obj z).base) (e.hom.app z))
    (hi : Stack.IsClosedImmersion i.left)
    (hF : IsDeligneMumford (OnBase F).X) (hX : IsDeligneMumford (OnBase X).X)
    (hGF : IsDeligneMumford (groupSchemeActionProduct G.X (OnBase F)).X)
    (hGX : IsDeligneMumford (groupSchemeActionProduct G.X (OnBase X)).X)
    (hGGF : IsDeligneMumford (tripDom (S := S) (G := G.X) (OnBase F).toBase))
    (fix : Cell((groupSchemeActionProduct G.X (OnBase F)).X, (OnBase X).X;
      (groupSchemeActionProjectionPseudofunctor G.X (OnBase F)).vcomp i.left,
      (groupSchemeActionProductMap G.X i).left.vcomp (coherentActionMorphism A).left))
    (hfix : fix = Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
      (trivialCoherentActionUnitCell G F) i.left ≪≫
        coherentActionMorphismCell (BaseAct(G, F)) A α i e vertical)
    [hb₁ : IsIso (dmConormalBaseChange hF hX hGF hGX i.left
      (groupSchemeActionProjectionPseudofunctor G.X (OnBase X))
      (groupSchemeActionProjectionPseudofunctor G.X (OnBase F))
      (groupSchemeActionProductMap G.X i).left (actionProductProjectionCell G i))]
    [hb₂ : IsIso (dmConormalBaseChange hF hX hGF hGX i.left (coherentActionMorphism A).left
      (groupSchemeActionProjectionPseudofunctor G.X (OnBase F))
      (groupSchemeActionProductMap G.X i).left fix)]
    (p : (dmModulePullback (groupSchemeActionProjectionPseudofunctor G.X (OnBase X)) hX hGX).obj
      (dmBaseDifferentials hX (OnBase X).toBase) ≅
        dmBaseDifferentials hGX (actFst (S := S) (G := G.X) (OnBase X).toBase))
    (a : (dmModulePullback (coherentActionMorphism A).left hX hGX).obj
      (dmBaseDifferentials hX (OnBase X).toBase) ≅
        dmBaseDifferentials hGX (actFst (S := S) (G := G.X) (OnBase X).toBase))
    (hp : DmRelativeDifferentialOnSections (schemeStack_isDeligneMumford S) hX
      (schemeStack_isDeligneMumford G.X.left) hGX (OnBase X).toBase
      (actFst (S := S) (G := G.X) (OnBase X).toBase)
      (groupSchemeActionProjectionPseudofunctor G.X (OnBase X)) p.hom)
    (ha : DmRelativeDifferentialOnSections (schemeStack_isDeligneMumford S) hX
      (schemeStack_isDeligneMumford G.X.left) hGX (OnBase X).toBase
      (actFst (S := S) (G := G.X) (OnBase X).toBase) (coherentActionMorphism A).left a.hom) :
    ∃ (cLin : DmStackModuleLinearization S G.X hF (trivialDmStackGroupAction G F) hGF hGGF
        (dmConormalModule i.left hX hF))
      (dLin : DmStackModuleLinearization S G.X hF (trivialDmStackGroupAction G F) hGF hGGF
        ((dmModulePullback i.left hX hF).obj (dmBaseDifferentials hX (OnBase X).toBase))),
      HEq cLin.lin
        (asIso (dmConormalBaseChange hF hX hGF hGX i.left
          (groupSchemeActionProjectionPseudofunctor G.X (OnBase X))
          (groupSchemeActionProjectionPseudofunctor G.X (OnBase F))
          (groupSchemeActionProductMap G.X i).left (actionProductProjectionCell G i)) ≪≫
        (asIso (dmConormalBaseChange hF hX hGF hGX i.left (coherentActionMorphism A).left
          (groupSchemeActionProjectionPseudofunctor G.X (OnBase F))
          (groupSchemeActionProductMap G.X i).left fix)).symm) ∧
      HEq dLin.lin
        (fixedModuleDescentIso i.left (groupSchemeActionProductMap G.X i).left
          (groupSchemeActionProjectionPseudofunctor G.X (OnBase X)) (coherentActionMorphism A).left
          (groupSchemeActionProjectionPseudofunctor G.X (OnBase F))
          (groupSchemeActionProjectionPseudofunctor G.X (OnBase F))
          (actionProductProjectionCell G i) fix hX hF hGX hGF
          (dmBaseDifferentials hX (OnBase X).toBase) (p ≪≫ a.symm)) := by
  obtain ⟨⟨ηa, hunit⟩, ηm, hmul⟩ := exists_action_cells G A α i e vertical fix hfix
  have hOver := (coherentActionMorphism A).w
  refine ⟨⟨trivialActionLinIso G F hF hGF _, ?_, ?_⟩, ⟨trivialActionLinIso G F hF hGF _, ?_, ?_⟩,
    trivialActionLinIso_heq G F hF hGF _, trivialActionLinIso_heq G F hF hGF _⟩
  · exact trivialAction_conormal_unitLaw i hi hF hX hGF hGX _ fix ηa hunit
  · exact trivialAction_conormal_cocycleLaw i hi hF hX hGF hGX hGGF _ _ fix ηm hmul
  · exact trivialAction_differential_unitLaw hX hGX i hF hGF _ hOver fix p a hp ha ηa hunit
  · exact trivialAction_differential_cocycleLaw hX hGX i hF hGF hGGF _ _ fix p a hp ha ηm hmul

end HodgeAtoms
