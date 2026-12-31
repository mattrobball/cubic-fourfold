module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_morphism_cell
public import HodgeAtoms.Nodes.«def».stack_layer.trivial_coherent_action_unit_cell
public import HodgeAtoms.Nodes.«def».stack_layer.group_scheme_action_product_map_projections
public import HodgeAtoms.Nodes.Concepts.fixed_module_descent_iso
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.trivial_coherent_action_public.trivialDmStackGroupAction.api
public import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.relative_differential_base_change
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.linearization
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.linearization_public.dmConormalBaseChange
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.linearization_public.dmConormalDifferential
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford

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

/-- The linearization clause of `IsCoherentFixedConormal`: the conormal and
differentials linearizations are the base-change composites for the before and
fix squares. -/
def IsCoherentFixedConormalLinearization (D : EquivariantConormalDifferentialData hF (trivialDmStackGroupAction G F) hGF hGGF) : Prop :=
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
    let b₁ := dmConormalBaseChange hF hX hGF hGX i.left prX prF j before
    let b₂ := dmConormalBaseChange hF hX hGF hGX i.left act prF j fix
    let Ω := dmBaseDifferentials hX (OnBase X).toBase
    let fst := actFst (G := G.X) (OnBase X).toBase
    let Ωrel := dmBaseDifferentials hGX fst
    ∃ (h₁ : IsIso b₁) (h₂ : IsIso b₂),
      HEq D.conormalLinearization.lin (asIso b₁ ≪≫ (asIso b₂).symm) ∧
      ∃ (p : (dmModulePullback prX hX hGX).obj Ω ≅ Ωrel)
        (a : (dmModulePullback act hX hGX).obj Ω ≅ Ωrel),
        DmRelativeDifferentialOnSections (schemeStack_isDeligneMumford S) hX
          (schemeStack_isDeligneMumford G.X.left) hGX (OnBase X).toBase fst prX p.hom ∧
        DmRelativeDifferentialOnSections (schemeStack_isDeligneMumford S) hX
          (schemeStack_isDeligneMumford G.X.left) hGX (OnBase X).toBase fst act a.hom ∧
        HEq D.differentialsLinearization.lin
          (fixedModuleDescentIso i.left j prX act prF prF before fix hX hF hGX hGF Ω
            (p ≪≫ a.symm))

/-- The conormal differential with its linearizations from the two Cartesian squares
and the fixing cell of a coherent action morphism. -/
@[blueprint "coherent_fixed_conormal_specification"]
def IsCoherentFixedConormal (D : EquivariantConormalDifferentialData hF (trivialDmStackGroupAction G F) hGF hGGF) : Prop :=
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
      IsCoherentFixedConormalLinearization A α i e vertical hF hX hGF hGX hGGF D

end HodgeAtoms
