module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.action_cells
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.comparison
public import HodgeAtoms.Nodes.Concepts.stable_map_slice_group_action
public import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_cell_components_unique.formula
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.comparison_data
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.cells
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.changed_points
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.action_laws
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.triple
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.action_group_points
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.trivial_translation
public import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_cell_components_unique.components_iff
import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_cell_components_unique.has_components_iff
import HodgeAtoms.Nodes.Concepts.stable_map_slice_group_action_public.sliceExtensionDmStackGroupAction_smul
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.equivariantLinearization_hbq.action_product_hom_ext
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom.api
import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_morphism.api
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.action_cells.api
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.fixing_cells

/-!
# The coherent cells along a change of groups, from the components of the equivariance cell

The group points of the actions obey the unit and multiplication laws, and the fixing cell has the
components that the coherent actions prescribe. The restricted fixing cell is then part of coherent
cells for the map of action groupoids along a homomorphism of groups.
-/

public section

open AlgebraicGeometry CategoryTheory Opposite Limits TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Pseudofunctor
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false
attribute [local instance] Pseudofunctor.StrongTrans.homCategory

local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

local notation "eqc" => @eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _

local notation "J" T:max => (yonedaGrp.obj T).singleObjSection.toFunctor
local notation "Trv[" T "," K "]" =>
  ((Grothendieck.forget (yonedaGrp.obj T ⋙ forget₂ GrpCat MonCat ⋙
    MonCat.toCat)).toPseudofunctor.comp K)

variable {S : Scheme.{u}} {G T : Grp (Over S)}

/-- The group point at a unit point of a slice-extension action is trivial. -/
theorem sliceActionGroupPoint_unit
    {B : LocallyDiscrete (Grothendieck (yonedaGrp.obj T ⋙ forget₂ GrpCat MonCat ⋙
      MonCat.toCat)) ⥤ᵖ Cat.{u, u + 1}}
    (hGX : ∀ U : (Over S)ᵒᵖ, IsGroupoid (((J T).toPseudofunctor.comp B).obj ⟨U⟩))
    (hSX : ((J T).toPseudofunctor.comp B).IsStack (Scheme.fppfTopology.over S))
    {s : StrictSliceGroupAction T ((J T).toPseudofunctor.comp B)} :
    ∀ (V : Scheme.{u}) (x : (StackOver.ofSlice _ hGX hSX).X.toSchPseudofunctor.obj ⟨op V⟩)
      (b : Over S) (β : b ⟶ (pointTotal (groupSchemeActionProjectionPseudofunctor T.X
          (StackOver.ofSlice _ hGX hSX)) V
          (((sliceExtensionDmStackGroupAction hGX hSX s).unitMap.app ⟨op V⟩).toFunctor.obj x)).base),
      (Over.forget S).IsHomLift (𝟙 V) β →
      (yonedaGrp.obj T).map β.op (sliceExtensionActionGroupPoint hGX hSX V
        (((sliceExtensionDmStackGroupAction hGX hSX s).unitMap.app ⟨op V⟩).toFunctor.obj x)) = 1 := by
    intro V x b β hβ
    exact actionGroupPoint_unit ⟨_, hGX, hSX⟩ _ β hβ

/-- The group point at a multiplication point of a slice-extension action is the product of the
group points. -/
theorem sliceActionGroupPoint_mul
    {B : LocallyDiscrete (Grothendieck (yonedaGrp.obj T ⋙ forget₂ GrpCat MonCat ⋙
      MonCat.toCat)) ⥤ᵖ Cat.{u, u + 1}}
    (hGX : ∀ U : (Over S)ᵒᵖ, IsGroupoid (((J T).toPseudofunctor.comp B).obj ⟨U⟩))
    (hSX : ((J T).toPseudofunctor.comp B).IsStack (Scheme.fppfTopology.over S))
    {s : StrictSliceGroupAction T ((J T).toPseudofunctor.comp B)} :
    ∀ (V : Scheme.{u}) (x : (tripDom (G := T.X)
          (StackOver.ofSlice _ hGX hSX).toBase).toSchPseudofunctor.obj ⟨op V⟩) (b : Over S)
      (β₁ : b ⟶ (pointTotal (groupSchemeActionProjectionPseudofunctor T.X
          (StackOver.ofSlice _ hGX hSX)) V
          ((((sliceExtensionDmStackGroupAction hGX hSX s).assoc.vcomp
            (sliceExtensionDmStackGroupAction hGX hSX s).actWhisker).app ⟨op V⟩).toFunctor.obj x)).base)
      (β₂ : b ⟶ (pointTotal (groupSchemeActionProjectionPseudofunctor T.X
          (StackOver.ofSlice _ hGX hSX)) V
          (((sliceExtensionDmStackGroupAction hGX hSX s).faceDrop.app ⟨op V⟩).toFunctor.obj x)).base)
      (β₃ : b ⟶ (pointTotal (groupSchemeActionProjectionPseudofunctor T.X
          (StackOver.ofSlice _ hGX hSX)) V
          (((sliceExtensionDmStackGroupAction hGX hSX s).mulWhisker.app ⟨op V⟩).toFunctor.obj x)).base),
      (Over.forget S).IsHomLift (𝟙 V) β₁ → (Over.forget S).IsHomLift (𝟙 V) β₂ →
      (Over.forget S).IsHomLift (𝟙 V) β₃ →
      (yonedaGrp.obj T).map β₃.op (sliceExtensionActionGroupPoint hGX hSX V
          (((sliceExtensionDmStackGroupAction hGX hSX s).mulWhisker.app ⟨op V⟩).toFunctor.obj x)) =
        (yonedaGrp.obj T).map β₁.op (sliceExtensionActionGroupPoint hGX hSX V
          ((((sliceExtensionDmStackGroupAction hGX hSX s).assoc.vcomp
            (sliceExtensionDmStackGroupAction hGX hSX s).actWhisker).app ⟨op V⟩).toFunctor.obj x)) *
        (yonedaGrp.obj T).map β₂.op (sliceExtensionActionGroupPoint hGX hSX V
          (((sliceExtensionDmStackGroupAction hGX hSX s).faceDrop.app ⟨op V⟩).toFunctor.obj x)) := by
    intro V x b β₁ β₂ β₃ hβ₁ hβ₂ hβ₃
    have hfst : ((sliceExtensionDmStackGroupAction hGX hSX s).assoc.vcomp
          (sliceExtensionDmStackGroupAction hGX hSX s).actWhisker).vcomp
          (actFst (G := T.X) (StackOver.ofSlice _ hGX hSX).toBase) =
        (tripFst (G := T.X) (StackOver.ofSlice _ hGX hSX).toBase).vcomp
          (gSqFst (G := T.X)) :=
      (Category.assoc (obj := StackInGroupoids.{u}) _ _ _).trans
        ((congrArg ((sliceExtensionDmStackGroupAction hGX hSX s).assoc.vcomp ·)
          (sliceExtensionDmStackGroupAction hGX hSX s).actWhisker_fst).trans
          (sliceExtensionDmStackGroupAction hGX hSX s).assoc_fst)
    exact actionGroupPoint_mul ⟨_, hGX, hSX⟩ _ (eqToIso hfst) x β₁ β₂ β₃ hβ₁ hβ₂ hβ₃

/-- The group point at a unit point after a change of groups is trivial. -/
theorem changeGroupActionGroupPoint_unit
    {A : LocallyDiscrete (Grothendieck (yonedaGrp.obj T ⋙ forget₂ GrpCat MonCat ⋙
      MonCat.toCat)) ⥤ᵖ Cat.{u, u + 1}}
    (hGF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (((J T).toPseudofunctor.comp A).obj ⟨U⟩))
    (hSF : ((J T).toPseudofunctor.comp A).IsStack (Scheme.fppfTopology.over S))
    (ρ : G.X ⟶ T.X) [IsMonHom ρ] :
    ∀ (V : Scheme.{u}) (x : (StackOver.ofSlice _ hGF hSF).X.toSchPseudofunctor.obj ⟨op V⟩)
      (b : Over S) (β : b ⟶ (pointTotal (groupSchemeActionProjectionPseudofunctor T.X
          (StackOver.ofSlice _ hGF hSF)) V
          ((((trivialDmStackGroupAction G ⟨_, hGF, hSF⟩).unitMap.vcomp
            (groupSchemeActionProductChangeGroup ρ
              (StackOver.ofSlice _ hGF hSF))).app ⟨op V⟩).toFunctor.obj x)).base),
      (Over.forget S).IsHomLift (𝟙 V) β →
      (yonedaGrp.obj T).map β.op (sliceExtensionActionGroupPoint hGF hSF V
        ((((trivialDmStackGroupAction G ⟨_, hGF, hSF⟩).unitMap.vcomp
            (groupSchemeActionProductChangeGroup ρ
              (StackOver.ofSlice _ hGF hSF))).app ⟨op V⟩).toFunctor.obj x)) = 1 := by
    intro V x b β hβ
    exact changeGroup_point_unit ρ ⟨_, hGF, hSF⟩ V x b β hβ

/-- The group point at a multiplication point after a change of groups is the product of the group
points. -/
theorem changeGroupActionGroupPoint_mul
    {A : LocallyDiscrete (Grothendieck (yonedaGrp.obj T ⋙ forget₂ GrpCat MonCat ⋙
      MonCat.toCat)) ⥤ᵖ Cat.{u, u + 1}}
    (hGF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (((J T).toPseudofunctor.comp A).obj ⟨U⟩))
    (hSF : ((J T).toPseudofunctor.comp A).IsStack (Scheme.fppfTopology.over S))
    (ρ : G.X ⟶ T.X) [IsMonHom ρ] :
    ∀ (V : Scheme.{u}) (x : (tripDom (G := G.X)
          (StackOver.ofSlice _ hGF hSF).toBase).toSchPseudofunctor.obj ⟨op V⟩) (b : Over S)
      (β₁ : b ⟶ (pointTotal (groupSchemeActionProjectionPseudofunctor T.X
          (StackOver.ofSlice _ hGF hSF)) V
          (((((trivialDmStackGroupAction G ⟨_, hGF, hSF⟩).assoc.vcomp
              (trivialDmStackGroupAction G ⟨_, hGF, hSF⟩).actWhisker).vcomp
            (groupSchemeActionProductChangeGroup ρ
              (StackOver.ofSlice _ hGF hSF))).app ⟨op V⟩).toFunctor.obj x)).base)
      (β₂ : b ⟶ (pointTotal (groupSchemeActionProjectionPseudofunctor T.X
          (StackOver.ofSlice _ hGF hSF)) V
          ((((trivialDmStackGroupAction G ⟨_, hGF, hSF⟩).faceDrop.vcomp
            (groupSchemeActionProductChangeGroup ρ
              (StackOver.ofSlice _ hGF hSF))).app ⟨op V⟩).toFunctor.obj x)).base)
      (β₃ : b ⟶ (pointTotal (groupSchemeActionProjectionPseudofunctor T.X
          (StackOver.ofSlice _ hGF hSF)) V
          ((((trivialDmStackGroupAction G ⟨_, hGF, hSF⟩).mulWhisker.vcomp
            (groupSchemeActionProductChangeGroup ρ
              (StackOver.ofSlice _ hGF hSF))).app ⟨op V⟩).toFunctor.obj x)).base),
      (Over.forget S).IsHomLift (𝟙 V) β₁ → (Over.forget S).IsHomLift (𝟙 V) β₂ →
      (Over.forget S).IsHomLift (𝟙 V) β₃ →
      (yonedaGrp.obj T).map β₃.op (sliceExtensionActionGroupPoint hGF hSF V
          ((((trivialDmStackGroupAction G ⟨_, hGF, hSF⟩).mulWhisker.vcomp
            (groupSchemeActionProductChangeGroup ρ
              (StackOver.ofSlice _ hGF hSF))).app ⟨op V⟩).toFunctor.obj x)) =
        (yonedaGrp.obj T).map β₁.op (sliceExtensionActionGroupPoint hGF hSF V
          (((((trivialDmStackGroupAction G ⟨_, hGF, hSF⟩).assoc.vcomp
              (trivialDmStackGroupAction G ⟨_, hGF, hSF⟩).actWhisker).vcomp
            (groupSchemeActionProductChangeGroup ρ
              (StackOver.ofSlice _ hGF hSF))).app ⟨op V⟩).toFunctor.obj x)) *
        (yonedaGrp.obj T).map β₂.op (sliceExtensionActionGroupPoint hGF hSF V
          ((((trivialDmStackGroupAction G ⟨_, hGF, hSF⟩).faceDrop.vcomp
            (groupSchemeActionProductChangeGroup ρ
              (StackOver.ofSlice _ hGF hSF))).app ⟨op V⟩).toFunctor.obj x)) := by
    intro V x b β₁ β₂ β₃ hβ₁ hβ₂ hβ₃
    exact changeGroup_point_mul ρ ⟨_, hGF, hSF⟩ V x b β₁ β₂ β₃ hβ₁ hβ₂ hβ₃

/-- The face that drops the first group element, followed by the action, is the face that acts with
the second one, followed by the projection. -/
theorem dmStack_faceDrop_smul :
    ∀ {Q : Over S} [GrpObj Q] {Y : StackInGroupoids.{u}}
      {tB : StackInGroupoids.Hom Y (schemeStack S)} (act : DmStackGroupAction (G := Q) Y tB),
      act.faceDrop.vcomp act.smul =
        (act.assoc.vcomp act.actWhisker).vcomp
          (groupSchemeActionProjectionPseudofunctor Q ⟨Y, tB⟩) := by
    intro Q _ Y tB act
    have hassoc : act.assoc.vcomp
        (TauCeti.Stack.twoFiberProduct.snd (groupToBase (G := Q))
          (groupSchemeActionProduct Q ⟨Y, tB⟩).toBase) = act.faceDrop :=
      equivariantLinearization_hbq_action_product_hom_ext
        (act.assoc_snd_fst.trans act.faceDrop_fst.symm)
        (act.assoc_snd_snd.trans act.faceDrop_snd.symm)
    calc act.faceDrop.vcomp act.smul
        = (act.assoc.vcomp (TauCeti.Stack.twoFiberProduct.snd (groupToBase (G := Q))
            (groupSchemeActionProduct Q ⟨Y, tB⟩).toBase)).vcomp act.smul :=
          congrArg (·.vcomp act.smul) hassoc.symm
      _ = act.assoc.vcomp ((TauCeti.Stack.twoFiberProduct.snd (groupToBase (G := Q))
            (groupSchemeActionProduct Q ⟨Y, tB⟩).toBase).vcomp act.smul) :=
          Category.assoc (obj := StackInGroupoids.{u}) _ _ _
      _ = act.assoc.vcomp (act.actWhisker.vcomp
            (groupSchemeActionProjectionPseudofunctor Q ⟨Y, tB⟩)) :=
          congrArg (act.assoc.vcomp ·) act.actWhisker_snd.symm
      _ = (act.assoc.vcomp act.actWhisker).vcomp
            (groupSchemeActionProjectionPseudofunctor Q ⟨Y, tB⟩) :=
          (Category.assoc (obj := StackInGroupoids.{u}) _ _ _).symm

/-- The change of groups followed by the product map commutes with the second projections. -/
theorem changeGroup_productMap_snd {G T : Over S} [GrpObj G] [GrpObj T] (ρ : G ⟶ T)
    {Y X : StackOver S} (i : StackOver.Hom Y X) :
    (groupSchemeActionProjectionPseudofunctor G Y).vcomp i.left =
      ((groupSchemeActionProductChangeGroup ρ Y).vcomp (groupSchemeActionProductMap T i).left).vcomp
        (groupSchemeActionProjectionPseudofunctor T X) :=
  (congrArg (fun k => k.vcomp i.left) (groupSchemeActionProductChangeGroup_snd ρ Y).symm).trans
    ((Category.assoc (obj := StackInGroupoids.{u}) _ _ _).trans
      ((congrArg (fun k => (groupSchemeActionProductChangeGroup ρ Y).vcomp k)
        (groupSchemeActionProductMap_projections T i).2.symm).trans
          (Category.assoc (obj := StackInGroupoids.{u}) _ _ _).symm))

/-- The change of groups followed by the product map acts on the first projections by the
homomorphism of groups. -/
theorem changeGroup_productMap_fst {G T : Over S} [GrpObj G] [GrpObj T] (ρ : G ⟶ T)
    {Y X : StackOver S} (i : StackOver.Hom Y X) :
    ((groupSchemeActionProductChangeGroup ρ Y).vcomp (groupSchemeActionProductMap T i).left).vcomp
        (actFst (G := T) X.toBase) =
      (actFst (G := G) Y.toBase).vcomp (schemeStackMap ρ.left) :=
  (Category.assoc (obj := StackInGroupoids.{u}) _ _ _).trans
    ((congrArg (fun k => (groupSchemeActionProductChangeGroup ρ Y).vcomp k)
      (groupSchemeActionProductMap_projections T i).1).trans
        (groupSchemeActionProductChangeGroup_fst ρ Y))

/-- The point of the strict action map is the strict translate of the projected point. -/
theorem pointTotal_sliceExtensionActionMorphism
    {B : LocallyDiscrete (Grothendieck (yonedaGrp.obj T ⋙ forget₂ GrpCat MonCat ⋙
      MonCat.toCat)) ⥤ᵖ Cat.{u, u + 1}}
    (hG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (((J T).toPseudofunctor.comp B).obj ⟨U⟩))
    (hS : ((J T).toPseudofunctor.comp B).IsStack (Scheme.fppfTopology.over S))
    (s : StrictSliceGroupAction T ((J T).toPseudofunctor.comp B))
    (V : Scheme.{u}) (z : (groupSchemeActionProduct T.X
      (StackOver.ofSlice _ hG hS)).X.toSchPseudofunctor.obj ⟨op V⟩) :
    pointTotal (sliceExtensionActionMorphism hG hS s) V z =
      s.totalObj (pointTotal (groupSchemeActionProjectionPseudofunctor T.X
        (StackOver.ofSlice _ hG hS)) V z) (sliceExtensionActionGroupPoint hG hS V z) := by
  rfl

/-- For a trivial action, the comparison of the projection with the action, followed by the
translation, is the identity after forgetting the label. The action is given up to an equality. -/
theorem labelForget_fixingArrow {K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    {A : LocallyDiscrete (Grothendieck (yonedaGrp.obj T ⋙ forget₂ GrpCat MonCat ⋙
      MonCat.toCat)) ⥤ᵖ Cat.{u, u + 1}}
    (hG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (((J T).toPseudofunctor.comp A).obj ⟨U⟩))
    (hS : ((J T).toPseudofunctor.comp A).IsStack (Scheme.fppfTopology.over S))
    (hA : A = Trv[T,K]) (Φ : LabelledTotal A ⥤ LabelledTotal K)
    (hΦ : HEq Φ (labelledTotalForget (Grothendieck.forget (yonedaGrp.obj T ⋙
      forget₂ GrpCat MonCat ⋙ MonCat.toCat)) K))
    (c : Cell((groupSchemeActionProduct T.X (StackOver.ofSlice _ hG hS)).X,
      (StackOver.ofSlice _ hG hS).X;
      groupSchemeActionProjectionPseudofunctor T.X (StackOver.ofSlice _ hG hS),
      coherentActionSliceMorphism hG hS ⟨A, rfl⟩))
    (hc : ∀ (V : Scheme.{u}) (z : (groupSchemeActionProduct T.X
        (StackOver.ofSlice _ hG hS)).X.toSchPseudofunctor.obj ⟨op V⟩),
      let inc := CoGrothendieck.ι (StackOver.ofSlice _ hG hS).X.toSchPseudofunctor V
      let total := sliceExtensionTotalComparison ((J T).toPseudofunctor.comp A)
      let y := total.obj (inc.obj
        (((groupSchemeActionProjectionPseudofunctor T.X (StackOver.ofSlice _ hG hS)).app
          ⟨op V⟩).toFunctor.obj z))
      HEq (total.map (inc.map ((c.hom.as.app ⟨op V⟩).toNatTrans.app z)))
        ((CoGrothendieck.ι ((J T).toPseudofunctor.comp A) y.base).map
          ((((J T).toPseudofunctor.comp A).mapId ⟨op y.base⟩).inv.toNatTrans.app y.fiber)))
    (V : Scheme.{u}) (z : (groupSchemeActionProduct T.X
      (StackOver.ofSlice _ hG hS)).X.toSchPseudofunctor.obj ⟨op V⟩) :
    Φ.map (fixingArrow (coherentActionTranslation hG hS) c V z) = 𝟙 _ := by
  have h := hc V z
  subst hA
  obtain rfl := eq_of_heq hΦ
  exact labelledTotalForget_fixingArrow hG hS c V z h

/-- The coherent cells along a change of groups, for any actions `actF` and `actX` whose group
points obey the unit and multiplication laws. The action `actF` is trivial and `actX` is given by the
strict action. -/
theorem exists_changeGroup_coherentActionCells (ρ : G.X ⟶ T.X) [IsMonHom ρ]
    {K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    {A B : LocallyDiscrete (Grothendieck (yonedaGrp.obj T ⋙ forget₂ GrpCat MonCat ⋙
      MonCat.toCat)) ⥤ᵖ Cat.{u, u + 1}}
    (hGF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (((J T).toPseudofunctor.comp A).obj ⟨U⟩))
    (hSF : ((J T).toPseudofunctor.comp A).IsStack (Scheme.fppfTopology.over S))
    (hGX : ∀ U : (Over S)ᵒᵖ, IsGroupoid (((J T).toPseudofunctor.comp B).obj ⟨U⟩))
    (hSX : ((J T).toPseudofunctor.comp B).IsStack (Scheme.fppfTopology.over S))
    (hA : A = Trv[T,K]) (α : A ⟶ B)
    (i : StackOver.Hom (StackOver.ofSlice _ hGF hSF) (StackOver.ofSlice _ hGX hSX))
    (Φ : LabelledTotal A ⥤ LabelledTotal K)
    (hΦ : HEq Φ (labelledTotalForget (Grothendieck.forget (yonedaGrp.obj T ⋙
      forget₂ GrpCat MonCat ⋙ MonCat.toCat)) K))
    (e : CoGrothendieck.map i.left ⋙ sliceExtensionTotalComparison ((J T).toPseudofunctor.comp B) ≅
      sliceExtensionTotalComparison ((J T).toPseudofunctor.comp A) ⋙
        CoGrothendieck.map ((J T).toPseudofunctor.whiskerLeft α))
    (c : Cell((groupSchemeActionProduct T.X (StackOver.ofSlice _ hGF hSF)).X,
      (StackOver.ofSlice _ hGF hSF).X;
      groupSchemeActionProjectionPseudofunctor T.X (StackOver.ofSlice _ hGF hSF),
      coherentActionSliceMorphism hGF hSF ⟨A, rfl⟩))
    (cell : Cell((groupSchemeActionProduct T.X (StackOver.ofSlice _ hGF hSF)).X,
      (StackOver.ofSlice _ hGX hSX).X;
      (coherentActionSliceMorphism hGF hSF ⟨A, rfl⟩).vcomp i.left,
      (groupSchemeActionProductMap T.X i).left.vcomp (coherentActionSliceMorphism hGX hSX ⟨B, rfl⟩)))
    (hc : ∀ (V : Scheme.{u}) (z : (groupSchemeActionProduct T.X
        (StackOver.ofSlice _ hGF hSF)).X.toSchPseudofunctor.obj ⟨op V⟩),
      Φ.map (fixingArrow (coherentActionTranslation hGF hSF) c V z) = 𝟙 _)
    (hcell : ∀ (V : Scheme.{u}) (z : (groupSchemeActionProduct T.X
        (StackOver.ofSlice _ hGF hSF)).X.toSchPseudofunctor.obj ⟨op V⟩),
      EquivarianceCellIdentityAt α e (productMapSndCell hGF hSF hGX hSX i)
        (coherentActionTranslation hGF hSF) (coherentActionTranslation hGX hSX) cell V z)
    {s : StrictSliceGroupAction T ((J T).toPseudofunctor.comp B)}
    (N : StrictTranslationComparison s (coherentActionSliceMorphism hGX hSX ⟨B, rfl⟩)
      (sliceExtensionActionMorphism hGX hSX s)
      (groupSchemeActionProjectionPseudofunctor T.X (StackOver.ofSlice _ hGX hSX))
      (sliceExtensionActionGroupPoint hGX hSX) (coherentActionTranslation hGX hSX))
    (actF : DmStackGroupAction (G := G.X) (StackOver.ofSlice _ hGF hSF).X
      (StackOver.ofSlice _ hGF hSF).toBase)
    (actX : DmStackGroupAction (G := T.X) (StackOver.ofSlice _ hGX hSX).X
      (StackOver.ofSlice _ hGX hSX).toBase)
    (ha : actF.smul = (groupSchemeActionProductChangeGroup ρ (StackOver.ofSlice _ hGF hSF)).vcomp
      (groupSchemeActionProjectionPseudofunctor T.X (StackOver.ofSlice _ hGF hSF)))
    (hb : actX.smul = sliceExtensionActionMorphism hGX hSX s)
    (θ : Cell((groupSchemeActionProduct T.X (StackOver.ofSlice _ hGX hSX)).X,
      (StackOver.ofSlice _ hGX hSX).X; coherentActionSliceMorphism hGX hSX ⟨B, rfl⟩, actX.smul))
    (hθ : HEq θ N.cell)
    (hbunit :
      ∀ (V : Scheme.{u}) (x : (StackOver.ofSlice _ hGX hSX).X.toSchPseudofunctor.obj ⟨op V⟩)
        (b : Over S) (β : b ⟶ (pointTotal (groupSchemeActionProjectionPseudofunctor T.X
            (StackOver.ofSlice _ hGX hSX)) V
            ((actX.unitMap.app ⟨op V⟩).toFunctor.obj x)).base),
        (Over.forget S).IsHomLift (𝟙 V) β →
        (yonedaGrp.obj T).map β.op (sliceExtensionActionGroupPoint hGX hSX V
          ((actX.unitMap.app ⟨op V⟩).toFunctor.obj x)) = 1)
    (haunit :
      ∀ (V : Scheme.{u}) (x : (StackOver.ofSlice _ hGF hSF).X.toSchPseudofunctor.obj ⟨op V⟩)
        (b : Over S) (β : b ⟶ (pointTotal (groupSchemeActionProjectionPseudofunctor T.X
            (StackOver.ofSlice _ hGF hSF)) V
            (((actF.unitMap.vcomp
              (groupSchemeActionProductChangeGroup ρ
                (StackOver.ofSlice _ hGF hSF))).app ⟨op V⟩).toFunctor.obj x)).base),
        (Over.forget S).IsHomLift (𝟙 V) β →
        (yonedaGrp.obj T).map β.op (sliceExtensionActionGroupPoint hGF hSF V
          (((actF.unitMap.vcomp
              (groupSchemeActionProductChangeGroup ρ
                (StackOver.ofSlice _ hGF hSF))).app ⟨op V⟩).toFunctor.obj x)) = 1)
    (hbmul :
      ∀ (V : Scheme.{u}) (x : (tripDom (G := T.X)
            (StackOver.ofSlice _ hGX hSX).toBase).toSchPseudofunctor.obj ⟨op V⟩) (b : Over S)
        (β₁ : b ⟶ (pointTotal (groupSchemeActionProjectionPseudofunctor T.X
            (StackOver.ofSlice _ hGX hSX)) V
            (((actX.assoc.vcomp
              actX.actWhisker).app ⟨op V⟩).toFunctor.obj x)).base)
        (β₂ : b ⟶ (pointTotal (groupSchemeActionProjectionPseudofunctor T.X
            (StackOver.ofSlice _ hGX hSX)) V
            ((actX.faceDrop.app ⟨op V⟩).toFunctor.obj x)).base)
        (β₃ : b ⟶ (pointTotal (groupSchemeActionProjectionPseudofunctor T.X
            (StackOver.ofSlice _ hGX hSX)) V
            ((actX.mulWhisker.app ⟨op V⟩).toFunctor.obj x)).base),
        (Over.forget S).IsHomLift (𝟙 V) β₁ → (Over.forget S).IsHomLift (𝟙 V) β₂ →
        (Over.forget S).IsHomLift (𝟙 V) β₃ →
        (yonedaGrp.obj T).map β₃.op (sliceExtensionActionGroupPoint hGX hSX V
            ((actX.mulWhisker.app ⟨op V⟩).toFunctor.obj x)) =
          (yonedaGrp.obj T).map β₁.op (sliceExtensionActionGroupPoint hGX hSX V
            (((actX.assoc.vcomp
              actX.actWhisker).app ⟨op V⟩).toFunctor.obj x)) *
          (yonedaGrp.obj T).map β₂.op (sliceExtensionActionGroupPoint hGX hSX V
            ((actX.faceDrop.app ⟨op V⟩).toFunctor.obj x)))
    (hamul :
      ∀ (V : Scheme.{u}) (x : (tripDom (G := G.X)
            (StackOver.ofSlice _ hGF hSF).toBase).toSchPseudofunctor.obj ⟨op V⟩) (b : Over S)
        (β₁ : b ⟶ (pointTotal (groupSchemeActionProjectionPseudofunctor T.X
            (StackOver.ofSlice _ hGF hSF)) V
            ((((actF.assoc.vcomp
                actF.actWhisker).vcomp
              (groupSchemeActionProductChangeGroup ρ
                (StackOver.ofSlice _ hGF hSF))).app ⟨op V⟩).toFunctor.obj x)).base)
        (β₂ : b ⟶ (pointTotal (groupSchemeActionProjectionPseudofunctor T.X
            (StackOver.ofSlice _ hGF hSF)) V
            (((actF.faceDrop.vcomp
              (groupSchemeActionProductChangeGroup ρ
                (StackOver.ofSlice _ hGF hSF))).app ⟨op V⟩).toFunctor.obj x)).base)
        (β₃ : b ⟶ (pointTotal (groupSchemeActionProjectionPseudofunctor T.X
            (StackOver.ofSlice _ hGF hSF)) V
            (((actF.mulWhisker.vcomp
              (groupSchemeActionProductChangeGroup ρ
                (StackOver.ofSlice _ hGF hSF))).app ⟨op V⟩).toFunctor.obj x)).base),
        (Over.forget S).IsHomLift (𝟙 V) β₁ → (Over.forget S).IsHomLift (𝟙 V) β₂ →
        (Over.forget S).IsHomLift (𝟙 V) β₃ →
        (yonedaGrp.obj T).map β₃.op (sliceExtensionActionGroupPoint hGF hSF V
            (((actF.mulWhisker.vcomp
              (groupSchemeActionProductChangeGroup ρ
                (StackOver.ofSlice _ hGF hSF))).app ⟨op V⟩).toFunctor.obj x)) =
          (yonedaGrp.obj T).map β₁.op (sliceExtensionActionGroupPoint hGF hSF V
            ((((actF.assoc.vcomp
                actF.actWhisker).vcomp
              (groupSchemeActionProductChangeGroup ρ
                (StackOver.ofSlice _ hGF hSF))).app ⟨op V⟩).toFunctor.obj x)) *
          (yonedaGrp.obj T).map β₂.op (sliceExtensionActionGroupPoint hGF hSF V
            (((actF.faceDrop.vcomp
              (groupSchemeActionProductChangeGroup ρ
                (StackOver.ofSlice _ hGF hSF))).app ⟨op V⟩).toFunctor.obj x))) :
    ∃ hh cu c₀ c₁ c₂ Hp Ha Ep Ea H₀₁ H₀₂ H₂₁ E₀₁ E₀₂ E₂₁,
      CoherentActionCells (i := i.left) (hh := hh)
        (h := (groupSchemeActionProductChangeGroup ρ (StackOver.ofSlice _ hGF hSF)).vcomp
          (groupSchemeActionProductMap T.X i).left)
        (uF := actF.unitMap) (uX := actX.unitMap)
        (d₀ := actX.faceDrop) (d₁ := actX.mulWhisker) (d₂ := actX.assoc.vcomp actX.actWhisker)
        (e₀ := actF.faceDrop) (e₁ := actF.mulWhisker) (e₂ := actF.assoc.vcomp actF.actWhisker)
        (eqc (congrArg (fun k => k.vcomp i.left)
            (groupSchemeActionProductChangeGroup_snd ρ (StackOver.ofSlice _ hGF hSF)).symm) ≪≫
          restrictCell (𝔇 := LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
            (groupSchemeActionProductChangeGroup ρ (StackOver.ofSlice _ hGF hSF))
            (groupSchemeActionProductMap T.X i).left
            (eqc (groupSchemeActionProductMap_projections T.X i).2.symm))
        (eqc (congrArg (fun k => k.vcomp i.left) ha) ≪≫
          restrictCellThen (𝔇 := LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
            (groupSchemeActionProductChangeGroup ρ (StackOver.ofSlice _ hGF hSF))
            (groupSchemeActionProductMap T.X i).left
            (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) c i.left ≪≫ cell) θ)
        cu c₀ c₁ c₂ Hp Ha Ep Ea H₀₁ H₀₂ H₂₁ E₀₁ E₀₂ E₂₁ := by
  have hs := changeGroup_productMap_snd ρ i
  obtain ⟨k, hu, h0, h1, h2⟩ := exists_changeGroup_triple ρ i.left (Over.w i) actF actX
    ((groupSchemeActionProductChangeGroup ρ (StackOver.ofSlice _ hGF hSF)).vcomp
      (groupSchemeActionProductMap T.X i).left) (changeGroup_productMap_fst ρ i) hs.symm
  exact exists_fixing_coherentActionCells hA Φ hΦ α
    (F := (StackOver.ofSlice _ hGF hSF).X) (X := (StackOver.ofSlice _ hGX hSX).X) rfl rfl
    (p := groupSchemeActionProductChangeGroup ρ (StackOver.ofSlice _ hGF hSF))
    (j := (groupSchemeActionProductMap T.X i).left)
    (i := i.left) HEq.rfl
    (prY := groupSchemeActionProjectionPseudofunctor T.X (StackOver.ofSlice _ hGF hSF)) HEq.rfl
    (prX := groupSchemeActionProjectionPseudofunctor T.X (StackOver.ofSlice _ hGX hSX))
    (aX := coherentActionSliceMorphism hGX hSX ⟨B, rfl⟩) (act := actX.smul) HEq.rfl HEq.rfl
    (heq_of_eq hb) (uF := actF.unitMap) HEq.rfl (uX := actX.unitMap) HEq.rfl
    (groupSchemeActionProductMap_projections T.X i).2.symm
    (coherentActionTranslation hGF hSF) (coherentActionTranslation hGX hSX) c cell e hc hcell
    (sliceExtensionActionGroupPoint hGF hSF) (coherentActionTranslation_hasVerticalLabel hGF hSF)
    (sliceExtensionActionGroupPoint hGX hSX) N
    (pointTotal_sliceExtensionActionMorphism hGX hSX s)
    (groupSchemeActionProductMap_projections T.X i).2.symm
    (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) c i.left ≪≫ cell) HEq.rfl θ hθ
    (groupSchemeActionProductChangeGroup_snd ρ (StackOver.ofSlice _ hGF hSF)).symm ha hs hu h0 h1
    actX.unitMap_snd actX.one_smul actF.unitMap_snd actF.one_smul
    (actX.mulWhisker_snd.trans actX.faceDrop_snd.symm)
    (dmStack_faceDrop_smul actX) actX.mul_smul.symm
    (actF.mulWhisker_snd.trans actF.faceDrop_snd.symm)
    (dmStack_faceDrop_smul actF) actF.mul_smul.symm
    hbunit haunit hbmul hamul
    (fun k => exists_cell_to_actionProduct hs.symm h2 k)

/-- The coherent cells along a change of groups, for the action maps of two coherent actions and an
equivariance cell with the prescribed components. -/
theorem hasChangeGroupCells_of_componentsAt (ρ : G.X ⟶ T.X) [IsMonHom ρ]
    {K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    {A B : LocallyDiscrete (Grothendieck (yonedaGrp.obj T ⋙ forget₂ GrpCat MonCat ⋙
      MonCat.toCat)) ⥤ᵖ Cat.{u, u + 1}}
    (hGF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (((J T).toPseudofunctor.comp A).obj ⟨U⟩))
    (hSF : ((J T).toPseudofunctor.comp A).IsStack (Scheme.fppfTopology.over S))
    (hGX : ∀ U : (Over S)ᵒᵖ, IsGroupoid (((J T).toPseudofunctor.comp B).obj ⟨U⟩))
    (hSX : ((J T).toPseudofunctor.comp B).IsStack (Scheme.fppfTopology.over S))
    (hA : A = Trv[T,K]) (α : A ⟶ B)
    (i : StackOver.Hom (StackOver.ofSlice _ hGF hSF) (StackOver.ofSlice _ hGX hSX))
    (e : CoGrothendieck.map i.left ⋙ sliceExtensionTotalComparison ((J T).toPseudofunctor.comp B) ≅
      sliceExtensionTotalComparison ((J T).toPseudofunctor.comp A) ⋙
        CoGrothendieck.map ((J T).toPseudofunctor.whiskerLeft α))
    (vertical : ∀ z, (CoGrothendieck.forget ((J T).toPseudofunctor.comp B)).IsHomLift
      (𝟙 ((sliceExtensionTotalComparison ((J T).toPseudofunctor.comp A)).obj z).base)
      (e.hom.app z))
    {aF : StackInGroupoids.Hom (groupSchemeActionProduct T.X (StackOver.ofSlice _ hGF hSF)).X
      (StackOver.ofSlice _ hGF hSF).X} (haF : aF = coherentActionSliceMorphism hGF hSF ⟨_, rfl⟩)
    {aX : StackInGroupoids.Hom (groupSchemeActionProduct T.X (StackOver.ofSlice _ hGX hSX)).X
      (StackOver.ofSlice _ hGX hSX).X} (haX : aX = coherentActionSliceMorphism hGX hSX ⟨B, rfl⟩)
    (c : Cell((groupSchemeActionProduct T.X (StackOver.ofSlice _ hGF hSF)).X,
      (StackOver.ofSlice _ hGF hSF).X;
      groupSchemeActionProjectionPseudofunctor T.X (StackOver.ofSlice _ hGF hSF), aF))
    (hc : ∀ (V : Scheme.{u}) (z : (groupSchemeActionProduct T.X
        (StackOver.ofSlice _ hGF hSF)).X.toSchPseudofunctor.obj ⟨op V⟩),
      let inc := CoGrothendieck.ι (StackOver.ofSlice _ hGF hSF).X.toSchPseudofunctor V
      let total := sliceExtensionTotalComparison ((J T).toPseudofunctor.comp A)
      let y := total.obj (inc.obj
        (((groupSchemeActionProjectionPseudofunctor T.X (StackOver.ofSlice _ hGF hSF)).app
          ⟨op V⟩).toFunctor.obj z))
      HEq (total.map (inc.map ((c.hom.as.app ⟨op V⟩).toNatTrans.app z)))
        ((CoGrothendieck.ι ((J T).toPseudofunctor.comp A) y.base).map
          ((((J T).toPseudofunctor.comp A).mapId ⟨op y.base⟩).inv.toNatTrans.app y.fiber)))
    (cell : Cell((groupSchemeActionProduct T.X (StackOver.ofSlice _ hGF hSF)).X,
      (StackOver.ofSlice _ hGX hSX).X;
      aF.vcomp i.left, (groupSchemeActionProductMap T.X i).left.vcomp aX))
    (hcell : ∀ V z, ComponentsAt hGF hSF hGX hSX α i e aF aX cell V z)
    {s : StrictSliceGroupAction T ((J T).toPseudofunctor.comp B)}
    (N : StrictTranslationComparison s (coherentActionSliceMorphism hGX hSX ⟨B, rfl⟩)
      (sliceExtensionActionMorphism hGX hSX s)
      (groupSchemeActionProjectionPseudofunctor T.X (StackOver.ofSlice _ hGX hSX))
      (sliceExtensionActionGroupPoint hGX hSX) (coherentActionTranslation hGX hSX))
    (θ : Cell((groupSchemeActionProduct T.X (StackOver.ofSlice _ hGX hSX)).X,
      (StackOver.ofSlice _ hGX hSX).X; aX, (sliceExtensionDmStackGroupAction hGX hSX s).smul))
    (hθ : HEq θ N.cell) :
    HasChangeGroupCells (F := ⟨_, hGF, hSF⟩) (X := ⟨_, hGX, hSX⟩) ρ i
      (sliceExtensionDmStackGroupAction hGX hSX s)
      (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) c i.left ≪≫ cell) θ := by
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : LabelledTotal A ⥤ LabelledTotal K, HEq Φ (labelledTotalForget
      (Grothendieck.forget (yonedaGrp.obj T ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)) K) := by
    subst hA
    exact ⟨_, HEq.rfl⟩
  subst haF
  subst haX
  refine (hasChangeGroupCells_iff (F := ⟨_, hGF, hSF⟩) (X := ⟨_, hGX, hSX⟩) ρ i
    (sliceExtensionDmStackGroupAction hGX hSX s)
    (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) c i.left ≪≫ cell) θ).mpr ?_
  exact exists_changeGroup_coherentActionCells ρ hGF hSF hGX hSX hA α i Φ hΦ e c cell
      (labelForget_fixingArrow hGF hSF hA Φ hΦ c hc)
      (fun V z => (componentsAt_iff hGF hSF hGX hSX α i e vertical cell V z).mp (hcell V z)) N
      (trivialDmStackGroupAction G ⟨_, hGF, hSF⟩) (sliceExtensionDmStackGroupAction hGX hSX s)
      ((trivialDmStackGroupAction_smul_eq_proj G ⟨_, hGF, hSF⟩).trans
        (groupSchemeActionProductChangeGroup_snd ρ (StackOver.ofSlice _ hGF hSF)).symm)
      (sliceExtensionDmStackGroupAction_smul hGX hSX s) θ hθ
      (sliceActionGroupPoint_unit hGX hSX) (changeGroupActionGroupPoint_unit hGF hSF ρ)
      (sliceActionGroupPoint_mul hGX hSX) (changeGroupActionGroupPoint_mul hGF hSF ρ)

end HodgeAtoms
