module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.action_squares_cartesian
public import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_morphism_cell
public import HodgeAtoms.Nodes.«def».stack_layer.trivial_coherent_action_unit_cell
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.fixing_cell_laws
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.trivial_translation
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.fixing_cell_eq_of_full
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.closed_immersion_fiber_full
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_cell_components_unique.components_iff
import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_cell_components_unique.has_components_iff
import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_morphism.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.trivial_coherent_action_public.trivialDmStackGroupAction.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison.api

/-!
# The fixing cell does not depend on the comparison of the total functors
-/

public section

open AlgebraicGeometry CategoryTheory Opposite Limits TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Pseudofunctor
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

/- The functor of labels is written with its universe levels in normal form, `u + 1` rather than
`max (u + 1) 1`: then the statements agree syntactically with the general lemmas they use. -/

local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2
local notation "BaseAct(" G "," F ")" => trivialCoherentAction (yonedaGrp.obj G) (F).val
local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

/-- The statement for the underlying maps of the two action morphisms. -/
private theorem coherentFixedCell_eq_aux {S : Scheme.{u}} (G : Grp (Over S))
    {K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    {A : LocallyDiscrete
      (Grothendieck (CategoryTheory.Functor.comp.{u, u, u, u + 1, u + 1, u + 1} (yonedaGrp.obj G)
          (CategoryTheory.Functor.comp.{u, u, u, u + 1, u + 1, u + 1} (forget₂ GrpCat MonCat)
            MonCat.toCat))) ⥤ᵖ Cat.{u, u + 1}}
    (hGF : ∀ U : (Over S)ᵒᵖ, IsGroupoid
      (((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp ((Grothendieck.forget
        (CategoryTheory.Functor.comp.{u, u, u, u + 1, u + 1, u + 1} (yonedaGrp.obj G)
          (CategoryTheory.Functor.comp.{u, u, u, u + 1, u + 1, u + 1} (forget₂ GrpCat MonCat)
            MonCat.toCat))).toPseudofunctor.comp K)).obj ⟨U⟩))
    (hSF : ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp ((Grothendieck.forget
        (CategoryTheory.Functor.comp.{u, u, u, u + 1, u + 1, u + 1} (yonedaGrp.obj G)
          (CategoryTheory.Functor.comp.{u, u, u, u + 1, u + 1, u + 1} (forget₂ GrpCat MonCat)
            MonCat.toCat))).toPseudofunctor.comp K)).IsStack
      (Scheme.fppfTopology.over S))
    (hGX : ∀ U : (Over S)ᵒᵖ, IsGroupoid
      (((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp A).obj ⟨U⟩))
    (hSX : ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp A).IsStack
      (Scheme.fppfTopology.over S))
    (α : (Grothendieck.forget
      (CategoryTheory.Functor.comp.{u, u, u, u + 1, u + 1, u + 1} (yonedaGrp.obj G)
          (CategoryTheory.Functor.comp.{u, u, u, u + 1, u + 1, u + 1} (forget₂ GrpCat MonCat)
            MonCat.toCat))).toPseudofunctor.comp K ⟶ A)
    (i : StackOver.Hom (StackOver.ofSlice _ hGF hSF) (StackOver.ofSlice _ hGX hSX))
    (hi : Stack.IsClosedImmersion i.left)
    (e e' : CoGrothendieck.map i.left ⋙ sliceExtensionTotalComparison
        ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp A) ≅
      sliceExtensionTotalComparison
        ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp ((Grothendieck.forget
          (CategoryTheory.Functor.comp.{u, u, u, u + 1, u + 1, u + 1} (yonedaGrp.obj G)
          (CategoryTheory.Functor.comp.{u, u, u, u + 1, u + 1, u + 1} (forget₂ GrpCat MonCat)
            MonCat.toCat))).toPseudofunctor.comp K)) ⋙
        CoGrothendieck.map
          ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft α))
    (vertical : ∀ z, (CoGrothendieck.forget
        ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp A)).IsHomLift
      (𝟙 ((sliceExtensionTotalComparison
        ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp ((Grothendieck.forget
          (CategoryTheory.Functor.comp.{u, u, u, u + 1, u + 1, u + 1} (yonedaGrp.obj G)
          (CategoryTheory.Functor.comp.{u, u, u, u + 1, u + 1, u + 1} (forget₂ GrpCat MonCat)
            MonCat.toCat))).toPseudofunctor.comp
            K))).obj z).base) (e.hom.app z))
    (vertical' : ∀ z, (CoGrothendieck.forget
        ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp A)).IsHomLift
      (𝟙 ((sliceExtensionTotalComparison
        ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp ((Grothendieck.forget
          (CategoryTheory.Functor.comp.{u, u, u, u + 1, u + 1, u + 1} (yonedaGrp.obj G)
          (CategoryTheory.Functor.comp.{u, u, u, u + 1, u + 1, u + 1} (forget₂ GrpCat MonCat)
            MonCat.toCat))).toPseudofunctor.comp
            K))).obj z).base) (e'.hom.app z))
    {aF : StackInGroupoids.Hom (groupSchemeActionProduct G.X (StackOver.ofSlice _ hGF hSF)).X
      (StackOver.ofSlice _ hGF hSF).X}
    (haF : aF = coherentActionSliceMorphism hGF hSF ⟨_, rfl⟩)
    {aX : StackInGroupoids.Hom (groupSchemeActionProduct G.X (StackOver.ofSlice _ hGX hSX)).X
      (StackOver.ofSlice _ hGX hSX).X}
    (haX : aX = coherentActionSliceMorphism hGX hSX ⟨A, rfl⟩)
    (c : Cell((groupSchemeActionProduct G.X (StackOver.ofSlice _ hGF hSF)).X,
      (StackOver.ofSlice _ hGF hSF).X;
      groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice _ hGF hSF), aF))
    (hc : ∀ (V : Scheme.{u}) (z : (groupSchemeActionProduct G.X
        (StackOver.ofSlice _ hGF hSF)).X.toSchPseudofunctor.obj ⟨op V⟩),
      HEq ((sliceExtensionTotalComparison _).map
          ((CoGrothendieck.ι (StackOver.ofSlice _ hGF hSF).X.toSchPseudofunctor V).map
            ((c.hom.as.app ⟨op V⟩).toNatTrans.app z)))
        ((CoGrothendieck.ι ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp
          ((Grothendieck.forget (CategoryTheory.Functor.comp.{u, u, u, u + 1, u + 1, u + 1} (yonedaGrp.obj G)
          (CategoryTheory.Functor.comp.{u, u, u, u + 1, u + 1, u + 1} (forget₂ GrpCat MonCat)
            MonCat.toCat))).toPseudofunctor.comp K)) z.snd.1.base).map
          ((((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp
            ((Grothendieck.forget (CategoryTheory.Functor.comp.{u, u, u, u + 1, u + 1, u + 1} (yonedaGrp.obj G)
          (CategoryTheory.Functor.comp.{u, u, u, u + 1, u + 1, u + 1} (forget₂ GrpCat MonCat)
            MonCat.toCat))).toPseudofunctor.comp K)).mapId
                ⟨op z.snd.1.base⟩).inv.toNatTrans.app z.snd.1.fiber)))
    (cell cell' : Cell((groupSchemeActionProduct G.X (StackOver.ofSlice _ hGF hSF)).X,
      (StackOver.ofSlice _ hGX hSX).X;
      aF.vcomp i.left, (groupSchemeActionProductMap G.X i).left.vcomp aX))
    (hcell : ∀ V z, ComponentsAt hGF hSF hGX hSX α i e aF aX cell V z)
    (hcell' : ∀ V z, ComponentsAt hGF hSF hGX hSX α i e' aF aX cell' V z) :
    Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) c i.left ≪≫ cell =
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) c i.left ≪≫ cell' := by
  subst haF haX
  exact fixingCell_eq_of_full α e e' vertical vertical'
    (productMapSndCell hGF hSF hGX hSX i) (coherentActionTranslation hGF hSF)
    (coherentActionTranslation hGX hSX) c
    (fun V z => labelledTotalForget_fixingArrow hGF hSF c V z (hc V z))
    (fun V z => sliceExtensionActionGroupPoint hGF hSF V z)
    (coherentActionTranslation_hasVerticalLabel hGF hSF)
    (fun V _ φ => (isClosedImmersion_fiber_existsUnique_lift hi V φ).exists) cell cell'
    (fun V z => (componentsAt_iff hGF hSF hGX hSX α i e vertical cell V z).mp (hcell V z))
    (fun V z => (componentsAt_iff hGF hSF hGX hSX α i e' vertical' cell' V z).mp (hcell' V z))

/-- The statement for any action on the source that is pulled back from the base. -/
private theorem coherentFixedCell_eq_of_action {S : Scheme.{u}} (G : Grp (Over S))
    {F X : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hGF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩)) (hSF : F.IsStack (Scheme.fppfTopology.over S))
    (hGX : ∀ U : (Over S)ᵒᵖ, IsGroupoid (X.obj ⟨U⟩)) (hSX : X.IsStack (Scheme.fppfTopology.over S))
    (B₀ : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
    (K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    (hK : B₀.action = (Grothendieck.forget
      (CategoryTheory.Functor.comp.{u, u, u, u + 1, u + 1, u + 1} (yonedaGrp.obj G)
          (CategoryTheory.Functor.comp.{u, u, u, u + 1, u + 1, u + 1} (forget₂ GrpCat MonCat)
            MonCat.toCat))).toPseudofunctor.comp K)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X) (α : B₀.action ⟶ A.action)
    (i : StackOver.Hom (StackOver.ofSlice F hGF hSF) (StackOver.ofSlice X hGX hSX))
    (hi : Stack.IsClosedImmersion i.left)
    (e e' : CoGrothendieck.map i.left ⋙ sliceExtensionTotalComparison X ≅
      sliceExtensionTotalComparison F ⋙ CoGrothendieck.map
        (show F ⟶ X from B₀.restrict ▸ A.restrict ▸
          (yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft α))
    (vertical : ∀ z, (CoGrothendieck.forget X).IsHomLift
      (𝟙 ((sliceExtensionTotalComparison F).obj z).base) (e.hom.app z))
    (vertical' : ∀ z, (CoGrothendieck.forget X).IsHomLift
      (𝟙 ((sliceExtensionTotalComparison F).obj z).base) (e'.hom.app z))
    (c : Cell((groupSchemeActionProduct G.X (StackOver.ofSlice F hGF hSF)).X, (StackOver.ofSlice F hGF hSF).X;
      groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice F hGF hSF), (coherentActionMorphism (X := ⟨F, hGF, hSF⟩) B₀).left))
    (hc : ∀ (V : Scheme.{u}) (z : (groupSchemeActionProduct G.X
        (StackOver.ofSlice F hGF hSF)).X.toSchPseudofunctor.obj ⟨op V⟩),
      let inc := CoGrothendieck.ι (StackOver.ofSlice F hGF hSF).X.toSchPseudofunctor V
      let total := sliceExtensionTotalComparison F
      let y := total.obj (inc.obj
        (((groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice F hGF hSF)).app ⟨op V⟩).toFunctor.obj z))
      HEq (total.map (inc.map ((c.hom.as.app ⟨op V⟩).toNatTrans.app z)))
        ((CoGrothendieck.ι F y.base).map
          ((F.mapId ⟨op y.base⟩).inv.toNatTrans.app y.fiber)))
    (cell cell' : Cell((groupSchemeActionProduct G.X (StackOver.ofSlice F hGF hSF)).X, (StackOver.ofSlice X hGX hSX).X;
      (coherentActionMorphism (X := ⟨F, hGF, hSF⟩) B₀).left.vcomp i.left,
      (groupSchemeActionProductMap G.X i).left.vcomp (coherentActionMorphism (X := ⟨X, hGX, hSX⟩) A).left))
    (hcell : HasCoherentActionCellComponents (Y := ⟨F, hGF, hSF⟩)
      (X := ⟨X, hGX, hSX⟩) B₀ A α i e cell)
    (hcell' : HasCoherentActionCellComponents (Y := ⟨F, hGF, hSF⟩)
      (X := ⟨X, hGX, hSX⟩) B₀ A α i e' cell') :
    Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) c i.left ≪≫ cell =
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) c i.left ≪≫ cell' := by
  obtain ⟨B, hB⟩ := B₀
  have hK' : B = (Grothendieck.forget
    (CategoryTheory.Functor.comp.{u, u, u, u + 1, u + 1, u + 1} (yonedaGrp.obj G)
          (CategoryTheory.Functor.comp.{u, u, u, u + 1, u + 1, u + 1} (forget₂ GrpCat MonCat)
            MonCat.toCat))).toPseudofunctor.comp K := hK
  subst hK'
  subst hB
  obtain ⟨A, hA⟩ := A
  subst hA
  exact coherentFixedCell_eq_aux G hGF hSF hGX hSX α i hi e e' vertical vertical'
    (coherentActionMorphism_left (X := ⟨_, hGF, hSF⟩) ⟨_, rfl⟩)
    (coherentActionMorphism_left (X := ⟨_, hGX, hSX⟩) ⟨A, rfl⟩) c hc cell cell'
    ((hasCoherentActionCellComponents_iff hGF hSF hGX hSX α i e cell).mp hcell)
    ((hasCoherentActionCellComponents_iff hGF hSF hGX hSX α i e' cell').mp hcell')

/-- For a closed immersion `i : F ⟶ X` and the trivial action on `F`, the fixing cell `whiskerRightIso (trivialCoherentActionUnitCell G F) i.left ≪≫
coherentActionMorphismCell ...` is independent of `(e', vertical')`. -/
theorem coherentFixedCell_eq_of_isClosedImmersion
    {S : Scheme.{u}} {G : Grp (Over S)} {F X : FppfSliceStack S}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (α : (BaseAct(G,F)).action ⟶ A.action)
    (i : StackOver.Hom (OnBase F) (OnBase X))
    (hi : Stack.IsClosedImmersion i.left)
    (e e' : CoGrothendieck.map i.left ⋙ sliceExtensionTotalComparison X.val ≅
      sliceExtensionTotalComparison F.val ⋙ CoGrothendieck.map
        (show F.val ⟶ X.val from (BaseAct(G,F)).restrict ▸ A.restrict ▸
          (yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft α))
    (vertical : ∀ z, (CoGrothendieck.forget X.val).IsHomLift
      (𝟙 ((sliceExtensionTotalComparison F.val).obj z).base) (e.hom.app z))
    (vertical' : ∀ z, (CoGrothendieck.forget X.val).IsHomLift
      (𝟙 ((sliceExtensionTotalComparison F.val).obj z).base) (e'.hom.app z)) :
    Bicategory.whiskerRightIso (trivialCoherentActionUnitCell G F) i.left ≪≫
      coherentActionMorphismCell (BaseAct(G,F)) A α i e vertical =
    Bicategory.whiskerRightIso (trivialCoherentActionUnitCell G F) i.left ≪≫
      coherentActionMorphismCell (BaseAct(G,F)) A α i e' vertical' :=
  coherentFixedCell_eq_of_action G F.property.1 F.property.2 X.property.1 X.property.2
    (BaseAct(G, F)) F.val rfl A α i hi e e' vertical vertical'
    (trivialCoherentActionUnitCell G F) (trivialCoherentActionUnitCell_spec G F) _ _
    (coherentActionMorphismCell_components (BaseAct(G, F)) A α i e vertical)
    (coherentActionMorphismCell_components (BaseAct(G, F)) A α i e' vertical')

end HodgeAtoms
