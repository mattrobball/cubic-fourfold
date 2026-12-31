module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.fixing_pastes
public import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_morphism_cell
public import HodgeAtoms.Nodes.«def».stack_layer.trivial_coherent_action_unit_cell
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.fixing_cell_exists_cells
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.trivial_translation
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.action_square_packages
import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_cell_components_unique.components_iff
import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_cell_components_unique.has_components_iff
import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_morphism.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.trivial_coherent_action_public.trivialDmStackGroupAction.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison.api

/-!
# The unit and multiplication cells of a coherent action, relative to the fixing cell

For a coherent action on `X` and an equivariant map `i : F ⟶ X` from a stack with trivial action,
the fixing cell is compatible with the unit and with the multiplication of the group.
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

section Pasting

variable {F X F' X' F'' X'' : StackInGroupoids.{u}} {i : StackInGroupoids.Hom F X}
  {p f : StackInGroupoids.Hom X' X} {g : StackInGroupoids.Hom F' F}
  {i' : StackInGroupoids.Hom F' X'} {f' : StackInGroupoids.Hom X'' X'}
  {g' : StackInGroupoids.Hom F'' F'} {i'' : StackInGroupoids.Hom F'' X''}
  (c' : Cell(F'', X'; g'.vcomp i', i''.vcomp f'))

/-- The equation of the unit, written in the bicategory of pseudofunctors. -/
private theorem unit_equation_iff (H : Cell(F', X; g.vcomp i, i'.vcomp p))
    (fix : Cell(F', X; g.vcomp i, i'.vcomp f)) {s : StackInGroupoids.Hom X'' X}
    (ηp : Cell(X'', X; f'.vcomp p, s)) (ηa : Cell(X'', X; f'.vcomp f, s)) :
    SideCellEquation i g i' i'' g' f' p f s c' H fix ηp ηa ↔
      bicategoryPaste (B := SchPseudofunctor.{u}) H c' ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) i'' ηp =
        bicategoryPaste (B := SchPseudofunctor.{u}) fix c' ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) i'' ηa :=
  Iff.rfl

/-- The equation of the multiplication, written in the bicategory of pseudofunctors. -/
private theorem mul_equation_iff {g₁ : StackInGroupoids.Hom F'' F'}
    {f₁ : StackInGroupoids.Hom X'' X'} {q : StackInGroupoids.Hom X' X}
    (h : g₁.vcomp g = g'.vcomp g) (c : Cell(F', X; g.vcomp i, i'.vcomp f))
    (r : Cell(X'', X; f'.vcomp f, f₁.vcomp q))
    (e : Cell(F', X; g.vcomp i, i'.vcomp q)) (c₁ : Cell(F'', X'; g₁.vcomp i', i''.vcomp f₁)) :
    FaceCellEquation i g i' i'' g' g₁ f' f₁ f q h c' c₁ c e r ↔
      eqToIso (congrArg (fun k => k.vcomp i) h) ≪≫
          bicategoryPaste (B := SchPseudofunctor.{u}) c c' ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) i'' r =
        bicategoryPaste (B := SchPseudofunctor.{u}) e c₁ :=
  Iff.rfl

end Pasting

/-- The unit cell, for any maps and cells which form a unit square. -/
private theorem exists_action_unit_cell_aux {S : Scheme.{u}} (G : Grp (Over S))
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
    (e : CoGrothendieck.map i.left ⋙ sliceExtensionTotalComparison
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
    (cell : Cell((groupSchemeActionProduct G.X (StackOver.ofSlice _ hGF hSF)).X,
      (StackOver.ofSlice _ hGX hSX).X;
      aF.vcomp i.left, (groupSchemeActionProductMap G.X i).left.vcomp aX))
    (hcell : ∀ V z, ComponentsAt hGF hSF hGX hSX α i e aF aX cell V z)
    (fix : Cell((groupSchemeActionProduct G.X (StackOver.ofSlice _ hGF hSF)).X,
      (StackOver.ofSlice _ hGX hSX).X;
      (groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice _ hGF hSF)).vcomp i.left,
      (groupSchemeActionProductMap G.X i).left.vcomp aX))
    (hfix : fix = Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) c i.left ≪≫ cell)
    {uF : StackInGroupoids.Hom (StackOver.ofSlice _ hGF hSF).X (groupSchemeActionProduct G.X (StackOver.ofSlice _ hGF hSF)).X}
    {uX : StackInGroupoids.Hom (StackOver.ofSlice _ hGX hSX).X (groupSchemeActionProduct G.X (StackOver.ofSlice _ hGX hSX)).X}
    (cu : Cell((StackOver.ofSlice _ hGF hSF).X, (groupSchemeActionProduct G.X (StackOver.ofSlice _ hGX hSX)).X;
      uF.vcomp (groupSchemeActionProductMap G.X i).left, i.left.vcomp uX))
    (ηp : Cell((StackOver.ofSlice _ hGX hSX).X, (StackOver.ofSlice _ hGX hSX).X;
      uX.vcomp (groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice _ hGX hSX)),
      Pseudofunctor.StrongTrans.id (StackOver.ofSlice _ hGX hSX).X.toSchPseudofunctor))
    (huF : ∀ (V : Scheme.{u}) (x : (StackOver.ofSlice _ hGF hSF).X.toSchPseudofunctor.obj ⟨op V⟩)
      (b : Over S) (β : b ⟶ ((uF.app ⟨op V⟩).toFunctor.obj x).snd.1.base),
      (Over.forget S).IsHomLift (𝟙 V) β → (yonedaGrp.obj G).map β.op
        (sliceExtensionActionGroupPoint hGF hSF V ((uF.app ⟨op V⟩).toFunctor.obj x)) = 1)
    (huX : ∀ (V : Scheme.{u}) (x : (StackOver.ofSlice _ hGX hSX).X.toSchPseudofunctor.obj ⟨op V⟩)
      (b : Over S) (β : b ⟶ ((uX.app ⟨op V⟩).toFunctor.obj x).snd.1.base),
      (Over.forget S).IsHomLift (𝟙 V) β → (yonedaGrp.obj G).map β.op
        (sliceExtensionActionGroupPoint hGX hSX V ((uX.app ⟨op V⟩).toFunctor.obj x)) = 1) :
    ∃ ηa : Cell((StackOver.ofSlice _ hGX hSX).X, (StackOver.ofSlice _ hGX hSX).X; uX.vcomp aX,
        Pseudofunctor.StrongTrans.id (StackOver.ofSlice _ hGX hSX).X.toSchPseudofunctor),
      SideCellEquation (A := (StackOver.ofSlice _ hGF hSF).X) (B := (StackOver.ofSlice _ hGX hSX).X)
          (PA := (groupSchemeActionProduct G.X (StackOver.ofSlice _ hGF hSF)).X) (PB := (groupSchemeActionProduct G.X (StackOver.ofSlice _ hGX hSX)).X)
          (TA := (StackOver.ofSlice _ hGF hSF).X) (TB := (StackOver.ofSlice _ hGX hSX).X) i.left (groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice _ hGF hSF))
          (groupSchemeActionProductMap G.X i).left i.left uF uX (groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice _ hGX hSX)) aX
          (Pseudofunctor.StrongTrans.id (StackOver.ofSlice _ hGX hSX).X.toSchPseudofunctor) cu (eqToIso (groupSchemeActionProductMap_projections G.X i).2.symm) fix ηp ηa := by
  subst haF haX hfix
  have hX : ∀ (V : Scheme.{u}) (x : (StackOver.ofSlice _ hGX hSX).X.toSchPseudofunctor.obj ⟨op V⟩), ∃ b₀ : Over S,
      HasVerticalLabel (x := pointTotal (coherentActionSliceMorphism hGX hSX ⟨_, rfl⟩) V
          ((uX.app ⟨op V⟩).toFunctor.obj x))
        (y := pointTotal (groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice _ hGX hSX)) V
          ((uX.app ⟨op V⟩).toFunctor.obj x)) V (1 : (yonedaGrp.obj G).obj (op b₀))
        ((coherentActionTranslation hGX hSX).hom.app ⟨V, (uX.app ⟨op V⟩).toFunctor.obj x⟩) := by
    intro V x
    have hb : (pointTotal (groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice _ hGX hSX)) V
        ((uX.app ⟨op V⟩).toFunctor.obj x)).base.left = V := pointTotal_base_left _ V _
    have h := (coherentActionTranslation_hasVerticalLabel hGX hSX V
      ((uX.app ⟨op V⟩).toFunctor.obj x)).pull (𝟙 _) (over_vertical_id hb)
    rw [huX V x _ (𝟙 _) (over_vertical_id hb)] at h
    exact ⟨_, h⟩
  have hF : ∀ (V : Scheme.{u}) (x : (StackOver.ofSlice _ hGF hSF).X.toSchPseudofunctor.obj ⟨op V⟩), ∃ b₀ : Over S,
      HasVerticalLabel (x := pointTotal (coherentActionSliceMorphism hGF hSF ⟨_, rfl⟩) V
          ((uF.app ⟨op V⟩).toFunctor.obj x))
        (y := pointTotal (groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice _ hGF hSF)) V
          ((uF.app ⟨op V⟩).toFunctor.obj x)) V (1 : (yonedaGrp.obj G).obj (op b₀))
        ((coherentActionTranslation hGF hSF).hom.app ⟨V, (uF.app ⟨op V⟩).toFunctor.obj x⟩) := by
    intro V x
    have hb : (pointTotal (groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice _ hGF hSF)) V
        ((uF.app ⟨op V⟩).toFunctor.obj x)).base.left = V := pointTotal_base_left _ V _
    have h := (coherentActionTranslation_hasVerticalLabel hGF hSF V
      ((uF.app ⟨op V⟩).toFunctor.obj x)).pull (𝟙 _) (over_vertical_id hb)
    rw [huF V x _ (𝟙 _) (over_vertical_id hb)] at h
    exact ⟨_, h⟩
  have key := exists_unit_cell_of_fixingCell α e (productMapSndCell hGF hSF hGX hSX i)
    (coherentActionTranslation hGF hSF) (coherentActionTranslation hGX hSX) c
    (fun V z => labelledTotalForget_fixingArrow hGF hSF c V z (hc V z)) cell
    (fun V z => (componentsAt_iff hGF hSF hGX hSX α i e vertical cell V z).mp (hcell V z))
    cu ηp hX hF
  obtain ⟨ηa, h⟩ := key
  exact ⟨ηa, (unit_equation_iff cu _ _ ηp ηa).mpr h⟩

/-- The multiplication cell, for any maps and cells which form a multiplication square. -/
private theorem exists_action_mul_cell_aux {S : Scheme.{u}} (G : Grp (Over S))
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
    (e : CoGrothendieck.map i.left ⋙ sliceExtensionTotalComparison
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
    (cell : Cell((groupSchemeActionProduct G.X (StackOver.ofSlice _ hGF hSF)).X,
      (StackOver.ofSlice _ hGX hSX).X;
      aF.vcomp i.left, (groupSchemeActionProductMap G.X i).left.vcomp aX))
    (hcell : ∀ V z, ComponentsAt hGF hSF hGX hSX α i e aF aX cell V z)
    (fix : Cell((groupSchemeActionProduct G.X (StackOver.ofSlice _ hGF hSF)).X,
      (StackOver.ofSlice _ hGX hSX).X;
      (groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice _ hGF hSF)).vcomp i.left,
      (groupSchemeActionProductMap G.X i).left.vcomp aX))
    (hfix : fix = Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) c i.left ≪≫ cell)
    {mF bF rF : StackInGroupoids.Hom (tripDom (S := S) (G := G.X) (StackOver.ofSlice _ hGF hSF).toBase) (groupSchemeActionProduct G.X (StackOver.ofSlice _ hGF hSF)).X}
    {mX bX rX : StackInGroupoids.Hom (tripDom (S := S) (G := G.X) (StackOver.ofSlice _ hGX hSX).toBase) (groupSchemeActionProduct G.X (StackOver.ofSlice _ hGX hSX)).X}
    {J : StackInGroupoids.Hom (tripDom (S := S) (G := G.X) (StackOver.ofSlice _ hGF hSF).toBase) (tripDom (S := S) (G := G.X) (StackOver.ofSlice _ hGX hSX).toBase)}
    (cm : Cell(tripDom (S := S) (G := G.X) (StackOver.ofSlice _ hGF hSF).toBase, (groupSchemeActionProduct G.X (StackOver.ofSlice _ hGX hSX)).X;
      mF.vcomp (groupSchemeActionProductMap G.X i).left, J.vcomp mX))
    (cb : Cell(tripDom (S := S) (G := G.X) (StackOver.ofSlice _ hGF hSF).toBase, (groupSchemeActionProduct G.X (StackOver.ofSlice _ hGX hSX)).X;
      bF.vcomp (groupSchemeActionProductMap G.X i).left, J.vcomp bX))
    (cr : Cell(tripDom (S := S) (G := G.X) (StackOver.ofSlice _ hGF hSF).toBase, (groupSchemeActionProduct G.X (StackOver.ofSlice _ hGX hSX)).X;
      rF.vcomp (groupSchemeActionProductMap G.X i).left, J.vcomp rX))
    (h₁ : rF.vcomp (groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice _ hGF hSF)) = mF.vcomp (groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice _ hGF hSF)))
    (h₂ : rF.vcomp (groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice _ hGF hSF)) = bF.vcomp (groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice _ hGF hSF)))
    (h₃ : bF.vcomp (groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice _ hGF hSF)) = mF.vcomp (groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice _ hGF hSF)))
    (ηmp : Cell(tripDom (S := S) (G := G.X) (StackOver.ofSlice _ hGX hSX).toBase, (StackOver.ofSlice _ hGX hSX).X; mX.vcomp (groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice _ hGX hSX)), rX.vcomp (groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice _ hGX hSX))))
    (ηbp : Cell(tripDom (S := S) (G := G.X) (StackOver.ofSlice _ hGX hSX).toBase, (StackOver.ofSlice _ hGX hSX).X; bX.vcomp (groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice _ hGX hSX)), rX.vcomp aX))
    (hmr : FaceCellEquation (A := (StackOver.ofSlice _ hGF hSF).X) (B := (StackOver.ofSlice _ hGX hSX).X)
        (PA := (groupSchemeActionProduct G.X (StackOver.ofSlice _ hGF hSF)).X) (PB := (groupSchemeActionProduct G.X (StackOver.ofSlice _ hGX hSX)).X)
        (TA := tripDom (S := S) (G := G.X) (StackOver.ofSlice _ hGF hSF).toBase) (TB := tripDom (S := S) (G := G.X) (StackOver.ofSlice _ hGX hSX).toBase)
        i.left (groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice _ hGF hSF))
        (groupSchemeActionProductMap G.X i).left J mF rF mX rX
        (groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice _ hGX hSX)) (groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice _ hGX hSX)) h₁ cm cr
        (eqToIso (groupSchemeActionProductMap_projections G.X i).2.symm) (eqToIso (groupSchemeActionProductMap_projections G.X i).2.symm) ηmp)
    (hbr : FaceCellEquation (A := (StackOver.ofSlice _ hGF hSF).X) (B := (StackOver.ofSlice _ hGX hSX).X)
        (PA := (groupSchemeActionProduct G.X (StackOver.ofSlice _ hGF hSF)).X) (PB := (groupSchemeActionProduct G.X (StackOver.ofSlice _ hGX hSX)).X)
        (TA := tripDom (S := S) (G := G.X) (StackOver.ofSlice _ hGF hSF).toBase) (TB := tripDom (S := S) (G := G.X) (StackOver.ofSlice _ hGX hSX).toBase)
        i.left (groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice _ hGF hSF))
        (groupSchemeActionProductMap G.X i).left J bF rF bX rX
        (groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice _ hGX hSX)) aX h₂ cb cr
        (eqToIso (groupSchemeActionProductMap_projections G.X i).2.symm) fix ηbp)
    (hmulX : ∀ (V : Scheme.{u}) (x : (tripDom (S := S) (G := G.X) (StackOver.ofSlice _ hGX hSX).toBase).toSchPseudofunctor.obj ⟨op V⟩)
      (b : Over S) (β₁ : b ⟶ ((bX.app ⟨op V⟩).toFunctor.obj x).snd.1.base)
      (β₂ : b ⟶ ((rX.app ⟨op V⟩).toFunctor.obj x).snd.1.base)
      (β₃ : b ⟶ ((mX.app ⟨op V⟩).toFunctor.obj x).snd.1.base),
      (Over.forget S).IsHomLift (𝟙 V) β₁ → (Over.forget S).IsHomLift (𝟙 V) β₂ →
      (Over.forget S).IsHomLift (𝟙 V) β₃ →
      (yonedaGrp.obj G).map β₃.op
          (sliceExtensionActionGroupPoint hGX hSX V ((mX.app ⟨op V⟩).toFunctor.obj x)) =
        (yonedaGrp.obj G).map β₁.op
            (sliceExtensionActionGroupPoint hGX hSX V ((bX.app ⟨op V⟩).toFunctor.obj x)) *
          (yonedaGrp.obj G).map β₂.op
            (sliceExtensionActionGroupPoint hGX hSX V ((rX.app ⟨op V⟩).toFunctor.obj x)))
    (hmulF : ∀ (V : Scheme.{u}) (x : (tripDom (S := S) (G := G.X) (StackOver.ofSlice _ hGF hSF).toBase).toSchPseudofunctor.obj ⟨op V⟩)
      (b : Over S) (β₁ : b ⟶ ((bF.app ⟨op V⟩).toFunctor.obj x).snd.1.base)
      (β₂ : b ⟶ ((rF.app ⟨op V⟩).toFunctor.obj x).snd.1.base)
      (β₃ : b ⟶ ((mF.app ⟨op V⟩).toFunctor.obj x).snd.1.base),
      (Over.forget S).IsHomLift (𝟙 V) β₁ → (Over.forget S).IsHomLift (𝟙 V) β₂ →
      (Over.forget S).IsHomLift (𝟙 V) β₃ →
      (yonedaGrp.obj G).map β₃.op
          (sliceExtensionActionGroupPoint hGF hSF V ((mF.app ⟨op V⟩).toFunctor.obj x)) =
        (yonedaGrp.obj G).map β₁.op
            (sliceExtensionActionGroupPoint hGF hSF V ((bF.app ⟨op V⟩).toFunctor.obj x)) *
          (yonedaGrp.obj G).map β₂.op
            (sliceExtensionActionGroupPoint hGF hSF V ((rF.app ⟨op V⟩).toFunctor.obj x))) :
    ∃ ηm : Cell(tripDom (S := S) (G := G.X) (StackOver.ofSlice _ hGX hSX).toBase, (StackOver.ofSlice _ hGX hSX).X; mX.vcomp aX, bX.vcomp aX),
      FaceCellEquation (A := (StackOver.ofSlice _ hGF hSF).X) (B := (StackOver.ofSlice _ hGX hSX).X)
          (PA := (groupSchemeActionProduct G.X (StackOver.ofSlice _ hGF hSF)).X) (PB := (groupSchemeActionProduct G.X (StackOver.ofSlice _ hGX hSX)).X)
          (TA := tripDom (S := S) (G := G.X) (StackOver.ofSlice _ hGF hSF).toBase) (TB := tripDom (S := S) (G := G.X) (StackOver.ofSlice _ hGX hSX).toBase)
          i.left (groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice _ hGF hSF))
          (groupSchemeActionProductMap G.X i).left J mF bF mX bX
          aX aX h₃ cm cb
          fix fix ηm := by
  subst haF haX hfix
  obtain ⟨ηm, h⟩ := exists_mul_cell_of_fixingCell α e (productMapSndCell hGF hSF hGX hSX i)
    (coherentActionTranslation hGF hSF) (coherentActionTranslation hGX hSX) c
    (fun V z => labelledTotalForget_fixingArrow hGF hSF c V z (hc V z)) cell
    (fun V z => (componentsAt_iff hGF hSF hGX hSX α i e vertical cell V z).mp (hcell V z))
    (fun V z => sliceExtensionActionGroupPoint hGX hSX V z)
    (coherentActionTranslation_hasVerticalLabel hGX hSX)
    (fun V z => sliceExtensionActionGroupPoint hGF hSF V z)
    (coherentActionTranslation_hasVerticalLabel hGF hSF)
    cm cb cr h₁ h₂ h₃ ηmp ηbp ((mul_equation_iff cm h₁ _ ηmp _ cr).mp hmr)
    ((mul_equation_iff cb h₂ _ ηbp _ cr).mp hbr) hmulX hmulF
  exact ⟨ηm, (mul_equation_iff cm h₃ _ ηm _ cb).mpr h⟩

/-- The unit cell for any action on the source that is pulled back from the base. -/
private theorem exists_unit_cell_of_action {S : Scheme.{u}} (G : Grp (Over S))
    {F X : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hGF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩)) (hSF : F.IsStack (Scheme.fppfTopology.over S))
    (hGX : ∀ U : (Over S)ᵒᵖ, IsGroupoid (X.obj ⟨U⟩)) (hSX : X.IsStack (Scheme.fppfTopology.over S)) (B₀ : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
    (K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    (hK : B₀.action = (Grothendieck.forget
      (CategoryTheory.Functor.comp.{u, u, u, u + 1, u + 1, u + 1} (yonedaGrp.obj G)
          (CategoryTheory.Functor.comp.{u, u, u, u + 1, u + 1, u + 1} (forget₂ GrpCat MonCat)
            MonCat.toCat))).toPseudofunctor.comp K)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X) (α : B₀.action ⟶ A.action)
    (i : StackOver.Hom (StackOver.ofSlice F hGF hSF) (StackOver.ofSlice X hGX hSX))
    (e : CoGrothendieck.map i.left ⋙ sliceExtensionTotalComparison X ≅
      sliceExtensionTotalComparison F ⋙ CoGrothendieck.map
        (show F ⟶ X from B₀.restrict ▸ A.restrict ▸
          (yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft α))
    (vertical : ∀ z, (CoGrothendieck.forget X).IsHomLift
      (𝟙 ((sliceExtensionTotalComparison F).obj z).base) (e.hom.app z))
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
    (cell : Cell((groupSchemeActionProduct G.X (StackOver.ofSlice F hGF hSF)).X, (StackOver.ofSlice X hGX hSX).X;
      (coherentActionMorphism (X := ⟨F, hGF, hSF⟩) B₀).left.vcomp i.left,
      (groupSchemeActionProductMap G.X i).left.vcomp (coherentActionMorphism (X := ⟨X, hGX, hSX⟩) A).left))
    (hcell : HasCoherentActionCellComponents (Y := ⟨F, hGF, hSF⟩)
      (X := ⟨X, hGX, hSX⟩) B₀ A α i e cell)
    (fix : Cell((groupSchemeActionProduct G.X (StackOver.ofSlice F hGF hSF)).X, (StackOver.ofSlice X hGX hSX).X;
      (groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice F hGF hSF)).vcomp i.left,
      (groupSchemeActionProductMap G.X i).left.vcomp (coherentActionMorphism (X := ⟨X, hGX, hSX⟩) A).left))
    (hfix : fix = Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) c i.left ≪≫ cell)
    {uF : StackInGroupoids.Hom (StackOver.ofSlice F hGF hSF).X (groupSchemeActionProduct G.X (StackOver.ofSlice F hGF hSF)).X}
    {uX : StackInGroupoids.Hom (StackOver.ofSlice X hGX hSX).X (groupSchemeActionProduct G.X (StackOver.ofSlice X hGX hSX)).X}
    (cu : Cell((StackOver.ofSlice F hGF hSF).X, (groupSchemeActionProduct G.X (StackOver.ofSlice X hGX hSX)).X;
      uF.vcomp (groupSchemeActionProductMap G.X i).left, i.left.vcomp uX))
    (ηp : Cell((StackOver.ofSlice X hGX hSX).X, (StackOver.ofSlice X hGX hSX).X;
      uX.vcomp (groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice X hGX hSX)),
      Pseudofunctor.StrongTrans.id (StackOver.ofSlice X hGX hSX).X.toSchPseudofunctor))
    (huF : ∀ (V : Scheme.{u}) (x : (StackOver.ofSlice F hGF hSF).X.toSchPseudofunctor.obj ⟨op V⟩)
      (b : Over S) (β : b ⟶ ((uF.app ⟨op V⟩).toFunctor.obj x).snd.1.base),
      (Over.forget S).IsHomLift (𝟙 V) β → (yonedaGrp.obj G).map β.op
        (sliceExtensionActionGroupPoint hGF hSF V ((uF.app ⟨op V⟩).toFunctor.obj x)) = 1)
    (huX : ∀ (V : Scheme.{u}) (x : (StackOver.ofSlice X hGX hSX).X.toSchPseudofunctor.obj ⟨op V⟩)
      (b : Over S) (β : b ⟶ ((uX.app ⟨op V⟩).toFunctor.obj x).snd.1.base),
      (Over.forget S).IsHomLift (𝟙 V) β → (yonedaGrp.obj G).map β.op
        (sliceExtensionActionGroupPoint hGX hSX V ((uX.app ⟨op V⟩).toFunctor.obj x)) = 1) :
    ∃ ηa : Cell((StackOver.ofSlice X hGX hSX).X, (StackOver.ofSlice X hGX hSX).X; uX.vcomp (coherentActionMorphism (X := ⟨X, hGX, hSX⟩) A).left,
        Pseudofunctor.StrongTrans.id (StackOver.ofSlice X hGX hSX).X.toSchPseudofunctor),
      SideCellEquation (A := (StackOver.ofSlice F hGF hSF).X) (B := (StackOver.ofSlice X hGX hSX).X)
          (PA := (groupSchemeActionProduct G.X (StackOver.ofSlice F hGF hSF)).X) (PB := (groupSchemeActionProduct G.X (StackOver.ofSlice X hGX hSX)).X)
          (TA := (StackOver.ofSlice F hGF hSF).X) (TB := (StackOver.ofSlice X hGX hSX).X) i.left (groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice F hGF hSF))
          (groupSchemeActionProductMap G.X i).left i.left uF uX (groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice X hGX hSX)) (coherentActionMorphism (X := ⟨X, hGX, hSX⟩) A).left
          (Pseudofunctor.StrongTrans.id (StackOver.ofSlice X hGX hSX).X.toSchPseudofunctor) cu (eqToIso (groupSchemeActionProductMap_projections G.X i).2.symm) fix ηp ηa := by
  obtain ⟨B, hB⟩ := B₀
  have hK' : B = (Grothendieck.forget
    (CategoryTheory.Functor.comp.{u, u, u, u + 1, u + 1, u + 1} (yonedaGrp.obj G)
      (CategoryTheory.Functor.comp.{u, u, u, u + 1, u + 1, u + 1} (forget₂ GrpCat MonCat)
        MonCat.toCat))).toPseudofunctor.comp K := hK
  subst hK'
  subst hB
  obtain ⟨A, hA⟩ := A
  subst hA
  exact exists_action_unit_cell_aux G hGF hSF hGX hSX α i e vertical
    (coherentActionMorphism_left (X := ⟨_, hGF, hSF⟩) ⟨_, rfl⟩)
    (coherentActionMorphism_left (X := ⟨_, hGX, hSX⟩) ⟨A, rfl⟩) c hc cell
    ((hasCoherentActionCellComponents_iff hGF hSF hGX hSX α i e cell).mp hcell) fix hfix
    cu ηp huF huX

/-- The multiplication cell for any action on the source that is pulled back from the base. -/
private theorem exists_mul_cell_of_action {S : Scheme.{u}} (G : Grp (Over S))
    {F X : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hGF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩)) (hSF : F.IsStack (Scheme.fppfTopology.over S))
    (hGX : ∀ U : (Over S)ᵒᵖ, IsGroupoid (X.obj ⟨U⟩)) (hSX : X.IsStack (Scheme.fppfTopology.over S)) (B₀ : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
    (K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    (hK : B₀.action = (Grothendieck.forget
      (CategoryTheory.Functor.comp.{u, u, u, u + 1, u + 1, u + 1} (yonedaGrp.obj G)
          (CategoryTheory.Functor.comp.{u, u, u, u + 1, u + 1, u + 1} (forget₂ GrpCat MonCat)
            MonCat.toCat))).toPseudofunctor.comp K)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X) (α : B₀.action ⟶ A.action)
    (i : StackOver.Hom (StackOver.ofSlice F hGF hSF) (StackOver.ofSlice X hGX hSX))
    (e : CoGrothendieck.map i.left ⋙ sliceExtensionTotalComparison X ≅
      sliceExtensionTotalComparison F ⋙ CoGrothendieck.map
        (show F ⟶ X from B₀.restrict ▸ A.restrict ▸
          (yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft α))
    (vertical : ∀ z, (CoGrothendieck.forget X).IsHomLift
      (𝟙 ((sliceExtensionTotalComparison F).obj z).base) (e.hom.app z))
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
    (cell : Cell((groupSchemeActionProduct G.X (StackOver.ofSlice F hGF hSF)).X, (StackOver.ofSlice X hGX hSX).X;
      (coherentActionMorphism (X := ⟨F, hGF, hSF⟩) B₀).left.vcomp i.left,
      (groupSchemeActionProductMap G.X i).left.vcomp (coherentActionMorphism (X := ⟨X, hGX, hSX⟩) A).left))
    (hcell : HasCoherentActionCellComponents (Y := ⟨F, hGF, hSF⟩)
      (X := ⟨X, hGX, hSX⟩) B₀ A α i e cell)
    (fix : Cell((groupSchemeActionProduct G.X (StackOver.ofSlice F hGF hSF)).X, (StackOver.ofSlice X hGX hSX).X;
      (groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice F hGF hSF)).vcomp i.left,
      (groupSchemeActionProductMap G.X i).left.vcomp (coherentActionMorphism (X := ⟨X, hGX, hSX⟩) A).left))
    (hfix : fix = Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) c i.left ≪≫ cell)
    {mF bF rF : StackInGroupoids.Hom (tripDom (S := S) (G := G.X) (StackOver.ofSlice F hGF hSF).toBase) (groupSchemeActionProduct G.X (StackOver.ofSlice F hGF hSF)).X}
    {mX bX rX : StackInGroupoids.Hom (tripDom (S := S) (G := G.X) (StackOver.ofSlice X hGX hSX).toBase) (groupSchemeActionProduct G.X (StackOver.ofSlice X hGX hSX)).X}
    {J : StackInGroupoids.Hom (tripDom (S := S) (G := G.X) (StackOver.ofSlice F hGF hSF).toBase) (tripDom (S := S) (G := G.X) (StackOver.ofSlice X hGX hSX).toBase)}
    (cm : Cell(tripDom (S := S) (G := G.X) (StackOver.ofSlice F hGF hSF).toBase, (groupSchemeActionProduct G.X (StackOver.ofSlice X hGX hSX)).X;
      mF.vcomp (groupSchemeActionProductMap G.X i).left, J.vcomp mX))
    (cb : Cell(tripDom (S := S) (G := G.X) (StackOver.ofSlice F hGF hSF).toBase, (groupSchemeActionProduct G.X (StackOver.ofSlice X hGX hSX)).X;
      bF.vcomp (groupSchemeActionProductMap G.X i).left, J.vcomp bX))
    (cr : Cell(tripDom (S := S) (G := G.X) (StackOver.ofSlice F hGF hSF).toBase, (groupSchemeActionProduct G.X (StackOver.ofSlice X hGX hSX)).X;
      rF.vcomp (groupSchemeActionProductMap G.X i).left, J.vcomp rX))
    (h₁ : rF.vcomp (groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice F hGF hSF)) = mF.vcomp (groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice F hGF hSF)))
    (h₂ : rF.vcomp (groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice F hGF hSF)) = bF.vcomp (groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice F hGF hSF)))
    (h₃ : bF.vcomp (groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice F hGF hSF)) = mF.vcomp (groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice F hGF hSF)))
    (ηmp : Cell(tripDom (S := S) (G := G.X) (StackOver.ofSlice X hGX hSX).toBase, (StackOver.ofSlice X hGX hSX).X; mX.vcomp (groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice X hGX hSX)), rX.vcomp (groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice X hGX hSX))))
    (ηbp : Cell(tripDom (S := S) (G := G.X) (StackOver.ofSlice X hGX hSX).toBase, (StackOver.ofSlice X hGX hSX).X; bX.vcomp (groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice X hGX hSX)), rX.vcomp (coherentActionMorphism (X := ⟨X, hGX, hSX⟩) A).left))
    (hmr : FaceCellEquation (A := (StackOver.ofSlice F hGF hSF).X) (B := (StackOver.ofSlice X hGX hSX).X)
        (PA := (groupSchemeActionProduct G.X (StackOver.ofSlice F hGF hSF)).X) (PB := (groupSchemeActionProduct G.X (StackOver.ofSlice X hGX hSX)).X)
        (TA := tripDom (S := S) (G := G.X) (StackOver.ofSlice F hGF hSF).toBase) (TB := tripDom (S := S) (G := G.X) (StackOver.ofSlice X hGX hSX).toBase)
        i.left (groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice F hGF hSF))
        (groupSchemeActionProductMap G.X i).left J mF rF mX rX
        (groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice X hGX hSX)) (groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice X hGX hSX)) h₁ cm cr
        (eqToIso (groupSchemeActionProductMap_projections G.X i).2.symm) (eqToIso (groupSchemeActionProductMap_projections G.X i).2.symm) ηmp)
    (hbr : FaceCellEquation (A := (StackOver.ofSlice F hGF hSF).X) (B := (StackOver.ofSlice X hGX hSX).X)
        (PA := (groupSchemeActionProduct G.X (StackOver.ofSlice F hGF hSF)).X) (PB := (groupSchemeActionProduct G.X (StackOver.ofSlice X hGX hSX)).X)
        (TA := tripDom (S := S) (G := G.X) (StackOver.ofSlice F hGF hSF).toBase) (TB := tripDom (S := S) (G := G.X) (StackOver.ofSlice X hGX hSX).toBase)
        i.left (groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice F hGF hSF))
        (groupSchemeActionProductMap G.X i).left J bF rF bX rX
        (groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice X hGX hSX)) (coherentActionMorphism (X := ⟨X, hGX, hSX⟩) A).left h₂ cb cr
        (eqToIso (groupSchemeActionProductMap_projections G.X i).2.symm) fix ηbp)
    (hmulX : ∀ (V : Scheme.{u}) (x : (tripDom (S := S) (G := G.X) (StackOver.ofSlice X hGX hSX).toBase).toSchPseudofunctor.obj ⟨op V⟩)
      (b : Over S) (β₁ : b ⟶ ((bX.app ⟨op V⟩).toFunctor.obj x).snd.1.base)
      (β₂ : b ⟶ ((rX.app ⟨op V⟩).toFunctor.obj x).snd.1.base)
      (β₃ : b ⟶ ((mX.app ⟨op V⟩).toFunctor.obj x).snd.1.base),
      (Over.forget S).IsHomLift (𝟙 V) β₁ → (Over.forget S).IsHomLift (𝟙 V) β₂ →
      (Over.forget S).IsHomLift (𝟙 V) β₃ →
      (yonedaGrp.obj G).map β₃.op
          (sliceExtensionActionGroupPoint hGX hSX V ((mX.app ⟨op V⟩).toFunctor.obj x)) =
        (yonedaGrp.obj G).map β₁.op
            (sliceExtensionActionGroupPoint hGX hSX V ((bX.app ⟨op V⟩).toFunctor.obj x)) *
          (yonedaGrp.obj G).map β₂.op
            (sliceExtensionActionGroupPoint hGX hSX V ((rX.app ⟨op V⟩).toFunctor.obj x)))
    (hmulF : ∀ (V : Scheme.{u}) (x : (tripDom (S := S) (G := G.X) (StackOver.ofSlice F hGF hSF).toBase).toSchPseudofunctor.obj ⟨op V⟩)
      (b : Over S) (β₁ : b ⟶ ((bF.app ⟨op V⟩).toFunctor.obj x).snd.1.base)
      (β₂ : b ⟶ ((rF.app ⟨op V⟩).toFunctor.obj x).snd.1.base)
      (β₃ : b ⟶ ((mF.app ⟨op V⟩).toFunctor.obj x).snd.1.base),
      (Over.forget S).IsHomLift (𝟙 V) β₁ → (Over.forget S).IsHomLift (𝟙 V) β₂ →
      (Over.forget S).IsHomLift (𝟙 V) β₃ →
      (yonedaGrp.obj G).map β₃.op
          (sliceExtensionActionGroupPoint hGF hSF V ((mF.app ⟨op V⟩).toFunctor.obj x)) =
        (yonedaGrp.obj G).map β₁.op
            (sliceExtensionActionGroupPoint hGF hSF V ((bF.app ⟨op V⟩).toFunctor.obj x)) *
          (yonedaGrp.obj G).map β₂.op
            (sliceExtensionActionGroupPoint hGF hSF V ((rF.app ⟨op V⟩).toFunctor.obj x))) :
    ∃ ηm : Cell(tripDom (S := S) (G := G.X) (StackOver.ofSlice X hGX hSX).toBase, (StackOver.ofSlice X hGX hSX).X; mX.vcomp (coherentActionMorphism (X := ⟨X, hGX, hSX⟩) A).left, bX.vcomp (coherentActionMorphism (X := ⟨X, hGX, hSX⟩) A).left),
      FaceCellEquation (A := (StackOver.ofSlice F hGF hSF).X) (B := (StackOver.ofSlice X hGX hSX).X)
          (PA := (groupSchemeActionProduct G.X (StackOver.ofSlice F hGF hSF)).X) (PB := (groupSchemeActionProduct G.X (StackOver.ofSlice X hGX hSX)).X)
          (TA := tripDom (S := S) (G := G.X) (StackOver.ofSlice F hGF hSF).toBase) (TB := tripDom (S := S) (G := G.X) (StackOver.ofSlice X hGX hSX).toBase)
          i.left (groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice F hGF hSF))
          (groupSchemeActionProductMap G.X i).left J mF bF mX bX
          (coherentActionMorphism (X := ⟨X, hGX, hSX⟩) A).left (coherentActionMorphism (X := ⟨X, hGX, hSX⟩) A).left h₃ cm cb
          fix fix ηm := by
  obtain ⟨B, hB⟩ := B₀
  have hK' : B = (Grothendieck.forget
    (CategoryTheory.Functor.comp.{u, u, u, u + 1, u + 1, u + 1} (yonedaGrp.obj G)
      (CategoryTheory.Functor.comp.{u, u, u, u + 1, u + 1, u + 1} (forget₂ GrpCat MonCat)
        MonCat.toCat))).toPseudofunctor.comp K := hK
  subst hK'
  subst hB
  obtain ⟨A, hA⟩ := A
  subst hA
  exact exists_action_mul_cell_aux G hGF hSF hGX hSX α i e vertical
    (coherentActionMorphism_left (X := ⟨_, hGF, hSF⟩) ⟨_, rfl⟩)
    (coherentActionMorphism_left (X := ⟨_, hGX, hSX⟩) ⟨A, rfl⟩) c hc cell
    ((hasCoherentActionCellComponents_iff hGF hSF hGX hSX α i e cell).mp hcell) fix hfix
    cm cb cr h₁ h₂ h₃ ηmp ηbp hmr hbr hmulX hmulF

/-- Let `F` have the trivial action and let `i : F ⟶ X` be equivariant for a coherent action on `X`.
Then the fixing cell is compatible with a unit cell and with a multiplication cell of the action on
`X`. -/
theorem exists_action_cells {S : Scheme.{u}} (G : Grp (Over S)) {F X : FppfSliceStack S}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (α : (BaseAct(G, F)).action ⟶ A.action) (i : StackOver.Hom (OnBase F) (OnBase X))
    (e : CoGrothendieck.map i.left ⋙ sliceExtensionTotalComparison X.val ≅
      sliceExtensionTotalComparison F.val ⋙ CoGrothendieck.map
        (show F.val ⟶ X.val from (BaseAct(G, F)).restrict ▸ A.restrict ▸
          (yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft α))
    (vertical : ∀ z, (CoGrothendieck.forget X.val).IsHomLift
      (𝟙 ((sliceExtensionTotalComparison F.val).obj z).base) (e.hom.app z))
    (fix : Cell((groupSchemeActionProduct G.X (OnBase F)).X, (OnBase X).X;
      (groupSchemeActionProjectionPseudofunctor G.X (OnBase F)).vcomp i.left,
      (groupSchemeActionProductMap G.X i).left.vcomp (coherentActionMorphism A).left))
    (hfix : fix = Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
      (trivialCoherentActionUnitCell G F) i.left ≪≫
        coherentActionMorphismCell (BaseAct(G, F)) A α i e vertical) :
    (∃ ηa : Cell((OnBase X).X, (OnBase X).X;
        (trivialDmStackGroupAction G X).unitMap.vcomp (coherentActionMorphism A).left,
        Pseudofunctor.StrongTrans.id (OnBase X).X.toSchPseudofunctor),
      IsFixingUnitCompatible G i (coherentActionMorphism A).left fix ηa) ∧
    ∃ ηm : Cell(tripDom (S := S) (G := G.X) (OnBase X).toBase, (OnBase X).X;
        (trivialDmStackGroupAction G X).mulWhisker.vcomp (coherentActionMorphism A).left,
        (coherentActionWhiskerMap G (coherentActionMorphism A).left
          (coherentActionMorphism A).w).vcomp (coherentActionMorphism A).left),
      IsFixingMulCompatible G i (coherentActionMorphism A).left (coherentActionMorphism A).w fix
        ηm := by
  obtain ⟨uF, uX, cu, ηp, huF, huX, hu⟩ := exists_unit_square G i
  obtain ⟨mF, bF, rF, mX, bX, rX, J, cm, cb, cr, h₁, h₂, h₃, ηmp, ηbp, hmr, hbr, hmulX, hmulF, hm⟩ :=
    exists_mul_square G i (coherentActionMorphism A).left (coherentActionMorphism A).w fix
  refine ⟨hu _ fix ?_, hm ?_⟩
  · exact exists_unit_cell_of_action G F.property.1 F.property.2 X.property.1 X.property.2
      (BaseAct(G, F)) F.val rfl A α i e vertical (trivialCoherentActionUnitCell G F)
      (trivialCoherentActionUnitCell_spec G F) (coherentActionMorphismCell (BaseAct(G, F)) A α i e
        vertical) (coherentActionMorphismCell_components (BaseAct(G, F)) A α i e vertical) fix hfix
      cu ηp huF huX
  · exact exists_mul_cell_of_action G F.property.1 F.property.2 X.property.1 X.property.2
      (BaseAct(G, F)) F.val rfl A α i e vertical (trivialCoherentActionUnitCell G F)
      (trivialCoherentActionUnitCell_spec G F) (coherentActionMorphismCell (BaseAct(G, F)) A α i e
        vertical) (coherentActionMorphismCell_components (BaseAct(G, F)) A α i e vertical) fix hfix
      cm cb cr h₁ h₂ h₃ ηmp ηbp hmr hbr hmulX hmulF

end HodgeAtoms
