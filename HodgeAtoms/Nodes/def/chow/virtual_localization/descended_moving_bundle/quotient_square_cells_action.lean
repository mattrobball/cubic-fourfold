module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_public.squareCellComponent
public import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_cell_components_unique.components_iff
public import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_cell_components_unique.formula
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.quotient_labelled_inertia
public import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_cell_components_unique
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.quotient_square_cells
import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_cell_components_unique.has_components_iff
import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_morphism.api

/-!
# The cells of the quotient squares of a map from a stack with trivial action, for any actions
-/

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open CategoryTheory.Pseudofunctor
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option autoImplicit false
set_option cleanup.letToHave false

local notation "Lab(" G ")" => Grothendieck (Functor.comp.{_, _, _, _, _, _ + 1} (yonedaGrp.obj G)
  (Functor.comp.{_, _, _, _, _, _ + 1} (forget₂ GrpCat MonCat) MonCat.toCat))
local notation "Drop(" G ")" => (Grothendieck.forget
  (Functor.comp.{_, _, _, _, _, _ + 1} (yonedaGrp.obj G)
  (Functor.comp.{_, _, _, _, _, _ + 1} (forget₂ GrpCat MonCat) MonCat.toCat))).toPseudofunctor
local notation "One(" G ")" => (yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor
local notation "Cmp(" G ", " α "; " i ")" =>
  CoGrothendieck.map i ⋙ sliceExtensionTotalComparison _ ≅
    sliceExtensionTotalComparison _ ⋙ CoGrothendieck.map (One(G).whiskerLeft α)
local notation "Vert(" e ")" => ∀ z, (CoGrothendieck.forget _).IsHomLift
  (𝟙 ((sliceExtensionTotalComparison _).obj z).base) ((e).hom.app z)
local notation "Pt(" G ", " U ")" =>
  (LocallyDiscrete.mk ((yonedaGrp.obj G).singleObjSection.toFunctor.obj (op U)))
local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

variable {S : Scheme.{u}} {G : Grp (Over S)}

/-- `exists_quotientSquareCells` for stacks which are only equal to those obtained from the actions by
restriction to trivial labels. -/
theorem exists_quotientSquareCells_of_action {F X Z Z' : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hGF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩)) (hSF : F.IsStack (Scheme.fppfTopology.over S))
    (hGX : ∀ U : (Over S)ᵒᵖ, IsGroupoid (X.obj ⟨U⟩)) (hSX : X.IsStack (Scheme.fppfTopology.over S))
    (hGZ : ∀ U : (Over S)ᵒᵖ, IsGroupoid (Z.obj ⟨U⟩)) (hSZ : Z.IsStack (Scheme.fppfTopology.over S))
    (hGZ' : ∀ U : (Over S)ᵒᵖ, IsGroupoid (Z'.obj ⟨U⟩)) (hSZ' : Z'.IsStack (Scheme.fppfTopology.over S))
    {K₀ K K' : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hK : One(G).comp (Drop(G).comp K) = Z) (hK' : One(G).comp (Drop(G).comp K') = Z')
    (B₀ : CoherentGroupPresheafAction (yonedaGrp.obj G) F) (hB₀ : B₀.action = Drop(G).comp K₀)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X) (α : B₀.action ⟶ A.action)
    (i : StackOver.Hom (StackOver.ofSlice F hGF hSF) (StackOver.ofSlice X hGX hSX))
    (eᵢ : CoGrothendieck.map i.left ⋙ sliceExtensionTotalComparison X ≅
      sliceExtensionTotalComparison F ⋙ CoGrothendieck.map
        (show F ⟶ X from B₀.restrict ▸ A.restrict ▸ One(G).whiskerLeft α))
    (vᵢ : ∀ z, (CoGrothendieck.forget X).IsHomLift
      (𝟙 ((sliceExtensionTotalComparison F).obj z).base) (eᵢ.hom.app z))
    {q : B₀.action ⟶ Drop(G).comp K} {jq : F ⟶ Z} (hq : HEq jq (One(G).whiskerLeft q))
    (t : StackInGroupoids.Hom (StackOver.ofSlice F hGF hSF).X (StackOver.ofSlice Z hGZ hSZ).X)
    (e : CoGrothendieck.map t ⋙ sliceExtensionTotalComparison Z ≅
      sliceExtensionTotalComparison F ⋙ CoGrothendieck.map jq)
    (v : ∀ z, (CoGrothendieck.forget Z).IsHomLift
      (𝟙 ((sliceExtensionTotalComparison F).obj z).base) (e.hom.app z))
    {q' : A.action ⟶ Drop(G).comp K'} {jq' : X ⟶ Z'} (hq' : HEq jq' (One(G).whiskerLeft q'))
    (t' : StackInGroupoids.Hom (StackOver.ofSlice X hGX hSX).X (StackOver.ofSlice Z' hGZ' hSZ').X)
    (e' : CoGrothendieck.map t' ⋙ sliceExtensionTotalComparison Z' ≅
      sliceExtensionTotalComparison X ⋙ CoGrothendieck.map jq')
    (v' : ∀ z, (CoGrothendieck.forget Z').IsHomLift
      (𝟙 ((sliceExtensionTotalComparison X).obj z).base) (e'.hom.app z))
    {d : K ⟶ K'} {jd : Z ⟶ Z'} (hd : HEq jd (One(G).whiskerLeft (Drop(G).whiskerLeft d)))
    (f : StackInGroupoids.Hom (StackOver.ofSlice Z hGZ hSZ).X (StackOver.ofSlice Z' hGZ' hSZ').X)
    (eᵩ : CoGrothendieck.map f ⋙ sliceExtensionTotalComparison Z' ≅
      sliceExtensionTotalComparison Z ⋙ CoGrothendieck.map jd)
    (vᵩ : ∀ z, (CoGrothendieck.forget Z').IsHomLift
      (𝟙 ((sliceExtensionTotalComparison Z).obj z).base) (eᵩ.hom.app z))
    (θ : q ≫ Drop(G).whiskerLeft d ≅ α ≫ q')
    (c : Cell((groupSchemeActionProduct G.X (StackOver.ofSlice F hGF hSF)).X, (StackOver.ofSlice F hGF hSF).X;
      groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice F hGF hSF),
      (coherentActionMorphism (X := ⟨F, hGF, hSF⟩) B₀).left))
    (hc : ∀ (V : Scheme.{u}) (z : (groupSchemeActionProduct G.X
        (StackOver.ofSlice F hGF hSF)).X.toSchPseudofunctor.obj ⟨op V⟩),
      let inc := CoGrothendieck.ι (StackOver.ofSlice F hGF hSF).X.toSchPseudofunctor V
      let total := sliceExtensionTotalComparison F
      let y := total.obj (inc.obj
        (((groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice F hGF hSF)).app ⟨op V⟩).toFunctor.obj z))
      HEq (total.map (inc.map ((c.hom.as.app ⟨op V⟩).toNatTrans.app z)))
        ((CoGrothendieck.ι F y.base).map ((F.mapId ⟨op y.base⟩).inv.toNatTrans.app y.fiber)))
    (cell : Cell((groupSchemeActionProduct G.X (StackOver.ofSlice F hGF hSF)).X, (StackOver.ofSlice X hGX hSX).X;
      (coherentActionMorphism (X := ⟨F, hGF, hSF⟩) B₀).left.vcomp i.left,
      (groupSchemeActionProductMap G.X i).left.vcomp (coherentActionMorphism (X := ⟨X, hGX, hSX⟩) A).left))
    (hcell : HasCoherentActionCellComponents (Y := ⟨F, hGF, hSF⟩) (X := ⟨X, hGX, hSX⟩) B₀ A α i eᵢ cell)
    (w₀ : Cell((groupSchemeActionProduct G.X (StackOver.ofSlice F hGF hSF)).X, (StackOver.ofSlice Z hGZ hSZ).X;
      Pseudofunctor.StrongTrans.vcomp (groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice F hGF hSF)) t,
      Pseudofunctor.StrongTrans.vcomp (groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice F hGF hSF)) t))
    {q₁ : Drop(G).comp K₀ ⟶ Drop(G).comp K} (hq₁ : HEq q q₁)
    (hw : ∀ (V : Scheme.{u}) (z : (groupSchemeActionProduct G.X
        (StackOver.ofSlice F hGF hSF)).X.toSchPseudofunctor.obj ⟨op V⟩) (a : K₀.obj ⟨op z.snd.1.base⟩),
      HEq a z.snd.1.fiber →
      HEq (e.inv.app ⟨V, z.snd⟩ ≫
          (show (sliceExtensionTotalComparison Z).obj ⟨V, (t.app ⟨op V⟩).toFunctor.obj z.snd⟩ ⟶
              (sliceExtensionTotalComparison Z).obj ⟨V, (t.app ⟨op V⟩).toFunctor.obj z.snd⟩ from
            ((w₀.hom.as.app ⟨op V⟩).toNatTrans.app z).1) ≫ e.hom.app ⟨V, z.snd⟩).fiber
        ((trivialActionLabelIso (yonedaGrp.obj G) K₀ K q₁ z.snd.1.base
            (sliceExtensionActionGroupPoint hGF hSF V z) a).inv ≫
          (K.mapId ⟨op z.snd.1.base⟩).inv.toNatTrans.app _))
    {s : Cell((groupSchemeActionProduct G.X (StackOver.ofSlice F hGF hSF)).X, (StackOver.ofSlice X hGX hSX).X;
      Pseudofunctor.StrongTrans.vcomp (groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice F hGF hSF)) i.left,
      Pseudofunctor.StrongTrans.vcomp (groupSchemeActionProductMap G.X i).left
        (groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice X hGX hSX)))}
    (hs : s = (eqToIso (groupSchemeActionProductMap_projections G.X i).2.symm :
      Cell((groupSchemeActionProduct G.X (StackOver.ofSlice F hGF hSF)).X, (StackOver.ofSlice X hGX hSX).X;
      Pseudofunctor.StrongTrans.vcomp (groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice F hGF hSF)) i.left,
      Pseudofunctor.StrongTrans.vcomp (groupSchemeActionProductMap G.X i).left
        (groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice X hGX hSX)))))
    (bij : ∀ (U : Over S) (x y : A.action.obj Pt(G, U)), Function.Bijective
      (fun v : Σ g : (yonedaGrp.obj G).obj (op U),
          x ⟶ (A.action.map (singleObjSectionLabel (op U) g).toLoc).toFunctor.obj y =>
        (show (q'.app Pt(G, U)).toFunctor.obj x ⟶ (q'.app Pt(G, U)).toFunctor.obj y from
          (q'.app Pt(G, U)).toFunctor.map v.2 ≫
            (q'.naturality (singleObjSectionLabel (op U) v.1).toLoc).hom.toNatTrans.app y ≫
              (K'.mapId ⟨op U⟩).hom.toNatTrans.app ((q'.app Pt(G, U)).toFunctor.obj y)))) :
    let pr : StackInGroupoids.Hom (groupSchemeActionProduct G.X (StackOver.ofSlice F hGF hSF)).X
        (StackOver.ofSlice F hGF hSF).X :=
      groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice F hGF hSF)
    let pr' : StackInGroupoids.Hom (groupSchemeActionProduct G.X (StackOver.ofSlice X hGX hSX)).X
        (StackOver.ofSlice X hGX hSX).X :=
      groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice X hGX hSX)
    let j : StackInGroupoids.Hom (groupSchemeActionProduct G.X (StackOver.ofSlice F hGF hSF)).X
        (groupSchemeActionProduct G.X (StackOver.ofSlice X hGX hSX)).X := (groupSchemeActionProductMap G.X i).left
    let aX : StackInGroupoids.Hom (groupSchemeActionProduct G.X (StackOver.ofSlice X hGX hSX)).X
        (StackOver.ofSlice X hGX hSX).X := (coherentActionMorphism (X := ⟨X, hGX, hSX⟩) A).left
    ∃ (κ : Cell((StackOver.ofSlice F hGF hSF).X, (StackOver.ofSlice Z' hGZ' hSZ').X;
          t.vcomp f, i.left.vcomp t'))
      (m : Cell((groupSchemeActionProduct G.X (StackOver.ofSlice X hGX hSX)).X,
          (StackOver.ofSlice Z' hGZ' hSZ').X; pr'.vcomp t', aX.vcomp t')),
      IsTwoCartesianWithCell t' t' pr' aX m ∧
      ∀ z, (CoGrothendieck.map f).map (squareCellComponent pr t pr t w₀ z) ≫
          squareCellComponent t f i.left t' κ ((CoGrothendieck.map pr).obj z) ≫
            (CoGrothendieck.map t').map (squareCellComponent pr i.left j aX
              (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) c i.left ≪≫ cell) z) =
        squareCellComponent t f i.left t' κ ((CoGrothendieck.map pr).obj z) ≫
          (CoGrothendieck.map t').map (squareCellComponent pr i.left j pr' s z) ≫
            squareCellComponent pr' t' aX t' m ((CoGrothendieck.map j).obj z) := by
  obtain ⟨B, hB⟩ := B₀
  have hB' : B = Drop(G).comp K₀ := hB₀
  subst hB'
  subst hB
  obtain ⟨A, hA⟩ := A
  subst hA
  subst hK hK'
  obtain rfl := eq_of_heq hq
  obtain rfl := eq_of_heq hq'
  obtain rfl := eq_of_heq hd
  obtain rfl := eq_of_heq hq₁
  have hs1 : s = productMapSndCell hGF hSF hGX hSX i := hs
  have key := exists_quotientSquareCells hGF hSF hGX hSX hGZ hSZ hGZ' hSZ' α i eᵢ vᵢ q t e v q' t' e' v' d f eᵩ vᵩ θ
    (coherentActionMorphism_left (X := ⟨_, hGF, hSF⟩) ⟨_, rfl⟩)
    (coherentActionMorphism_left (X := ⟨_, hGX, hSX⟩) ⟨A, rfl⟩) c hc cell
    ((hasCoherentActionCellComponents_iff hGF hSF hGX hSX α i eᵢ cell).mp hcell) w₀
    (fun V z => hw V z z.snd.1.fiber HEq.rfl)
    hs1 bij
  intro pr pr' j aX
  dsimp only at key
  dsimp only [pr, pr', j, aX]
  with_reducible exact key

end HodgeAtoms.Stack
