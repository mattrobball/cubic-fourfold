module

public import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_cell_components
public import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.prescribed_components
import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_cell_components.api
import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_morphism.api
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.restrict_group.forget.api

/-!
# The components of an equivariance cell restricted along a homomorphism of groups
-/

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Pseudofunctor
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

local notation "J" T:max => (yonedaGrp.obj T).singleObjSection.toFunctor
local notation "Lab[" ρ "]" =>
  (CategoryTheory.Grothendieck.map (Functor.whiskerRight (yonedaGrp.map ρ)
    (forget₂ GrpCat MonCat ⋙ MonCat.toCat))).toPseudofunctor

local notation "Rel[" ρ "]" =>
  (CategoryTheory.Grothendieck.map (Functor.whiskerRight ρ (forget₂ GrpCat MonCat ⋙ MonCat.toCat))).toPseudofunctor

local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

variable {S : Scheme.{u}}

/-- The image of an arrow of a fibre in the total categories of two equal pseudofunctors. -/
private theorem ι_map_heq {C : Type*} [Category* C] {F F' : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (h : F = F') {U : C} {x y : F.obj ⟨op U⟩} {x' y' : F'.obj ⟨op U⟩} (hx : HEq x x')
    (hy : HEq y y') {f : x ⟶ y} {f' : x' ⟶ y'} (hf : HEq f f') :
    HEq ((CoGrothendieck.ι F U).map f) ((CoGrothendieck.ι F' U).map f') := by
  subst h
  obtain rfl := eq_of_heq hx
  obtain rfl := eq_of_heq hy
  obtain rfl := eq_of_heq hf
  exact HEq.rfl

/-- The components prescribed by the restriction of `α` along `ρ` at the label `s` are those
prescribed by `α` at the label `ρ(s)`. -/
private theorem prescribedComponents_relabel {C : Type*} [Category* C] {P Q : Cᵒᵖ ⥤ GrpCat.{u}}
    (ρ : P ⟶ Q) {BY BX : LocallyDiscrete (Grothendieck (Q ⋙ forget₂ GrpCat MonCat ⋙
      MonCat.toCat)) ⥤ᵖ Cat.{u, u + 1}} (α : BY ⟶ BX)
    (hX : P.singleObjSection.toFunctor.toPseudofunctor.comp ((Rel[ρ]).comp BX) =
      Q.singleObjSection.toFunctor.toPseudofunctor.comp BX)
    {U : C} (s : P.obj (op U)) (b₀ : BY.obj ⟨Q.singleObjSection.toFunctor.obj (op U)⟩)
    {W₀ : (Q.singleObjSection.toFunctor.toPseudofunctor.comp BY).CoGrothendieck}
    {W₁ W₂ W₃ : (Q.singleObjSection.toFunctor.toPseudofunctor.comp BX).CoGrothendieck}
    (e₁ : W₁ ⟶ (CoGrothendieck.map
      (Q.singleObjSection.toFunctor.toPseudofunctor.whiskerLeft α)).obj W₀)
    (e₂ : (CoGrothendieck.map
      (Q.singleObjSection.toFunctor.toPseudofunctor.whiskerLeft α)).obj ⟨U, b₀⟩ ⟶ W₂)
    (κ : W₁ ⟶ W₃)
    (h : ∃ (g : P.singleObjSection.toFunctor.obj (op U) ⟶ P.singleObjSection.toFunctor.obj (op U))
      (_ : HEq g.fiber s) (_ : g.base = 𝟙 _)
      (b : ((Rel[ρ]).comp BY).obj ⟨P.singleObjSection.toFunctor.obj (op U)⟩) (_ : HEq b b₀)
      (c d : ((Rel[ρ]).comp BX).obj ⟨P.singleObjSection.toFunctor.obj (op U)⟩)
      (_ : HEq c W₁.fiber) (_ : HEq d W₂.fiber)
      (m : c ⟶ (((Rel[ρ]).whiskerLeft α).app
        ⟨P.singleObjSection.toFunctor.obj (op U)⟩).toFunctor.obj
          ((((Rel[ρ]).comp BY).map ⟨g⟩).toFunctor.obj b))
      (n : (((Rel[ρ]).whiskerLeft α).app
        ⟨P.singleObjSection.toFunctor.obj (op U)⟩).toFunctor.obj b ⟶ d),
      HEq ((CoGrothendieck.ι (P.singleObjSection.toFunctor.toPseudofunctor.comp
        ((Rel[ρ]).comp BX)) U).map m) e₁ ∧
      HEq ((CoGrothendieck.ι (P.singleObjSection.toFunctor.toPseudofunctor.comp
        ((Rel[ρ]).comp BX)) U).map n) e₂ ∧
      HEq κ ((CoGrothendieck.ι (P.singleObjSection.toFunctor.toPseudofunctor.comp
        ((Rel[ρ]).comp BX)) U).map
          (m ≫ (((Rel[ρ]).whiskerLeft α).naturality ⟨g⟩).hom.toNatTrans.app b ≫
            (((Rel[ρ]).comp BX).map ⟨g⟩).toFunctor.map n))) :
    PrescribedComponents α (ρ.app (op U) s) b₀ e₁ e₂ κ := by
  obtain ⟨g, hg, hg', b, hb, c, d, hc, hd, m, n, hm, hn, hκ⟩ := h
  exact ⟨(CategoryTheory.Grothendieck.map (Functor.whiskerRight ρ (forget₂ GrpCat MonCat ⋙ MonCat.toCat))).map g,
    relabel_fiber ρ g s hg, hg', b, hb, c, d, hc, hd, m, n,
    (ι_map_heq hX HEq.rfl HEq.rfl HEq.rfl).symm.trans hm,
    (ι_map_heq hX HEq.rfl HEq.rfl HEq.rfl).symm.trans hn,
    hκ.trans (ι_map_heq hX HEq.rfl HEq.rfl HEq.rfl)⟩

/-- The underlying map of an equivariant map of coherent actions. -/
noncomputable abbrev coherentUnderlyingTrans {G : Grp (Over S)} {Y X : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (B : CoherentGroupPresheafAction (yonedaGrp.obj G) Y)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X) (α : B.action ⟶ A.action) : Y ⟶ X :=
  show Y ⟶ X from B.restrict ▸ A.restrict ▸
    (yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft α

/-- The components prescribed for a restricted map `α'` and comparison `e'`, written out for functors to
the total categories, are those prescribed by `α` and `e` at the image of the label under `ρ`. -/
private theorem prescribedComponents_of_restricted {C : Type*} [Category* C] {P Q : Cᵒᵖ ⥤ GrpCat.{u}}
    (ρ : P ⟶ Q) {BY BX : LocallyDiscrete (Grothendieck (Q ⋙ forget₂ GrpCat MonCat ⋙
      MonCat.toCat)) ⥤ᵖ Cat.{u, u + 1}} (α : BY ⟶ BX)
    {BY' BX' : LocallyDiscrete (Grothendieck (P ⋙ forget₂ GrpCat MonCat ⋙
      MonCat.toCat)) ⥤ᵖ Cat.{u, u + 1}} (hBY : BY' = (Rel[ρ]).comp BY)
    (hBX : BX' = (Rel[ρ]).comp BX)
    (hX : P.singleObjSection.toFunctor.toPseudofunctor.comp BX' =
      Q.singleObjSection.toFunctor.toPseudofunctor.comp BX)
    (α' : BY' ⟶ BX') (hα : HEq α' ((Rel[ρ]).whiskerLeft α))
    {E E' : Type*} [Category* E] [Category* E']
    (TY : E ⥤ (Q.singleObjSection.toFunctor.toPseudofunctor.comp BY).CoGrothendieck)
    (TX : E' ⥤ (Q.singleObjSection.toFunctor.toPseudofunctor.comp BX).CoGrothendieck) (I : E ⥤ E')
    (e : I ⋙ TX ≅ TY ⋙ CoGrothendieck.map
      (Q.singleObjSection.toFunctor.toPseudofunctor.whiskerLeft α))
    {β : Q.singleObjSection.toFunctor.toPseudofunctor.comp BY ⟶
      Q.singleObjSection.toFunctor.toPseudofunctor.comp BX}
    (e' : I ⋙ TX ≅ TY ⋙ CoGrothendieck.map β)
    (he : ∀ z, HEq (e'.hom.app z) (e.hom.app z)) (he' : ∀ z, HEq (e'.inv.app z) (e.inv.app z))
    (ty y : E) {x : E'} (κ : I.obj ty ⟶ x) (t : P.obj (op (TY.obj y).base))
    (h : ∃ (g : P.singleObjSection.toFunctor.obj (op (TY.obj y).base) ⟶
        P.singleObjSection.toFunctor.obj (op (TY.obj y).base))
      (_ : HEq g.fiber t) (_ : g.base = 𝟙 _)
      (b : BY'.obj ⟨P.singleObjSection.toFunctor.obj (op (TY.obj y).base)⟩)
      (_ : HEq b (TY.obj y).fiber)
      (c d : BX'.obj ⟨P.singleObjSection.toFunctor.obj (op (TY.obj y).base)⟩)
      (_ : HEq c ((I ⋙ TX).obj ty).fiber) (_ : HEq d ((I ⋙ TX).obj y).fiber)
      (m : c ⟶ (α'.app ⟨P.singleObjSection.toFunctor.obj (op (TY.obj y).base)⟩).toFunctor.obj
        ((BY'.map ⟨g⟩).toFunctor.obj b))
      (n : (α'.app ⟨P.singleObjSection.toFunctor.obj (op (TY.obj y).base)⟩).toFunctor.obj b ⟶ d),
      HEq ((CoGrothendieck.ι (P.singleObjSection.toFunctor.toPseudofunctor.comp BX')
        (TY.obj y).base).map m) (e'.hom.app ty) ∧
      HEq ((CoGrothendieck.ι (P.singleObjSection.toFunctor.toPseudofunctor.comp BX')
        (TY.obj y).base).map n) (e'.inv.app y) ∧
      HEq (TX.map κ) ((CoGrothendieck.ι (P.singleObjSection.toFunctor.toPseudofunctor.comp BX')
        (TY.obj y).base).map (m ≫ (α'.naturality ⟨g⟩).hom.toNatTrans.app b ≫
          (BX'.map ⟨g⟩).toFunctor.map n))) :
    PrescribedComponents α (ρ.app _ t) (TY.obj y).fiber (W₀ := TY.obj ty) (W₁ := (I ⋙ TX).obj ty)
      (W₂ := (I ⋙ TX).obj y) (W₃ := TX.obj x) (e.hom.app ty) (e.inv.app y) (TX.map κ) := by
  subst hBY hBX
  obtain rfl := eq_of_heq hα
  obtain ⟨g, hg, hg', b, hb, c, d, hc, hd, m, n, hm, hn, hκ⟩ := h
  exact prescribedComponents_relabel ρ α hX _ _ _ _ _
    ⟨g, hg, hg', b, hb, c, d, hc, hd, m, n, hm.trans (he _), hn.trans (he' _), hκ⟩

/-- The components prescribed by `α` at the image under `ρ` of the label of a point, for any two maps
from the action products of `G`. -/
abbrev RestrictedLabelComponentsAt {G T : Grp (Over S)} (ρ : G ⟶ T)
    {BY BX : LocallyDiscrete (Grothendieck (yonedaGrp.obj T ⋙ forget₂ GrpCat MonCat ⋙
      MonCat.toCat)) ⥤ᵖ Cat.{u, u + 1}}
    (hGY : ∀ U : (Over S)ᵒᵖ, IsGroupoid (((J T).toPseudofunctor.comp BY).obj ⟨U⟩))
    (hSY : ((J T).toPseudofunctor.comp BY).IsStack (Scheme.fppfTopology.over S))
    (hGX : ∀ U : (Over S)ᵒᵖ, IsGroupoid (((J T).toPseudofunctor.comp BX).obj ⟨U⟩))
    (hSX : ((J T).toPseudofunctor.comp BX).IsStack (Scheme.fppfTopology.over S))
    (α : BY ⟶ BX) (i : StackOver.Hom (StackOver.ofSlice _ hGY hSY) (StackOver.ofSlice _ hGX hSX))
    (e : CoGrothendieck.map i.left ⋙ sliceExtensionTotalComparison ((J T).toPseudofunctor.comp BX) ≅
      sliceExtensionTotalComparison ((J T).toPseudofunctor.comp BY) ⋙
        CoGrothendieck.map ((J T).toPseudofunctor.whiskerLeft α))
    (aY : (groupSchemeActionProduct G.X (StackOver.ofSlice _ hGY hSY)).X.toSchPseudofunctor ⟶
      (StackOver.ofSlice _ hGY hSY).X.toSchPseudofunctor)
    (aX : (groupSchemeActionProduct G.X (StackOver.ofSlice _ hGX hSX)).X.toSchPseudofunctor ⟶
      (StackOver.ofSlice _ hGX hSX).X.toSchPseudofunctor)
    (cell : aY ≫ i.left ≅ (groupSchemeActionProductMap G.X i).left ≫ aX) (V : Scheme.{u})
    (z : (groupSchemeActionProduct G.X (StackOver.ofSlice _ hGY hSY)).X.toSchPseudofunctor.obj ⟨op V⟩) :
    Prop :=
  CellComponentsAt α e aY (groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice _ hGY hSY))
      cell V z ((yonedaGrp.map ρ).app (op z.snd.1.base) (sliceExtensionActionGroupPoint hGY hSY V z))

/-- The components in the total category, at the image under `ρ` of the label of a point, are those read
on the action maps. -/
private theorem restrictedLabelComponentsAt_iff {G T : Grp (Over S)} (ρ : G ⟶ T)
    {BY BX : LocallyDiscrete (Grothendieck (yonedaGrp.obj T ⋙ forget₂ GrpCat MonCat ⋙
      MonCat.toCat)) ⥤ᵖ Cat.{u, u + 1}}
    (hGY : ∀ U : (Over S)ᵒᵖ, IsGroupoid (((J T).toPseudofunctor.comp BY).obj ⟨U⟩))
    (hSY : ((J T).toPseudofunctor.comp BY).IsStack (Scheme.fppfTopology.over S))
    (hGX : ∀ U : (Over S)ᵒᵖ, IsGroupoid (((J T).toPseudofunctor.comp BX).obj ⟨U⟩))
    (hSX : ((J T).toPseudofunctor.comp BX).IsStack (Scheme.fppfTopology.over S))
    (α : BY ⟶ BX) (i : StackOver.Hom (StackOver.ofSlice _ hGY hSY) (StackOver.ofSlice _ hGX hSX))
    (e : CoGrothendieck.map i.left ⋙ sliceExtensionTotalComparison ((J T).toPseudofunctor.comp BX) ≅
      sliceExtensionTotalComparison ((J T).toPseudofunctor.comp BY) ⋙
        CoGrothendieck.map ((J T).toPseudofunctor.whiskerLeft α))
    (aY : (groupSchemeActionProduct G.X (StackOver.ofSlice _ hGY hSY)).X.toSchPseudofunctor ⟶
      (StackOver.ofSlice _ hGY hSY).X.toSchPseudofunctor)
    (aX : (groupSchemeActionProduct G.X (StackOver.ofSlice _ hGX hSX)).X.toSchPseudofunctor ⟶
      (StackOver.ofSlice _ hGX hSX).X.toSchPseudofunctor)
    (cell : aY ≫ i.left ≅ (groupSchemeActionProductMap G.X i).left ≫ aX) (V : Scheme.{u})
    (z : (groupSchemeActionProduct G.X (StackOver.ofSlice _ hGY hSY)).X.toSchPseudofunctor.obj ⟨op V⟩) :
    PrescribedComponents α (P := yonedaGrp.obj T) (U := ((sliceExtensionTotalComparison ((J T).toPseudofunctor.comp BY)).obj
      ((CoGrothendieck.ι (StackOver.ofSlice _ hGY hSY).X.toSchPseudofunctor V).obj
        (((groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice _ hGY hSY)).app
          ⟨op V⟩).toFunctor.obj z))).base)
      ((yonedaGrp.map ρ).app (op z.snd.1.base) (sliceExtensionActionGroupPoint hGY hSY V z))
      ((sliceExtensionTotalComparison ((J T).toPseudofunctor.comp BY)).obj
      ((CoGrothendieck.ι (StackOver.ofSlice _ hGY hSY).X.toSchPseudofunctor V).obj
        (((groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice _ hGY hSY)).app
          ⟨op V⟩).toFunctor.obj z))).fiber
      (e.hom.app ((CoGrothendieck.ι (StackOver.ofSlice _ hGY hSY).X.toSchPseudofunctor V).obj
        ((aY.app ⟨op V⟩).toFunctor.obj z)))
      (e.inv.app ((CoGrothendieck.ι (StackOver.ofSlice _ hGY hSY).X.toSchPseudofunctor V).obj
        (((groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice _ hGY hSY)).app
          ⟨op V⟩).toFunctor.obj z)))
      ((sliceExtensionTotalComparison ((J T).toPseudofunctor.comp BX)).map
      ((CoGrothendieck.ι (StackOver.ofSlice _ hGX hSX).X.toSchPseudofunctor V).map
        ((cell.hom.as.app ⟨op V⟩).toNatTrans.app z))) ↔
    RestrictedLabelComponentsAt ρ hGY hSY hGX hSX α i e aY aX cell V z :=
  Iff.rfl

/-- Restrict two coherent actions of `T`, given by `BY` and `BX`, and an equivariant map `α` along
`ρ : G ⟶ T`. A cell with the components prescribed by the restricted map at the label `g` has the
components prescribed by `α` at the label `ρ(g)`. -/
theorem cellComponentsAt_of_restricted {G T : Grp (Over S)} (ρ : G ⟶ T)
    {BY BX : LocallyDiscrete (Grothendieck (yonedaGrp.obj T ⋙ forget₂ GrpCat MonCat ⋙
      MonCat.toCat)) ⥤ᵖ Cat.{u, u + 1}}
    (hGY : ∀ U : (Over S)ᵒᵖ, IsGroupoid (((J T).toPseudofunctor.comp BY).obj ⟨U⟩))
    (hSY : ((J T).toPseudofunctor.comp BY).IsStack (Scheme.fppfTopology.over S))
    (hGX : ∀ U : (Over S)ᵒᵖ, IsGroupoid (((J T).toPseudofunctor.comp BX).obj ⟨U⟩))
    (hSX : ((J T).toPseudofunctor.comp BX).IsStack (Scheme.fppfTopology.over S))
    (α : BY ⟶ BX) (i : StackOver.Hom (StackOver.ofSlice _ hGY hSY) (StackOver.ofSlice _ hGX hSX))
    (e : CoGrothendieck.map i.left ⋙ sliceExtensionTotalComparison ((J T).toPseudofunctor.comp BX) ≅
      sliceExtensionTotalComparison ((J T).toPseudofunctor.comp BY) ⋙
        CoGrothendieck.map ((J T).toPseudofunctor.whiskerLeft α))
    (AY : CoherentGroupPresheafAction (yonedaGrp.obj G) ((J T).toPseudofunctor.comp BY))
    (hAY : AY.action = (Lab[ρ]).comp BY)
    (AX : CoherentGroupPresheafAction (yonedaGrp.obj G) ((J T).toPseudofunctor.comp BX))
    (hAX : AX.action = (Lab[ρ]).comp BX)
    (α' : AY.action ⟶ AX.action) (hα : HEq α' ((Lab[ρ]).whiskerLeft α))
    (e' : CoGrothendieck.map i.left ⋙ sliceExtensionTotalComparison ((J T).toPseudofunctor.comp BX) ≅
      sliceExtensionTotalComparison ((J T).toPseudofunctor.comp BY) ⋙ CoGrothendieck.map
        (coherentUnderlyingTrans AY AX α'))
    (he : ∀ z, HEq (e'.hom.app z) (e.hom.app z)) (he' : ∀ z, HEq (e'.inv.app z) (e.inv.app z))
    (cell : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (groupSchemeActionProduct G.X (StackOver.ofSlice _ hGY hSY)).X.toSchPseudofunctor)
        (G := (StackOver.ofSlice _ hGX hSX).X.toSchPseudofunctor))
      ((coherentActionMorphism (X := ⟨_, hGY, hSY⟩) AY).left.vcomp i.left)
      ((groupSchemeActionProductMap G.X i).left.vcomp
        (coherentActionMorphism (X := ⟨_, hGX, hSX⟩) AX).left))
    (h : HasCoherentActionCellComponents (Y := ⟨_, hGY, hSY⟩) (X := ⟨_, hGX, hSX⟩) AY AX α' i e'
      cell) (V : Scheme.{u})
    (z : (groupSchemeActionProduct G.X (StackOver.ofSlice _ hGY hSY)).X.toSchPseudofunctor.obj ⟨op V⟩) :
    RestrictedLabelComponentsAt ρ hGY hSY hGX hSX α i e
      (coherentActionMorphism (X := ⟨_, hGY, hSY⟩) AY).left
      (coherentActionMorphism (X := ⟨_, hGX, hSX⟩) AX).left cell V z :=
  (restrictedLabelComponentsAt_iff ρ hGY hSY hGX hSX α i e _ _ cell V z).mp
    (prescribedComponents_of_restricted (yonedaGrp.map ρ) α hAY hAX AX.restrict α' hα
      (sliceExtensionTotalComparison ((J T).toPseudofunctor.comp BY))
      (sliceExtensionTotalComparison ((J T).toPseudofunctor.comp BX)) (CoGrothendieck.map i.left) e e' he he'
      ((CoGrothendieck.ι (StackOver.ofSlice _ hGY hSY).X.toSchPseudofunctor V).obj
        (((coherentActionMorphism (X := ⟨_, hGY, hSY⟩) AY).left.app ⟨op V⟩).toFunctor.obj z))
      ((CoGrothendieck.ι (StackOver.ofSlice _ hGY hSY).X.toSchPseudofunctor V).obj
        (((groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice _ hGY hSY)).app
          ⟨op V⟩).toFunctor.obj z))
      ((CoGrothendieck.ι (StackOver.ofSlice _ hGX hSX).X.toSchPseudofunctor V).map
        ((cell.hom.as.app ⟨op V⟩).toNatTrans.app z))
      (sliceExtensionActionGroupPoint hGY hSY V z)
      ((HasCoherentActionCellComponents_def (Y := ⟨_, hGY, hSY⟩) (X := ⟨_, hGX, hSX⟩)
        AY AX α' i e' cell).mp h V z))

end HodgeAtoms
