module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.action_cells
public import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_restriction_public.restrictGroupHom
public import HodgeAtoms.Nodes.«def».stack_layer.trivial_coherent_action_restrict_group
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.cells
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.restrict_group.action_cell_projections
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.restrict_group.components
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.restrict_group.labels
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.restrict_group.pasting
import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_cell_components_unique.has_components_iff
import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_morphism.api
import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_restriction_public.restrictGroupHom.api
import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_restriction_public.restrictGroupHom.«def».api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.etale_square_pasting

/-!
# The fixing cell of an action restricted along a homomorphism of groups

Let `ρ : G ⟶ T` be a homomorphism of group schemes and let `T` act coherently on `X`. The action map
of the restricted action of `G` is the action map of `T` after `ρ × 1`. For an equivariant map from a
stack with trivial action, the fixing cell of the restricted equivariant map is the fixing cell of the
original one restricted along `ρ × 1`.
-/

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Pseudofunctor
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2
local notation "BaseAct(" T "," F ")" => trivialCoherentAction (yonedaGrp.obj T) (F).val
local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b
local notation "eqc" => @eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _

variable {S : Scheme.{u}}

/-- An equivariant map from a stack with trivial action, restricted along a homomorphism of groups,
is an equivariant map from the stack with trivial action of the source group. -/
noncomputable abbrev restrictTrivialEquivariant {G T : Grp (Over S)} (ρ : G ⟶ T)
    (F X : FppfSliceStack S) (A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val)
    (α : (BaseAct(T,F)).action ⟶ A.action) :
    (BaseAct(G,F)).action ⟶ (A.restrictGroup (yonedaGrp.map ρ)).action :=
  eqToHom (congrArg (·.action)
      (trivialCoherentAction_restrictGroup (yonedaGrp.map ρ) F.val)).symm ≫
    CoherentGroupPresheafAction.restrictGroupHom (A := BaseAct(T,F)) (yonedaGrp.map ρ) α

/-- Casting a morphism along an equality of its domain pseudofunctor is heterogeneously
equal to the morphism. -/
private theorem heq_tri_domain {P Q R : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (h : P = Q) (x : P ⟶ R) :
    HEq (show Q ⟶ R from h ▸ x) x := by
  subst h
  exact HEq.rfl

/-- Casting a morphism along an equality of its codomain pseudofunctor is heterogeneously
equal to the morphism. -/
private theorem heq_tri_codomain {P R S : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (h : R = S) (x : P ⟶ R) :
    HEq (show P ⟶ S from h ▸ x) x := by
  subst h
  exact HEq.rfl

/-- The strong-transformation associator is the bicategory associator. -/
private theorem strongTrans_associator_eq {F G H I : SchPseudofunctor.{u}}
    (f : F ⟶ G) (g : G ⟶ H) (h : H ⟶ I) :
    Pseudofunctor.StrongTrans.associator f g h = Bicategory.associator f g h := rfl

/-- Precomposing a strong transformation with an identity transport is heterogeneously
equal to it. -/
private theorem heq_eqToHom_vcomp {B : Type*} [Bicategory B]
    {P P' Q : Pseudofunctor B Cat.{u, u + 1}} (h : P = P') (θ : P' ⟶ Q) :
    HEq (eqToHom h ≫ θ) θ := by
  subst h
  simp only [eqToHom_refl]
  apply heq_of_eq
  have happ : ∀ x, ((𝟙 P) ≫ θ).app x = θ.app x := fun x => by
    simp only [Pseudofunctor.StrongTrans.comp_app,
      Pseudofunctor.StrongTrans.categoryStruct_id_app]
    rfl
  have hnat : ∀ {a b} (u : a ⟶ b), HEq (((𝟙 P) ≫ θ).naturality u) (θ.naturality u) := by
    intro a b u
    apply heq_of_eq
    apply Iso.ext
    apply Cat.Hom₂.ext
    ext z
    simp
    exact (congrArg (· ≫ _) (CategoryTheory.Functor.map_id _ _)).trans (Category.id_comp _)
  cases h1 : ((𝟙 P) ≫ θ) with
  | mk app₁ nat₁ nn₁ ni₁ nc₁ =>
  rw [h1] at happ hnat
  cases θ with | mk app nat nn ni nc =>
  have happ' : app₁ = app := funext happ
  subst happ'
  congr 1
  funext a b u
  exact eq_of_heq (hnat u)

/-- Whiskering the restricted equivariant map by the source single-object section is
heterogeneously equal to whiskering its un-restricted form. -/
private theorem heq_whiskerLeft_restrictTrivialEquivariant {G T : Grp (Over S)} (ρ : G ⟶ T)
    (F X : FppfSliceStack S) (A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val)
    (α : (BaseAct(T,F)).action ⟶ A.action) :
    HEq ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft
        (restrictTrivialEquivariant ρ F X A α))
      ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft
        (CoherentGroupPresheafAction.restrictGroupHom (yonedaGrp.map ρ) α)) := by
  congr 1
  · exact (congrArg (·.action)
      (trivialCoherentAction_restrictGroup (yonedaGrp.map ρ) F.val)).symm
  · have hF : (BaseAct(G,F)).action = ((BaseAct(T,F)).restrictGroup (yonedaGrp.map ρ)).action :=
      (congrArg (·.action) (trivialCoherentAction_restrictGroup (yonedaGrp.map ρ) F.val)).symm
    have hα' : restrictTrivialEquivariant ρ F X A α =
        eqToHom (congrArg (·.action) (trivialCoherentAction_restrictGroup (yonedaGrp.map ρ) F.val)).symm ≫
          CoherentGroupPresheafAction.restrictGroupHom (yonedaGrp.map ρ) α := rfl
    rw [hα']
    exact heq_eqToHom_vcomp hF _

/-- The two casts of the whiskering of a restricted equivariant map agree. -/
private theorem restrictTrivialEquivariant_cast_eq {G T : Grp (Over S)} (ρ : G ⟶ T)
    (F X : FppfSliceStack S) (A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val)
    (α : (BaseAct(T,F)).action ⟶ A.action) :
    (show F.val ⟶ X.val from (BaseAct(G,F)).restrict ▸ (A.restrictGroup (yonedaGrp.map ρ)).restrict ▸
      (yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft
        (restrictTrivialEquivariant ρ F X A α)) =
    (show F.val ⟶ X.val from (BaseAct(T,F)).restrict ▸ A.restrict ▸
      (yonedaGrp.obj T).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft α) := by
  apply eq_of_heq
  exact (heq_tri_domain _ _).trans ((heq_tri_codomain _ _).trans
    ((heq_whiskerLeft_restrictTrivialEquivariant ρ F X A α).trans
      ((CoherentGroupPresheafAction.restrictGroupHom_singleObjSection_heq_of_heq
        (yonedaGrp.map ρ) α rfl HEq.rfl).trans
        ((heq_tri_codomain _ _).symm.trans (heq_tri_domain _ _).symm))))

/-- The cell comparing `(ρ × 1) ≫ (1 × i)` with `(1 × i) ≫ (ρ × 1)`, with its projection
equation. -/
private theorem exists_changeGroupCell {G T : Grp (Over S)} (ρ : G ⟶ T)
    (F X : FppfSliceStack S) (i : StackOver.Hom (OnBase F) (OnBase X)) :
    ∃ c : Cell((groupSchemeActionProduct G.X (OnBase F)).X,
        (groupSchemeActionProduct T.X (OnBase X)).X;
        (groupSchemeActionProductChangeGroup ρ.hom.hom (OnBase F)).vcomp
          (groupSchemeActionProductMap T.X i).left,
        (groupSchemeActionProductMap G.X i).left.vcomp
          (groupSchemeActionProductChangeGroup ρ.hom.hom (OnBase X))),
      (eqc (groupSchemeActionProductMap_projections G.X i).2.symm ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
            (groupSchemeActionProductMap G.X i).left
            (eqc (groupSchemeActionProductChangeGroup_snd ρ.hom.hom (OnBase X)).symm) =
        changeGroupProjectionCell ρ.hom.hom F X i ≪≫
          Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) c
            (groupSchemeActionProjectionPseudofunctor T.X (OnBase X)) ≪≫
            Pseudofunctor.StrongTrans.associator (groupSchemeActionProductMap G.X i).left
              (groupSchemeActionProductChangeGroup ρ.hom.hom (OnBase X))
              (groupSchemeActionProjectionPseudofunctor T.X (OnBase X))) := by
  have hs : (groupSchemeActionProductMap T.X i).left.vcomp
        (groupSchemeActionProjectionPseudofunctor T.X (OnBase X)) =
      (groupSchemeActionProjectionPseudofunctor T.X (OnBase F)).vcomp i.left :=
    (groupSchemeActionProductMap_projections T.X i).2
  have hf : ((groupSchemeActionProductChangeGroup ρ.hom.hom (OnBase F)).vcomp
        (groupSchemeActionProductMap T.X i).left).vcomp
        (actFst (G := T.X) (OnBase X).toBase) =
      ((groupSchemeActionProductMap G.X i).left.vcomp
        (groupSchemeActionProductChangeGroup ρ.hom.hom (OnBase X))).vcomp
        (actFst (G := T.X) (OnBase X).toBase) := by
    have e1 : ((groupSchemeActionProductChangeGroup ρ.hom.hom (OnBase F)).vcomp
          (groupSchemeActionProductMap T.X i).left).vcomp
          (actFst (G := T.X) (OnBase X).toBase) =
        (actFst (G := G.X) (OnBase F).toBase).vcomp (schemeStackMap ρ.hom.hom.left) :=
      (Category.assoc (obj := StackInGroupoids.{u}) _ _ _).trans
        ((congrArg (fun k => (groupSchemeActionProductChangeGroup ρ.hom.hom (OnBase F)).vcomp k)
          (groupSchemeActionProductMap_projections T.X i).1).trans
          (groupSchemeActionProductChangeGroup_fst ρ.hom.hom (OnBase F)))
    have e2 : ((groupSchemeActionProductMap G.X i).left.vcomp
          (groupSchemeActionProductChangeGroup ρ.hom.hom (OnBase X))).vcomp
          (actFst (G := T.X) (OnBase X).toBase) =
        (actFst (G := G.X) (OnBase F).toBase).vcomp (schemeStackMap ρ.hom.hom.left) :=
      (Category.assoc (obj := StackInGroupoids.{u}) _ _ _).trans
        ((congrArg (fun k => (groupSchemeActionProductMap G.X i).left.vcomp k)
          (groupSchemeActionProductChangeGroup_fst ρ.hom.hom (OnBase X))).trans
          ((Category.assoc (obj := StackInGroupoids.{u}) _ _ _).symm.trans
            (congrArg (fun k => k.vcomp (schemeStackMap ρ.hom.hom.left))
              (groupSchemeActionProductMap_projections G.X i).1)))
    exact e1.trans e2.symm
  obtain ⟨c, hc⟩ := exists_cell_to_actionProduct hs hf
    (eqc (congrArg (fun k => k.vcomp i.left)
        (groupSchemeActionProductChangeGroup_snd ρ.hom.hom (OnBase F))) ≪≫
      eqc (groupSchemeActionProductMap_projections G.X i).2.symm ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (groupSchemeActionProductMap G.X i).left
        (eqc (groupSchemeActionProductChangeGroup_snd ρ.hom.hom (OnBase X)).symm))
  refine ⟨c, ?_⟩
  have hcast : changeGroupProjectionCell ρ.hom.hom F X i ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) c
          (groupSchemeActionProjectionPseudofunctor T.X (OnBase X)) ≪≫
        Pseudofunctor.StrongTrans.associator (groupSchemeActionProductMap G.X i).left
          (groupSchemeActionProductChangeGroup ρ.hom.hom (OnBase X))
          (groupSchemeActionProjectionPseudofunctor T.X (OnBase X)) =
      eqc (congrArg (fun k => k.vcomp i.left)
          (groupSchemeActionProductChangeGroup_snd ρ.hom.hom (OnBase F)).symm) ≪≫
        pasteSquareCells (eqc hs.symm) c := by
    unfold changeGroupProjectionCell pasteSquareCells restrictCell
    simp only [Iso.trans_assoc, strongTrans_associator_eq]
  refine Eq.trans ?_ hcast.symm
  refine Eq.trans ?_ (congrArg (fun t => eqc (congrArg (fun k => k.vcomp i.left)
    (groupSchemeActionProductChangeGroup_snd ρ.hom.hom (OnBase F)).symm) ≪≫ t) hc).symm
  rw [← Iso.trans_assoc, eqToIso_trans]
  simp

/-- A comparison with a map of total categories is one with every equal map. -/
private theorem exists_comparison_of_eq {Y X : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    {E : Type*} [Category* E] {A : E ⥤ X.CoGrothendieck} {P : E ⥤ Y.CoGrothendieck} {m m' : Y ⟶ X}
    (h : m = m') (e : A ≅ P ⋙ CoGrothendieck.map m)
    (vertical : ∀ z, (CoGrothendieck.forget X).IsHomLift (𝟙 (P.obj z).base) (e.hom.app z)) :
    ∃ e' : A ≅ P ⋙ CoGrothendieck.map m',
      (∀ z, (CoGrothendieck.forget X).IsHomLift (𝟙 (P.obj z).base) (e'.hom.app z)) ∧
      (∀ z, HEq (e'.hom.app z) (e.hom.app z)) ∧ ∀ z, HEq (e'.inv.app z) (e.inv.app z) := by
  subst h
  exact ⟨e, vertical, fun _ => HEq.rfl, fun _ => HEq.rfl⟩

local notation "J" T:max => (yonedaGrp.obj T).singleObjSection.toFunctor
local notation "Lab[" ρ "]" =>
  (Grothendieck.map (Functor.whiskerRight (yonedaGrp.map ρ)
    (forget₂ GrpCat MonCat ⋙ MonCat.toCat))).toPseudofunctor

section

attribute [local irreducible] HodgeAtoms.Nodes.«def».stack_layer.slice_extension.sliceExtension

/-- The comparison of the action maps, for actions given by pseudofunctors with labels in `T` and unit
cells of the source. -/
private theorem exists_restrictGroup_actionCell_of_unitCells {G T : Grp (Over S)} (ρ : G ⟶ T)
    {B A : LocallyDiscrete (Grothendieck (yonedaGrp.obj T ⋙ forget₂ GrpCat MonCat ⋙
      MonCat.toCat)) ⥤ᵖ Cat.{u, u + 1}}
    (hGF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (((J T).toPseudofunctor.comp B).obj ⟨U⟩))
    (hSF : ((J T).toPseudofunctor.comp B).IsStack (Scheme.fppfTopology.over S))
    (hGX : ∀ U : (Over S)ᵒᵖ, IsGroupoid (((J T).toPseudofunctor.comp A).obj ⟨U⟩))
    (hSX : ((J T).toPseudofunctor.comp A).IsStack (Scheme.fppfTopology.over S))
    {K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}} (hK : B = (Grothendieck.forget
      (yonedaGrp.obj T ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)).toPseudofunctor.comp K)
    (α : B ⟶ A)
    (i : StackOver.Hom (StackOver.ofSlice _ hGF hSF) (StackOver.ofSlice _ hGX hSX))
    (e : CoGrothendieck.map i.left ⋙ sliceExtensionTotalComparison ((J T).toPseudofunctor.comp A) ≅
      sliceExtensionTotalComparison ((J T).toPseudofunctor.comp B) ⋙ CoGrothendieck.map
        ((J T).toPseudofunctor.whiskerLeft α))
    (vertical : ∀ z, (CoGrothendieck.forget ((J T).toPseudofunctor.comp A)).IsHomLift
      (𝟙 ((sliceExtensionTotalComparison ((J T).toPseudofunctor.comp B)).obj z).base) (e.hom.app z))
    (B' : CoherentGroupPresheafAction (yonedaGrp.obj G) ((J T).toPseudofunctor.comp B))
      (hB' : B'.action = (Lab[ρ]).comp B)
    (A' : CoherentGroupPresheafAction (yonedaGrp.obj G) ((J T).toPseudofunctor.comp A))
      (hA' : A'.action = (Lab[ρ]).comp A)
    (α' : B'.action ⟶ A'.action) (hα : HEq α' ((Lab[ρ]).whiskerLeft α))
    (e' : CoGrothendieck.map i.left ⋙ sliceExtensionTotalComparison ((J T).toPseudofunctor.comp A) ≅
      sliceExtensionTotalComparison ((J T).toPseudofunctor.comp B) ⋙ CoGrothendieck.map
        (show ((J T).toPseudofunctor.comp B) ⟶ ((J T).toPseudofunctor.comp A)
          from B'.restrict ▸ A'.restrict ▸ (J G).toPseudofunctor.whiskerLeft α'))
    (he : ∀ z, HEq (e'.hom.app z) (e.hom.app z)) (he' : ∀ z, HEq (e'.inv.app z) (e.inv.app z))
    (cT : Cell((groupSchemeActionProduct T.X (StackOver.ofSlice _ hGF hSF)).X,
      (StackOver.ofSlice _ hGF hSF).X;
      groupSchemeActionProjectionPseudofunctor T.X (StackOver.ofSlice _ hGF hSF),
      (coherentActionMorphism (X := ⟨_, hGF, hSF⟩) (G := T) ⟨B, rfl⟩).left))
    (hcT : IsUnitCell (B := B) cT)
    (cellT : Cell((groupSchemeActionProduct T.X (StackOver.ofSlice _ hGF hSF)).X,
      (StackOver.ofSlice _ hGX hSX).X;
      (coherentActionMorphism (X := ⟨_, hGF, hSF⟩) (G := T) ⟨B, rfl⟩).left.vcomp i.left,
      (groupSchemeActionProductMap T.X i).left.vcomp
        (coherentActionMorphism (X := ⟨_, hGX, hSX⟩) (G := T) ⟨A, rfl⟩).left))
    (hcellT : HasCoherentActionCellComponents (Y := ⟨_, hGF, hSF⟩) (X := ⟨_, hGX, hSX⟩)
      (G := T) ⟨B, rfl⟩ ⟨A, rfl⟩ α i e
      cellT)
    (cG : Cell((groupSchemeActionProduct G.X (StackOver.ofSlice _ hGF hSF)).X,
      (StackOver.ofSlice _ hGF hSF).X;
      groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice _ hGF hSF),
      (coherentActionMorphism (X := ⟨_, hGF, hSF⟩) B').left))
    (hcG : IsUnitCell (B := B) cG)
    (cellG : Cell((groupSchemeActionProduct G.X (StackOver.ofSlice _ hGF hSF)).X,
      (StackOver.ofSlice _ hGX hSX).X;
      (coherentActionMorphism (X := ⟨_, hGF, hSF⟩) B').left.vcomp i.left,
      (groupSchemeActionProductMap G.X i).left.vcomp
        (coherentActionMorphism (X := ⟨_, hGX, hSX⟩) A').left))
    (hcellG : HasCoherentActionCellComponents (Y := ⟨_, hGF, hSF⟩)
      (X := ⟨_, hGX, hSX⟩) B' A' α' i e'
      cellG)
    (c : Cell((groupSchemeActionProduct G.X (StackOver.ofSlice _ hGF hSF)).X,
      (groupSchemeActionProduct T.X (StackOver.ofSlice _ hGX hSX)).X;
      (groupSchemeActionProductChangeGroup ρ.hom.hom (StackOver.ofSlice _ hGF hSF)).vcomp
        (groupSchemeActionProductMap T.X i).left,
      (groupSchemeActionProductMap G.X i).left.vcomp
        (groupSchemeActionProductChangeGroup ρ.hom.hom (StackOver.ofSlice _ hGX hSX))))
    (hc : eqc (groupSchemeActionProductMap_projections G.X i).2.symm ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
          (groupSchemeActionProductMap G.X i).left
          (eqc (groupSchemeActionProductChangeGroup_snd ρ.hom.hom
            (StackOver.ofSlice _ hGX hSX)).symm) =
      changeGroupProjectionCell ρ.hom.hom ⟨_, hGF, hSF⟩ ⟨_, hGX, hSX⟩ i ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) c
          (groupSchemeActionProjectionPseudofunctor T.X (StackOver.ofSlice _ hGX hSX)) ≪≫
          Pseudofunctor.StrongTrans.associator (groupSchemeActionProductMap G.X i).left
            (groupSchemeActionProductChangeGroup ρ.hom.hom (StackOver.ofSlice _ hGX hSX))
            (groupSchemeActionProjectionPseudofunctor T.X (StackOver.ofSlice _ hGX hSX))) :
    ∃ w : Cell((groupSchemeActionProduct G.X (StackOver.ofSlice _ hGX hSX)).X,
        (StackOver.ofSlice _ hGX hSX).X; (coherentActionMorphism (X := ⟨_, hGX, hSX⟩) A').left,
        (groupSchemeActionProductChangeGroup ρ.hom.hom (StackOver.ofSlice _ hGX hSX)).vcomp
          (coherentActionMorphism (X := ⟨_, hGX, hSX⟩) (G := T) ⟨A, rfl⟩).left),
      (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) cG i.left ≪≫ cellG) ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
            (groupSchemeActionProductMap G.X i).left w =
        (eqc (congrArg (fun k => k.vcomp i.left) (groupSchemeActionProductChangeGroup_snd ρ.hom.hom
              (StackOver.ofSlice _ hGF hSF)).symm) ≪≫
            restrictCell (𝔇 := LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
              (groupSchemeActionProductChangeGroup ρ.hom.hom (StackOver.ofSlice _ hGF hSF))
              (groupSchemeActionProductMap T.X i).left
              (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) cT i.left ≪≫ cellT)) ≪≫
          Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) c
            (coherentActionMorphism (X := ⟨_, hGX, hSX⟩) (G := T) ⟨A, rfl⟩).left ≪≫
            Pseudofunctor.StrongTrans.associator (groupSchemeActionProductMap G.X i).left
              (groupSchemeActionProductChangeGroup ρ.hom.hom (StackOver.ofSlice _ hGX hSX))
              (coherentActionMorphism (X := ⟨_, hGX, hSX⟩) (G := T) ⟨A, rfl⟩).left := by
  have u1 := coherentActionMorphism_left (X := ⟨_, hGF, hSF⟩) B'
  have u2 := coherentActionMorphism_left (X := ⟨_, hGX, hSX⟩) A'
  have u3 := coherentActionMorphism_left (X := ⟨_, hGF, hSF⟩) (G := T) ⟨B, rfl⟩
  have u4 := coherentActionMorphism_left (X := ⟨_, hGX, hSX⟩) (G := T) ⟨A, rfl⟩
  have h1 := cellComponentsAt_of_restricted ρ hGF hSF hGX hSX α i e B' hB' A' hA' α' hα e' he he'
    cellG hcellG
  have h2 := (hasCoherentActionCellComponents_iff hGF hSF hGX hSX α i e cellT).mp hcellT
  exact exists_restrictGroup_actionCell_of_projections ρ hGF hSF hGX hSX hK α i e vertical B' hB'
    A' hA' u1 u2 u3 u4 (groupSchemeActionProductMap_projections G.X i).2.symm
    (groupSchemeActionProductMap_projections T.X i).2.symm
    (groupSchemeActionProductChangeGroup_snd ρ.hom.hom (StackOver.ofSlice _ hGF hSF)).symm
    (groupSchemeActionProductChangeGroup_snd ρ.hom.hom (StackOver.ofSlice _ hGX hSX)).symm
    cG hcG cT hcT cellG h1 cellT h2 c hc

end

/-- The comparison of the action maps, for stacks given by their underlying pseudofunctors. -/
private theorem exists_restrictGroup_actionCell_of_restrict {G T : Grp (Over S)} (ρ : G ⟶ T)
    {F X : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hGF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩)) (hSF : F.IsStack (Scheme.fppfTopology.over S))
    (hGX : ∀ U : (Over S)ᵒᵖ, IsGroupoid (X.obj ⟨U⟩)) (hSX : X.IsStack (Scheme.fppfTopology.over S))
    (B : CoherentGroupPresheafAction (yonedaGrp.obj T) F)
    {K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}} (hK : B.action = (Grothendieck.forget
      (yonedaGrp.obj T ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat)).toPseudofunctor.comp K)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj T) X) (α : B.action ⟶ A.action)
    (i : StackOver.Hom (StackOver.ofSlice F hGF hSF) (StackOver.ofSlice X hGX hSX))
    (e : CoGrothendieck.map i.left ⋙ sliceExtensionTotalComparison X ≅
      sliceExtensionTotalComparison F ⋙ CoGrothendieck.map
        (show F ⟶ X from B.restrict ▸ A.restrict ▸ (J T).toPseudofunctor.whiskerLeft α))
    (vertical : ∀ z, (CoGrothendieck.forget X).IsHomLift
      (𝟙 ((sliceExtensionTotalComparison F).obj z).base) (e.hom.app z))
    (B' : CoherentGroupPresheafAction (yonedaGrp.obj G) F) (hB' : B'.action = (Lab[ρ]).comp B.action)
    (A' : CoherentGroupPresheafAction (yonedaGrp.obj G) X) (hA' : A'.action = (Lab[ρ]).comp A.action)
    (α' : B'.action ⟶ A'.action) (hα : HEq α' ((Lab[ρ]).whiskerLeft α))
    (e' : CoGrothendieck.map i.left ⋙ sliceExtensionTotalComparison X ≅
      sliceExtensionTotalComparison F ⋙ CoGrothendieck.map
        (show F ⟶ X from B'.restrict ▸ A'.restrict ▸ (J G).toPseudofunctor.whiskerLeft α'))
    (he : ∀ z, HEq (e'.hom.app z) (e.hom.app z)) (he' : ∀ z, HEq (e'.inv.app z) (e.inv.app z))
    (cT : Cell((groupSchemeActionProduct T.X (StackOver.ofSlice F hGF hSF)).X,
      (StackOver.ofSlice F hGF hSF).X;
      groupSchemeActionProjectionPseudofunctor T.X (StackOver.ofSlice F hGF hSF),
      (coherentActionMorphism (X := ⟨F, hGF, hSF⟩) B).left))
    (hcT : ∀ (V : Scheme.{u}) (z : (groupSchemeActionProduct T.X
        (StackOver.ofSlice F hGF hSF)).X.toSchPseudofunctor.obj ⟨op V⟩),
      HEq ((sliceExtensionTotalComparison F).map
          ((CoGrothendieck.ι (StackOver.ofSlice F hGF hSF).X.toSchPseudofunctor V).map
            ((cT.hom.as.app ⟨op V⟩).toNatTrans.app z)))
        ((CoGrothendieck.ι F z.snd.1.base).map
          ((F.mapId ⟨op z.snd.1.base⟩).inv.toNatTrans.app z.snd.1.fiber)))
    (cellT : Cell((groupSchemeActionProduct T.X (StackOver.ofSlice F hGF hSF)).X,
      (StackOver.ofSlice X hGX hSX).X;
      (coherentActionMorphism (X := ⟨F, hGF, hSF⟩) B).left.vcomp i.left,
      (groupSchemeActionProductMap T.X i).left.vcomp
        (coherentActionMorphism (X := ⟨X, hGX, hSX⟩) A).left))
    (hcellT : HasCoherentActionCellComponents (Y := ⟨F, hGF, hSF⟩) (X := ⟨X, hGX, hSX⟩) B A α i e
      cellT)
    (cG : Cell((groupSchemeActionProduct G.X (StackOver.ofSlice F hGF hSF)).X,
      (StackOver.ofSlice F hGF hSF).X;
      groupSchemeActionProjectionPseudofunctor G.X (StackOver.ofSlice F hGF hSF),
      (coherentActionMorphism (X := ⟨F, hGF, hSF⟩) B').left))
    (hcG : ∀ (V : Scheme.{u}) (z : (groupSchemeActionProduct G.X
        (StackOver.ofSlice F hGF hSF)).X.toSchPseudofunctor.obj ⟨op V⟩),
      HEq ((sliceExtensionTotalComparison F).map
          ((CoGrothendieck.ι (StackOver.ofSlice F hGF hSF).X.toSchPseudofunctor V).map
            ((cG.hom.as.app ⟨op V⟩).toNatTrans.app z)))
        ((CoGrothendieck.ι F z.snd.1.base).map
          ((F.mapId ⟨op z.snd.1.base⟩).inv.toNatTrans.app z.snd.1.fiber)))
    (cellG : Cell((groupSchemeActionProduct G.X (StackOver.ofSlice F hGF hSF)).X,
      (StackOver.ofSlice X hGX hSX).X;
      (coherentActionMorphism (X := ⟨F, hGF, hSF⟩) B').left.vcomp i.left,
      (groupSchemeActionProductMap G.X i).left.vcomp
        (coherentActionMorphism (X := ⟨X, hGX, hSX⟩) A').left))
    (hcellG : HasCoherentActionCellComponents (Y := ⟨F, hGF, hSF⟩) (X := ⟨X, hGX, hSX⟩) B' A' α' i e'
      cellG)
    (c : Cell((groupSchemeActionProduct G.X (StackOver.ofSlice F hGF hSF)).X,
      (groupSchemeActionProduct T.X (StackOver.ofSlice X hGX hSX)).X;
      (groupSchemeActionProductChangeGroup ρ.hom.hom (StackOver.ofSlice F hGF hSF)).vcomp
        (groupSchemeActionProductMap T.X i).left,
      (groupSchemeActionProductMap G.X i).left.vcomp
        (groupSchemeActionProductChangeGroup ρ.hom.hom (StackOver.ofSlice X hGX hSX))))
    (hc : eqc (groupSchemeActionProductMap_projections G.X i).2.symm ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (groupSchemeActionProductMap G.X i).left
          (eqc (groupSchemeActionProductChangeGroup_snd ρ.hom.hom
            (StackOver.ofSlice X hGX hSX)).symm) =
      changeGroupProjectionCell ρ.hom.hom ⟨F, hGF, hSF⟩ ⟨X, hGX, hSX⟩ i ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) c
          (groupSchemeActionProjectionPseudofunctor T.X (StackOver.ofSlice X hGX hSX)) ≪≫
          Pseudofunctor.StrongTrans.associator (groupSchemeActionProductMap G.X i).left
            (groupSchemeActionProductChangeGroup ρ.hom.hom (StackOver.ofSlice X hGX hSX))
            (groupSchemeActionProjectionPseudofunctor T.X (StackOver.ofSlice X hGX hSX))) :
    ∃ w : Cell((groupSchemeActionProduct G.X (StackOver.ofSlice X hGX hSX)).X,
        (StackOver.ofSlice X hGX hSX).X; (coherentActionMorphism (X := ⟨X, hGX, hSX⟩) A').left,
        (groupSchemeActionProductChangeGroup ρ.hom.hom (StackOver.ofSlice X hGX hSX)).vcomp
          (coherentActionMorphism (X := ⟨X, hGX, hSX⟩) A).left),
      (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) cG i.left ≪≫ cellG) ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u})
            (groupSchemeActionProductMap G.X i).left w =
        (eqc (congrArg (fun k => k.vcomp i.left) (groupSchemeActionProductChangeGroup_snd ρ.hom.hom
              (StackOver.ofSlice F hGF hSF)).symm) ≪≫
            restrictCell (𝔇 := LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
              (groupSchemeActionProductChangeGroup ρ.hom.hom (StackOver.ofSlice F hGF hSF))
              (groupSchemeActionProductMap T.X i).left
              (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) cT i.left ≪≫ cellT)) ≪≫
          Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) c
            (coherentActionMorphism (X := ⟨X, hGX, hSX⟩) A).left ≪≫
            Pseudofunctor.StrongTrans.associator (groupSchemeActionProductMap G.X i).left
              (groupSchemeActionProductChangeGroup ρ.hom.hom (StackOver.ofSlice X hGX hSX))
              (coherentActionMorphism (X := ⟨X, hGX, hSX⟩) A).left := by
  obtain ⟨B, hB⟩ := B
  subst hB
  obtain ⟨A, hA⟩ := A
  subst hA
  exact exists_restrictGroup_actionCell_of_unitCells ρ hGF hSF hGX hSX hK α i e vertical B' hB'
    A' hA' α' hα e' he he' cT hcT cellT hcellT cG hcG cellG hcellG c hc

/-- The restricted equivariant map is heterogeneously equal to the whiskering of the original map
along the change of labels. -/
private theorem heq_restrictTrivialEquivariant {G T : Grp (Over S)} (ρ : G ⟶ T)
    (F X : FppfSliceStack S) (A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val)
    (α : (BaseAct(T,F)).action ⟶ A.action) :
    HEq (restrictTrivialEquivariant ρ F X A α) ((Lab[ρ]).whiskerLeft α) := by
  have hF : (BaseAct(G,F)).action = ((BaseAct(T,F)).restrictGroup (yonedaGrp.map ρ)).action :=
    (congrArg (·.action) (trivialCoherentAction_restrictGroup (yonedaGrp.map ρ) F.val)).symm
  have h1 : restrictTrivialEquivariant ρ F X A α = eqToHom hF ≫
      CoherentGroupPresheafAction.restrictGroupHom (yonedaGrp.map ρ) α := rfl
  have h2 := CoherentGroupPresheafAction.restrictGroupHom_eq_whiskerLeft (yonedaGrp.map ρ)
    (A := BaseAct(T,F)) α
  have h3 := heq_eqToHom_vcomp hF
    (CoherentGroupPresheafAction.restrictGroupHom (A := BaseAct(T,F)) (yonedaGrp.map ρ) α)
  rw [h1]
  exact h3.trans (heq_of_eq h2)

/-- Let `α` be an equivariant map from `F` with trivial action to `X`, and let `i` be a map of stacks
compared with it. Restrict the action and `α` along `ρ : G ⟶ T`. Then there are a comparison of `i`
with the restricted map, a cell `c` from `(ρ × 1) ≫ (1 × i)` to `(1 × i) ≫ (ρ × 1)` and a cell `w`
from the action map of the restricted action to `ρ × 1` followed by the action map of `A`, such that
the cells of the squares of projections and of actions for `G`, followed by the equality of
projections and by `w`, are those for `T` along `ρ`, followed by `c`. -/
theorem exists_restrictGroup_cells {G T : Grp (Over S)} (ρ : G ⟶ T)
    (F X : FppfSliceStack S) (A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val)
    (α : (BaseAct(T,F)).action ⟶ A.action) (i : StackOver.Hom (OnBase F) (OnBase X))
    (e : CoGrothendieck.map i.left ⋙ sliceExtensionTotalComparison X.val ≅
      sliceExtensionTotalComparison F.val ⋙ CoGrothendieck.map
        (show F.val ⟶ X.val from (BaseAct(T,F)).restrict ▸ A.restrict ▸
          (yonedaGrp.obj T).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft α))
    (vertical : ∀ z, (CoGrothendieck.forget X.val).IsHomLift
      (𝟙 ((sliceExtensionTotalComparison F.val).obj z).base) (e.hom.app z)) :
    let A' := A.restrictGroup (yonedaGrp.map ρ)
    let α' := restrictTrivialEquivariant ρ F X A α
    let j := (groupSchemeActionProductMap G.X i).left
    let q := groupSchemeActionProductChangeGroup ρ.hom.hom (OnBase X)
    let pr := groupSchemeActionProjectionPseudofunctor T.X (OnBase X)
    let aT := (coherentActionMorphism A).left
    ∃ (e' : CoGrothendieck.map i.left ⋙ sliceExtensionTotalComparison X.val ≅
        sliceExtensionTotalComparison F.val ⋙ CoGrothendieck.map
          (show F.val ⟶ X.val from (BaseAct(G,F)).restrict ▸ A'.restrict ▸
            (yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft α'))
      (vertical' : ∀ z, (CoGrothendieck.forget X.val).IsHomLift
        (𝟙 ((sliceExtensionTotalComparison F.val).obj z).base) (e'.hom.app z))
      (c : Cell((groupSchemeActionProduct G.X (OnBase F)).X,
        (groupSchemeActionProduct T.X (OnBase X)).X;
        (groupSchemeActionProductChangeGroup ρ.hom.hom (OnBase F)).vcomp
          (groupSchemeActionProductMap T.X i).left, j.vcomp q))
      (w : Cell((groupSchemeActionProduct G.X (OnBase X)).X, (OnBase X).X;
        (coherentActionMorphism A').left, q.vcomp aT)),
      (eqc (groupSchemeActionProductMap_projections G.X i).2.symm ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) j
            (eqc (groupSchemeActionProductChangeGroup_snd ρ.hom.hom (OnBase X)).symm) =
        changeGroupProjectionCell ρ.hom.hom F X i ≪≫
          Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) c pr ≪≫
            Pseudofunctor.StrongTrans.associator j q pr) ∧
      ∀ {aS : StackInGroupoids.Hom (groupSchemeActionProduct T.X (OnBase X)).X (OnBase X).X}
        (θ : Cell((groupSchemeActionProduct T.X (OnBase X)).X, (OnBase X).X; aT, aS)),
        (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) (trivialCoherentActionUnitCell G F)
              i.left ≪≫
            coherentActionMorphismCell (BaseAct(G,F)) A' α' i e' vertical') ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) j
            (w ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) q θ) =
        (eqc (congrArg (fun k => k.vcomp i.left)
              (groupSchemeActionProductChangeGroup_snd ρ.hom.hom (OnBase F)).symm) ≪≫
          restrictCellThen (𝔇 := LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
            (groupSchemeActionProductChangeGroup ρ.hom.hom (OnBase F))
            (groupSchemeActionProductMap T.X i).left
            (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
                (trivialCoherentActionUnitCell T F) i.left ≪≫
              coherentActionMorphismCell (BaseAct(T,F)) A α i e vertical) θ) ≪≫
          Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) c aS ≪≫
            Pseudofunctor.StrongTrans.associator j q aS := by
  intro A' α' j q pr aT
  obtain ⟨e', vertical', he, he'⟩ := exists_comparison_of_eq
    (restrictTrivialEquivariant_cast_eq ρ F X A α).symm e vertical
  obtain ⟨c, hc⟩ := exists_changeGroupCell ρ F X i
  have hα : HEq α' ((Lab[ρ]).whiskerLeft α) := heq_restrictTrivialEquivariant ρ F X A α
  obtain ⟨w, hw⟩ := exists_restrictGroup_actionCell_of_restrict ρ F.property.1 F.property.2
    X.property.1 X.property.2 (BaseAct(T,F)) (K := F.val) rfl A α i e vertical (BaseAct(G,F))
    (congrArg (·.action) (trivialCoherentAction_restrictGroup (yonedaGrp.map ρ) F.val)).symm A' rfl
    α' hα e' he he' (trivialCoherentActionUnitCell T F) (trivialCoherentActionUnitCell_spec T F)
    (coherentActionMorphismCell (BaseAct(T,F)) A α i e vertical)
    (coherentActionMorphismCell_components (BaseAct(T,F)) A α i e vertical)
    (trivialCoherentActionUnitCell G F) (trivialCoherentActionUnitCell_spec G F)
    (coherentActionMorphismCell (BaseAct(G,F)) A' α' i e' vertical')
    (coherentActionMorphismCell_components (BaseAct(G,F)) A' α' i e' vertical') c hc
  exact ⟨e', vertical', c, w, hc, fun θ => restrictCellThen_of_restrictCell
    (𝔇 := LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1}) _ _ w c _ hw θ⟩

end HodgeAtoms
