module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Scheme
public import HodgeAtoms.Nodes.Concepts.dm_action_realizes_coherent_action
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.DmStackGroupAction
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_diagram
public import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_cancel
public import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_section_functor
import all HodgeAtoms.Nodes.Concepts.dm_action_realizes_coherent_action
public import HodgeAtoms.Nodes.Concepts.grothendieck_lift_over_composite
public import HodgeAtoms.Nodes.Concepts.marked_grothendieck_transport.api
public import HodgeAtoms.Nodes.Concepts.coherent_action_unit_labelled_diagram
public import HodgeAtoms.Nodes.«def».stack_layer.action_section_functor
public import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_morphism_public.sliceExtensionActionGroupPoint
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.groupSchemeActionProduct
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.groupSchemeActionProjectionPseudofunctor
public import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_public.StrictSliceGroupAction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison
import all HodgeAtoms.Nodes.Concepts.grothendieck_lift_over_composite
import all HodgeAtoms.Nodes.«def».stack_layer.action_section_functor
import all HodgeAtoms.Nodes.«def».stack_layer.grothendieck_section_functor

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite HodgeAtoms
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

universe u v r w z u₂ v₂ u₁ v₁ u₃ v₃ u₄ v₄

theorem grothendieckLiftOverComposite_obj {C : Type u} [Category.{v} C]
    {B : Type u₂} [Category.{v₂} B] {D : Type u₃} [Category.{v₃} D]
    {A : LocallyDiscrete C ⥤ᵖ Cat.{v₄, u₄}}
    (j : B ⥤ C) (p : D ⥤ B)
    (L : D ⥤ A.Grothendieck)
    (h : L ⋙ Pseudofunctor.Grothendieck.forget A = p ⋙ j) (x : D) :
    (grothendieckLiftOverComposite A j p L h).val.obj x =
      ⟨p.obj x,
        (eqToHom (congrArg (fun c : C => A.obj ⟨c⟩) (Functor.congr_obj h x))).toFunctor.obj
          (L.obj x).fiber⟩ := by
  rfl

theorem grothendieckLiftOverComposite_map_base {C : Type u} [Category.{v} C]
    {B : Type u₂} [Category.{v₂} B] {D : Type u₃} [Category.{v₃} D]
    {A : LocallyDiscrete C ⥤ᵖ Cat.{v₄, u₄}}
    (j : B ⥤ C) (p : D ⥤ B)
    (L : D ⥤ A.Grothendieck)
    (h : L ⋙ Pseudofunctor.Grothendieck.forget A = p ⋙ j)
    {x y : D} (w : x ⟶ y) :
    HEq (((grothendieckLiftOverComposite A j p L h).val.map w).base) (p.map w) := by
  rfl

open HodgeAtoms.Nodes.def.stack_layer.slice_extension in
theorem over_eqToHom_left_congr {S : Scheme.{u}} {U V : Over S} (h : U = V) :
    (eqToHom h).left = eqToHom (congrArg Over.left h) := by
  cases h
  rfl

theorem grothendieckLiftOverComposite_map_fiber {C : Type u} [Category.{v} C]
    {B : Type u₂} [Category.{v₂} B] {D : Type u₃} [Category.{v₃} D]
    {A : LocallyDiscrete C ⥤ᵖ Cat.{v₄, u₄}}
    (j : B ⥤ C) (p : D ⥤ B)
    (L : D ⥤ A.Grothendieck)
    (h : L ⋙ Pseudofunctor.Grothendieck.forget A = p ⋙ j)
    {x y : D} (w : x ⟶ y) :
    HEq (((grothendieckLiftOverComposite A j p L h).val.map w).fiber)
      (markedGrothendieckTransport L (p ⋙ j) h w) := by
  rfl

open HodgeAtoms.Nodes.def.stack_layer.slice_extension in
theorem sliceExtensionTotalComparison_map_base_left {S : Scheme.{u}}
    (F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    {x y : (sliceExtension F).CoGrothendieck} (φ : x ⟶ y) :
    eqToHom x.fiber.2.symm ≫
        ((HodgeAtoms.Stack.sliceExtensionTotalComparison F).map φ).base.left ≫
          eqToHom y.fiber.2 =
      φ.base := by
  have h1 : (totalProj F).IsHomLift (𝟙 x.base) φ.fiber.1 := φ.fiber.2
  let c := Eq.mp (congrArg (fun b => Pseudofunctor.CoGrothendieck.domainCartesianLift
      ((SliceExtension.base_eq y.fiber).symm ▸ y.fiber.1.fiber)
      (Over.homMk φ.base rfl : Over.mk (φ.base ≫ SliceExtension.g y.fiber) ⟶ Over.mk (SliceExtension.g y.fiber)) ⟶ Subtype.val b)
    (SliceExtension.mk_eta y.fiber))
    (Pseudofunctor.CoGrothendieck.cartesianLift
      ((SliceExtension.base_eq y.fiber).symm ▸ y.fiber.1.fiber)
      (Over.homMk φ.base rfl : Over.mk (φ.base ≫ SliceExtension.g y.fiber) ⟶ Over.mk (SliceExtension.g y.fiber)))
  have h2 : (totalProj F).IsHomLift φ.base c :=
    (SliceExtension.cart_isStronglyCartesian (F := F) φ.base y.fiber).1
  have hfac1 : 𝟙 x.base = eqToHom x.fiber.2.symm ≫ (totalProj F).map φ.fiber.1 ≫ eqToHom rfl :=
    IsHomLift.fac (totalProj F) (𝟙 x.base) φ.fiber.1
  have hfac2 : φ.base = eqToHom rfl ≫ (totalProj F).map c ≫ eqToHom y.fiber.2 :=
    IsHomLift.fac (totalProj F) φ.base c
  have h0 : eqToHom x.fiber.2.symm ≫
        ((HodgeAtoms.Stack.sliceExtensionTotalComparison F).map φ).base.left ≫
          eqToHom y.fiber.2 =
      eqToHom x.fiber.2.symm ≫ ((totalProj F).map φ.fiber.1 ≫ (totalProj F).map c) ≫
          eqToHom y.fiber.2 :=
    congrArg (fun m => eqToHom x.fiber.2.symm ≫ m ≫ eqToHom y.fiber.2)
      ((totalProj F).map_comp φ.fiber.1 c)
  rw [eqToHom_refl, Category.comp_id] at hfac1
  rw [eqToHom_refl, Category.id_comp] at hfac2
  calc eqToHom x.fiber.2.symm ≫
        ((HodgeAtoms.Stack.sliceExtensionTotalComparison F).map φ).base.left ≫
          eqToHom y.fiber.2
      = eqToHom x.fiber.2.symm ≫ ((totalProj F).map φ.fiber.1 ≫ (totalProj F).map c) ≫
          eqToHom y.fiber.2 := h0
    _ = (eqToHom x.fiber.2.symm ≫ (totalProj F).map φ.fiber.1) ≫
          ((totalProj F).map c ≫ eqToHom y.fiber.2) := by
          simp only [Category.assoc]
    _ = 𝟙 x.base ≫ φ.base := congrArg₂ (· ≫ ·) hfac1.symm hfac2.symm
    _ = φ.base := Category.id_comp φ.base

open HodgeAtoms.Nodes.def.stack_layer.slice_extension in
theorem sliceExtensionTotalComparison_map_base_left_map
    {S : Scheme.{u}}
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    {P : LocallyDiscrete (Scheme.{u})ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (α : P ⟶ sliceExtension F)
    {z z' : Pseudofunctor.CoGrothendieck P} (f : z ⟶ z') :
    ((HodgeAtoms.Stack.sliceExtensionTotalComparison F).map
        ((Pseudofunctor.CoGrothendieck.map α).map f)).base.left =
      eqToHom ((Pseudofunctor.CoGrothendieck.map α).obj z).fiber.2 ≫
        f.base ≫
        eqToHom ((Pseudofunctor.CoGrothendieck.map α).obj z').fiber.2.symm := by
  have h := sliceExtensionTotalComparison_map_base_left (S := S) (F := F)
    ((Pseudofunctor.CoGrothendieck.map α).map f)
  change eqToHom ((Pseudofunctor.CoGrothendieck.map α).obj z).fiber.2.symm ≫
      ((HodgeAtoms.Stack.sliceExtensionTotalComparison F).map
        ((Pseudofunctor.CoGrothendieck.map α).map f)).base.left ≫
      eqToHom ((Pseudofunctor.CoGrothendieck.map α).obj z').fiber.2 = f.base at h
  calc
    ((HodgeAtoms.Stack.sliceExtensionTotalComparison F).map
        ((Pseudofunctor.CoGrothendieck.map α).map f)).base.left =
      eqToHom ((Pseudofunctor.CoGrothendieck.map α).obj z).fiber.2 ≫
        (eqToHom ((Pseudofunctor.CoGrothendieck.map α).obj z).fiber.2.symm ≫
          ((HodgeAtoms.Stack.sliceExtensionTotalComparison F).map
            ((Pseudofunctor.CoGrothendieck.map α).map f)).base.left ≫
          eqToHom ((Pseudofunctor.CoGrothendieck.map α).obj z').fiber.2) ≫
        eqToHom ((Pseudofunctor.CoGrothendieck.map α).obj z').fiber.2.symm := by
          simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
            Category.id_comp, Category.comp_id]
    _ = eqToHom ((Pseudofunctor.CoGrothendieck.map α).obj z).fiber.2 ≫
        f.base ≫
        eqToHom ((Pseudofunctor.CoGrothendieck.map α).obj z').fiber.2.symm := by
          rw [h]


open HodgeAtoms.Stack

theorem sliceExtensionAction_totalComparison_forget_eq {S : Scheme.{u}} {T : Grp (Over S)}
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (hG : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hS : F.IsStack (Scheme.fppfTopology.over S))
    (actStrict : StrictSliceGroupAction T F) :
    let X : StackOver S := StackOver.ofSlice F hG hS
    let P := (groupSchemeActionProduct T.X X).X.toSchPseudofunctor
    let proj : P ⟶ X.X.toSchPseudofunctor :=
      groupSchemeActionProjectionPseudofunctor T.X X
    let total := sliceExtensionTotalComparison F
    let over := Pseudofunctor.CoGrothendieck.forget F
    (Pseudofunctor.CoGrothendieck.map
        (sliceExtensionActionMorphism hG hS actStrict) ⋙ total) ⋙ over =
      (Pseudofunctor.CoGrothendieck.map proj ⋙ total) ⋙ over := by
  intro X P proj total over
  let F' := sliceExtensionActionMorphism hG hS actStrict
  let G' := proj
  have hobj : ∀ z : Pseudofunctor.CoGrothendieck P,
      ((Pseudofunctor.CoGrothendieck.map F' ⋙ total) ⋙ over).obj z =
        ((Pseudofunctor.CoGrothendieck.map G' ⋙ total) ⋙ over).obj z := by
    intro z
    rfl
  change (Pseudofunctor.CoGrothendieck.map F' ⋙ total) ⋙ over =
      (Pseudofunctor.CoGrothendieck.map G' ⋙ total) ⋙ over
  refine CategoryTheory.Functor.ext
    (F := (Pseudofunctor.CoGrothendieck.map F' ⋙ total) ⋙ over)
    (G := (Pseudofunctor.CoGrothendieck.map G' ⋙ total) ⋙ over) hobj ?_
  intro z z' f
  apply Over.OverMorphism.ext
  dsimp only [over, total, Functor.comp_map, F', G', F', G']
  simp only [Pseudofunctor.CoGrothendieck.forget_map]
  simp only [Over.comp_left, over_eqToHom_left_congr]
  have h1 := sliceExtensionTotalComparison_map_base_left_map
    (S := S) (F := F) (P := P) (z := z) (z' := z')
    (sliceExtensionActionMorphism hG hS actStrict) f
  have h2 := sliceExtensionTotalComparison_map_base_left_map
    (S := S) (F := F) (P := P) (z := z) (z' := z') proj f
  rw [h1, h2]
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

def coherentActionRecoveryFunctor
    {C : Type u} [Category.{v} C]
    {G : Cᵒᵖ ⥤ GrpCat.{r}}
    {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}}
    {D : Type u₂} [Category.{v₂} D]
    (A : CoherentGroupPresheafAction G F)
    (hF : ∀ U : Cᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (V : D ⥤ F.CoGrothendieck) :
    Dᵒᵖ ⥤ A.action.Grothendieck := by
  obtain ⟨a, rfl⟩ := A
  let A0 : CoherentGroupPresheafAction G
      (G.singleObjSection.toFunctor.toPseudofunctor.comp a) := ⟨a, rfl⟩
  letI : ∀ b, IsGroupoid (a.obj b) := fun b => action_fiber_isGroupoid A0 hF b.as
  exact V.op ⋙ Stack.grothSectionFunctor a G.singleObjSection.toFunctor

theorem coherentActionRecoveryFunctor_forget
    {C : Type u} [Category.{v} C]
    {G : Cᵒᵖ ⥤ GrpCat.{r}}
    {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}}
    {D : Type u₂} [Category.{v₂} D]
    (A : CoherentGroupPresheafAction G F)
    (hF : ∀ U : Cᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (V : D ⥤ F.CoGrothendieck) :
    coherentActionRecoveryFunctor A hF V ⋙ Pseudofunctor.Grothendieck.forget A.action =
      (V ⋙ Pseudofunctor.CoGrothendieck.forget F).op ⋙
        G.singleObjSection.toFunctor := by
  obtain ⟨a, rfl⟩ := A
  let A0 : CoherentGroupPresheafAction G
      (G.singleObjSection.toFunctor.toPseudofunctor.comp a) := ⟨a, rfl⟩
  letI : ∀ b, IsGroupoid (a.obj b) := fun b => action_fiber_isGroupoid A0 hF b.as
  dsimp only [coherentActionRecoveryFunctor]
  calc
    (V.op ⋙ Stack.grothSectionFunctor a G.singleObjSection.toFunctor) ⋙
        Pseudofunctor.Grothendieck.forget a
        = V.op ⋙ (Stack.grothSectionFunctor a G.singleObjSection.toFunctor ⋙
            Pseudofunctor.Grothendieck.forget a) := Functor.assoc _ _ _
    _ = V.op ⋙ ((Pseudofunctor.CoGrothendieck.forget
            (G.singleObjSection.toFunctor.toPseudofunctor.comp a)).op ⋙
            G.singleObjSection.toFunctor) := by
          rw [Stack.grothSectionFunctor_forget a G.singleObjSection.toFunctor]
    _ = (V ⋙ Pseudofunctor.CoGrothendieck.forget
            (G.singleObjSection.toFunctor.toPseudofunctor.comp a)).op ⋙
            G.singleObjSection.toFunctor := rfl

theorem coherentActionRecoveryForgetEq
    {C : Type u} [Category.{v} C]
    {G : Cᵒᵖ ⥤ GrpCat.{r}}
    {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}}
    {D : Type u₂} [Category.{v₂} D]
    (A : CoherentGroupPresheafAction G F)
    (hF : ∀ U : Cᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (V : D ⥤ F.CoGrothendieck) (b : D ⥤ C)
    (hb : V ⋙ Pseudofunctor.CoGrothendieck.forget F = b) :
    coherentActionRecoveryFunctor A hF V ⋙ Pseudofunctor.Grothendieck.forget A.action =
      b.op ⋙ G.singleObjSection.toFunctor := by
  rw [← hb]
  exact coherentActionRecoveryFunctor_forget A hF V

theorem coherentActionRecovery_iso
    {C : Type u} [Category.{v} C]
    {G : Cᵒᵖ ⥤ GrpCat.{r}}
    {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}}
    {D : Type u₂} [Category.{v₂} D]
    (A : CoherentGroupPresheafAction G F)
    (hF : ∀ U : Cᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (V : D ⥤ F.CoGrothendieck) (b : D ⥤ C)
    (hb : V ⋙ Pseudofunctor.CoGrothendieck.forget F = b) :
    ∃ (i : (coherentActionUnitLabelledDiagram A hF b
        (coherentActionRecoveryFunctor A hF V)
        (coherentActionRecoveryForgetEq A hF V b hb)).val ≅ V),
      ∀ z, (Pseudofunctor.CoGrothendieck.forget F).IsHomLift (𝟙 (b.obj z))
        (i.hom.app z) := by
  cases hb
  obtain ⟨a, rfl⟩ := A
  let A0 : CoherentGroupPresheafAction G
      (G.singleObjSection.toFunctor.toPseudofunctor.comp a) := ⟨a, rfl⟩
  letI : ∀ b, IsGroupoid (a.obj b) := fun b => action_fiber_isGroupoid A0 hF b.as
  let e : Dᵒᵖ ⥤ a.Grothendieck :=
    V.op ⋙ Stack.grothSectionFunctor a G.singleObjSection.toFunctor
  dsimp only [coherentActionRecoveryFunctor]
  have h0 : e ⋙ Pseudofunctor.Grothendieck.forget a =
      (V ⋙ Pseudofunctor.CoGrothendieck.forget
        (G.singleObjSection.toFunctor.toPseudofunctor.comp a)).op ⋙
        G.singleObjSection.toFunctor := rfl
  have hh : coherentActionRecoveryForgetEq ⟨a, rfl⟩ hF V
        (V ⋙ Pseudofunctor.CoGrothendieck.forget
          (G.singleObjSection.toFunctor.toPseudofunctor.comp a)) rfl = h0 :=
    Subsingleton.elim _ _
  rw [hh]
  change ∃ (i : (coherentActionUnitLabelledDiagram ⟨a, rfl⟩ hF
      (V ⋙ Pseudofunctor.CoGrothendieck.forget
        (G.singleObjSection.toFunctor.toPseudofunctor.comp a)) e h0).val ≅ V),
    ∀ z, (Pseudofunctor.CoGrothendieck.forget
      (G.singleObjSection.toFunctor.toPseudofunctor.comp a)).IsHomLift
        (𝟙 ((V ⋙ Pseudofunctor.CoGrothendieck.forget
          (G.singleObjSection.toFunctor.toPseudofunctor.comp a)).obj z)) (i.hom.app z)
  refine ⟨?_, ?_⟩
  · refine NatIso.ofComponents (fun z => Iso.refl (V.obj z)) ?_
    intro z z' f
    simp only [Iso.refl_hom]
    erw [Category.comp_id, Category.id_comp]
    dsimp only [coherentActionUnitLabelledDiagram, Functor.comp_map,
      Functor.rightOp_map, groupoidGrothendieckFibreReversal]
    simp only [Quiver.Hom.unop_op]
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
    dsimp only
    simp only [eqToHom_refl, Category.comp_id]
    have hv := grothendieckLiftOverComposite_map_fiber (A := a)
      G.singleObjSection.toFunctor
      (V ⋙ Pseudofunctor.CoGrothendieck.forget
        (G.singleObjSection.toFunctor.toPseudofunctor.comp a)).op e h0 f.op
    have hv_eq :
        ((grothendieckLiftOverComposite a G.singleObjSection.toFunctor
          (V ⋙ Pseudofunctor.CoGrothendieck.forget
            (G.singleObjSection.toFunctor.toPseudofunctor.comp a)).op e h0).val.map f.op).fiber =
        markedGrothendieckTransport e
          ((V ⋙ Pseudofunctor.CoGrothendieck.forget
            (G.singleObjSection.toFunctor.toPseudofunctor.comp a)).op ⋙
            G.singleObjSection.toFunctor) h0 f.op :=
      eq_of_heq hv
    have ht : markedGrothendieckTransport e
          ((V ⋙ Pseudofunctor.CoGrothendieck.forget
            (G.singleObjSection.toFunctor.toPseudofunctor.comp a)).op ⋙
            G.singleObjSection.toFunctor) h0 f.op =
        (e.map f.op).fiber := by
      rw [show h0 = (rfl : e ⋙ Pseudofunctor.Grothendieck.forget a =
        e ⋙ Pseudofunctor.Grothendieck.forget a) from Subsingleton.elim h0 rfl]
      exact markedGrothendieckTransport_fiber e f.op
    simp only [hv_eq, ht]
    dsimp only [e, Functor.comp_map, Stack.grothSectionFunctor]
    simp only [Functor.op_map, Quiver.Hom.unop_op]
    change inv (inv ((V.map f).fiber)) = (V.map f).fiber
    rw [IsIso.inv_inv]
  · intro z
    exact CategoryTheory.IsHomLift.id
      (p := Pseudofunctor.CoGrothendieck.forget
        (G.singleObjSection.toFunctor.toPseudofunctor.comp a)) rfl


theorem coherentActionUnitLabelledDiagram_section
    {C : Type u} [Category.{v} C]
    {G : Cᵒᵖ ⥤ GrpCat.{r}}
    {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}}
    {D : Type u₂} [Category.{v₂} D]
    (A : CoherentGroupPresheafAction G F)
    (hF : ∀ U : Cᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (V : D ⥤ F.CoGrothendieck) :
    let b := V ⋙ Pseudofunctor.CoGrothendieck.forget F
    ∃ (e : Dᵒᵖ ⥤ A.action.Grothendieck)
      (h : e ⋙ Pseudofunctor.Grothendieck.forget A.action =
        b.op ⋙ G.singleObjSection.toFunctor)
      (i : (coherentActionUnitLabelledDiagram A hF b e h).val ≅ V),
      ∀ z, (Pseudofunctor.CoGrothendieck.forget F).IsHomLift (𝟙 (b.obj z)) (i.hom.app z) := by
  intro b
  obtain ⟨a, rfl⟩ := A
  let A0 : CoherentGroupPresheafAction G
      (G.singleObjSection.toFunctor.toPseudofunctor.comp a) := ⟨a, rfl⟩
  letI : ∀ b, IsGroupoid (a.obj b) := fun b => action_fiber_isGroupoid A0 hF b.as
  let e : Dᵒᵖ ⥤ a.Grothendieck :=
    V.op ⋙ Stack.grothSectionFunctor a G.singleObjSection.toFunctor
  dsimp only [coherentActionRecoveryFunctor]
  have h0 : e ⋙ Pseudofunctor.Grothendieck.forget a =
      b.op ⋙ G.singleObjSection.toFunctor := by rfl
  refine ⟨e, h0, ?_, ?_⟩
  · change (coherentActionUnitLabelledDiagram ⟨a, rfl⟩ hF b e h0).val ≅ V
    refine NatIso.ofComponents (fun z => Iso.refl (V.obj z)) ?_
    intro z z' f
    simp only [Iso.refl_hom]
    erw [Category.comp_id, Category.id_comp]
    dsimp only [coherentActionUnitLabelledDiagram, Functor.comp_map,
      Functor.rightOp_map, groupoidGrothendieckFibreReversal]
    simp only [Quiver.Hom.unop_op]
    refine Pseudofunctor.CoGrothendieck.Hom.ext _ _ rfl ?_
    dsimp only
    simp only [eqToHom_refl, Category.comp_id]
    have hv := grothendieckLiftOverComposite_map_fiber (A := a)
      G.singleObjSection.toFunctor b.op e h0 f.op
    have hv_eq :
        ((grothendieckLiftOverComposite a G.singleObjSection.toFunctor b.op e h0).val.map f.op).fiber =
        markedGrothendieckTransport e (b.op ⋙ G.singleObjSection.toFunctor) h0 f.op :=
      eq_of_heq hv
    have ht : markedGrothendieckTransport e (b.op ⋙ G.singleObjSection.toFunctor) h0 f.op =
        (e.map f.op).fiber := by
      change markedGrothendieckTransport e (e ⋙ Pseudofunctor.Grothendieck.forget a) h0 f.op =
        (e.map f.op).fiber
      rw [show h0 = (rfl : e ⋙ Pseudofunctor.Grothendieck.forget a =
        e ⋙ Pseudofunctor.Grothendieck.forget a) from Subsingleton.elim h0 rfl]
      exact markedGrothendieckTransport_fiber e f.op
    simp only [hv_eq, ht]
    dsimp only [e, Functor.comp_map, Stack.grothSectionFunctor]
    simp only [Functor.op_map, Quiver.Hom.unop_op]
    change inv (inv ((V.map f).fiber)) = (V.map f).fiber
    rw [IsIso.inv_inv]
  · intro z
    exact CategoryTheory.IsHomLift.id
      (p := Pseudofunctor.CoGrothendieck.forget
        (G.singleObjSection.toFunctor.toPseudofunctor.comp a)) rfl


theorem dmActionRealizesCoherentAction_iff {S : Scheme.{u}} {G : Grp (Over S)}
    {X : FppfSliceStack S}
    (act : DmStackGroupAction (G := G.X)
      (StackOver.ofSlice X.val X.property.1 X.property.2).X
      (StackOver.ofSlice X.val X.property.1 X.property.2).toBase)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val) :
    DmActionRealizesCoherentAction (X := X) act A ↔
      let P := (groupSchemeActionProduct G.X
        (StackOver.ofSlice X.val X.property.1 X.property.2)).X.toSchPseudofunctor
      let proj : P ⟶ (StackOver.ofSlice X.val X.property.1 X.property.2).X.toSchPseudofunctor :=
        groupSchemeActionProjectionPseudofunctor G.X
          (StackOver.ofSlice X.val X.property.1 X.property.2)
      let total := sliceExtensionTotalComparison X.val
      let point : P.CoGrothendieck ⥤ X.val.CoGrothendieck :=
        Pseudofunctor.CoGrothendieck.map proj ⋙ total
      let moved : P.CoGrothendieck ⥤ X.val.CoGrothendieck :=
        Pseudofunctor.CoGrothendieck.map act.smul ⋙ total
      let over := Pseudofunctor.CoGrothendieck.forget X.val
      let test := point ⋙ over
      let labels := (yonedaGrp.obj G).singleObjSection.toFunctor
      let forgetA := Pseudofunctor.Grothendieck.forget A.action
      ∃ (e₁ e₂ : P.CoGrothendieckᵒᵖ ⥤ A.action.Grothendieck)
        (h₁ : e₁ ⋙ forgetA = test.op ⋙ labels)
        (h₂ : e₂ ⋙ forgetA = test.op ⋙ labels)
        (i₁ : (coherentActionUnitLabelledDiagram A X.property.1 test e₁ h₁).val ≅ point)
        (i₂ : (coherentActionUnitLabelledDiagram A X.property.1 test e₂ h₂).val ≅ moved)
        (translate : e₁ ⟶ e₂),
        (∀ z, over.IsHomLift (𝟙 (test.obj z)) (i₁.hom.app z)) ∧
        (∀ z, over.IsHomLift (𝟙 (test.obj z)) (i₂.hom.app z)) ∧
        ∀ z : P.CoGrothendieck,
          let g := sliceExtensionActionGroupPoint X.property.1 X.property.2 z.base z.fiber
          let label : labels.obj (op (test.obj z)) ⟶ labels.obj (op (test.obj z)) :=
            ⟨𝟙 (op (test.obj z)), g⟩
          forgetA.map (translate.app (op z)) ≫ eqToHom (Functor.congr_obj h₂ (op z)) =
            eqToHom (Functor.congr_obj h₁ (op z)) ≫ label := by
  rfl

theorem coherentActionUnitLabelledDiagram_section_base
    {C : Type u} [Category.{v} C]
    {G : Cᵒᵖ ⥤ GrpCat.{r}}
    {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}}
    {D : Type u₂} [Category.{v₂} D]
    (A : CoherentGroupPresheafAction G F)
    (hF : ∀ U : Cᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (V : D ⥤ F.CoGrothendieck) (b : D ⥤ C)
    (hb : V ⋙ Pseudofunctor.CoGrothendieck.forget F = b) :
    ∃ (e : Dᵒᵖ ⥤ A.action.Grothendieck)
      (h : e ⋙ Pseudofunctor.Grothendieck.forget A.action =
        b.op ⋙ G.singleObjSection.toFunctor)
      (i : (coherentActionUnitLabelledDiagram A hF b e h).val ≅ V),
      ∀ z, (Pseudofunctor.CoGrothendieck.forget F).IsHomLift (𝟙 (b.obj z)) (i.hom.app z) := by
  cases hb
  exact coherentActionUnitLabelledDiagram_section A hF V

end HodgeAtoms
