module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.group_scheme_action_product_change_group
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.trivial_coherent_action_public.trivialDmStackGroupAction.api
public import HodgeAtoms.Nodes.Concepts.stable_map_slice_action_morphism_public.sliceExtensionActionGroupPoint
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_diagram
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.action_group_points
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.action_squares_cartesian
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.equivariantLinearization_hbq
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.equivariantLinearization_hbq.action_product_hom_ext
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.triple
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory

/-!
# Group points of the action groupoids along a change of groups

For a homomorphism `ρ : G ⟶ T`, the map `ρ × 1` of the action products of `F`, with the trivial
actions, commutes with the unit sections and with the three faces. So the group points of the
images multiply in `T`.
-/

public section

open AlgebraicGeometry CategoryTheory Opposite Limits TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Pseudofunctor
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2
local infixr:80 " ≫ₛ " => Pseudofunctor.StrongTrans.vcomp

variable {S : Scheme.{u}} {G T : Grp (Over S)}

/-- The change of groups commutes with the unit sections and the faces of the trivial actions. -/
theorem exists_changeGroup_faces (ρ : G.X ⟶ T.X) [IsMonHom ρ] (F : FppfSliceStack S) :
    (trivialDmStackGroupAction G F).unitMap ≫ₛ groupSchemeActionProductChangeGroup ρ (OnBase F) =
        (trivialDmStackGroupAction T F).unitMap ∧
      ∃ k : StackInGroupoids.Hom (tripDom (G := G.X) (OnBase F).toBase)
          (tripDom (G := T.X) (OnBase F).toBase),
        (trivialDmStackGroupAction G F).faceDrop ≫ₛ
            groupSchemeActionProductChangeGroup ρ (OnBase F) =
          k ≫ₛ (trivialDmStackGroupAction T F).faceDrop ∧
        (trivialDmStackGroupAction G F).mulWhisker ≫ₛ
            groupSchemeActionProductChangeGroup ρ (OnBase F) =
          k ≫ₛ (trivialDmStackGroupAction T F).mulWhisker ∧
        ((trivialDmStackGroupAction G F).assoc ≫ₛ (trivialDmStackGroupAction G F).actWhisker) ≫ₛ
            groupSchemeActionProductChangeGroup ρ (OnBase F) =
          k ≫ₛ ((trivialDmStackGroupAction T F).assoc ≫ₛ
            (trivialDmStackGroupAction T F).actWhisker) := by
  have assoc : ∀ {A B C D : StackInGroupoids.{u}} (a : StackInGroupoids.Hom A B)
      (b : StackInGroupoids.Hom B C) (c : StackInGroupoids.Hom C D),
      (a ≫ₛ b) ≫ₛ c = a ≫ₛ (b ≫ₛ c) := fun a b c =>
    Category.assoc (obj := StackInGroupoids.{u}) a b c
  have comp_id : ∀ {A B : StackInGroupoids.{u}} (a : StackInGroupoids.Hom A B),
      a ≫ₛ Pseudofunctor.StrongTrans.id B.toSchPseudofunctor = a := fun a =>
    Category.comp_id (obj := StackInGroupoids.{u}) a
  have id_comp : ∀ {A B : StackInGroupoids.{u}} (a : StackInGroupoids.Hom A B),
      Pseudofunctor.StrongTrans.id A.toSchPseudofunctor ≫ₛ a = a := fun a =>
    Category.id_comp (obj := StackInGroupoids.{u}) a
  have hs := groupSchemeActionProductChangeGroup_snd ρ (OnBase F)
  obtain ⟨k, hu, h₀, h₁, h₂⟩ := exists_changeGroup_triple ρ
    (Pseudofunctor.StrongTrans.id (OnBase F).X.toSchPseudofunctor)
    (id_comp (OnBase F).toBase)
    (trivialDmStackGroupAction G F) (trivialDmStackGroupAction T F)
    (groupSchemeActionProductChangeGroup ρ (OnBase F))
    (groupSchemeActionProductChangeGroup_fst ρ (OnBase F))
    (hs.trans (comp_id (A := (groupSchemeActionProduct G.X (OnBase F)).X) (B := (OnBase F).X)
      (groupSchemeActionProjectionPseudofunctor G.X (OnBase F))).symm)
  refine ⟨hu.trans (id_comp _), k, h₀, h₁, ?_⟩
  refine equivariantLinearization_hbq_action_product_hom_ext h₂ ?_
  refine (assoc _ _ _).trans ((congrArg (fun z => _ ≫ₛ z) hs).trans ?_)
  refine (trivialAction_actWhisker_snd G F).trans ?_
  refine (congrArg (fun z => _ ≫ₛ z) hs.symm).trans ((assoc _ _ _).symm.trans ?_)
  refine (congrArg (fun z => z ≫ₛ _) h₀).trans ((assoc _ _ _).trans ?_)
  exact (congrArg (fun z => k ≫ₛ z) (trivialAction_actWhisker_snd T F).symm).trans
    (assoc _ _ _).symm

/-- The group point of `(ρ(1), x)` is trivial. -/
theorem changeGroup_point_unit (ρ : G.X ⟶ T.X) [IsMonHom ρ] (F : FppfSliceStack S)
    (V : Scheme.{u}) (x : (OnBase F).X.toSchPseudofunctor.obj ⟨op V⟩) (b : Over S)
    (β : b ⟶ (((((trivialDmStackGroupAction G F).unitMap ≫ₛ
      groupSchemeActionProductChangeGroup ρ (OnBase F)).app ⟨op V⟩).toFunctor.obj x).snd.1.base))
    (hβ : (Over.forget S).IsHomLift (𝟙 V) β) :
    (yonedaGrp.obj T).map β.op (sliceExtensionActionGroupPoint F.property.1 F.property.2 V
      ((((trivialDmStackGroupAction G F).unitMap ≫ₛ
        groupSchemeActionProductChangeGroup ρ (OnBase F)).app ⟨op V⟩).toFunctor.obj x)) = 1 := by
  have aux : ∀ (m : StackInGroupoids.Hom (OnBase F).X (groupSchemeActionProduct T.X (OnBase F)).X)
      (_ : m = (trivialDmStackGroupAction T F).unitMap)
      (β : b ⟶ ((m.app ⟨op V⟩).toFunctor.obj x).snd.1.base)
      (_ : (Over.forget S).IsHomLift (𝟙 V) β),
      (yonedaGrp.obj T).map β.op (sliceExtensionActionGroupPoint F.property.1 F.property.2 V
        ((m.app ⟨op V⟩).toFunctor.obj x)) = 1 := by
    intro m hm β hβ
    subst hm
    exact actionGroupPoint_unit F x β hβ
  exact aux _ (exists_changeGroup_faces ρ F).1 β hβ

/-- The group point of `(ρ(g₁ g₂), x)` is the product of those of `(ρ(g₁), x)` and `(ρ(g₂), x)`. -/
theorem changeGroup_point_mul (ρ : G.X ⟶ T.X) [IsMonHom ρ] (F : FppfSliceStack S)
    (V : Scheme.{u}) (x : (tripDom (G := G.X) (OnBase F).toBase).toSchPseudofunctor.obj ⟨op V⟩)
    (b : Over S)
    (β₁ : b ⟶ (((((trivialDmStackGroupAction G F).assoc ≫ₛ
      (trivialDmStackGroupAction G F).actWhisker) ≫ₛ
      groupSchemeActionProductChangeGroup ρ (OnBase F)).app ⟨op V⟩).toFunctor.obj x).snd.1.base)
    (β₂ : b ⟶ ((((trivialDmStackGroupAction G F).faceDrop ≫ₛ
      groupSchemeActionProductChangeGroup ρ (OnBase F)).app ⟨op V⟩).toFunctor.obj x).snd.1.base)
    (β₃ : b ⟶ ((((trivialDmStackGroupAction G F).mulWhisker ≫ₛ
      groupSchemeActionProductChangeGroup ρ (OnBase F)).app ⟨op V⟩).toFunctor.obj x).snd.1.base)
    (hβ₁ : (Over.forget S).IsHomLift (𝟙 V) β₁) (hβ₂ : (Over.forget S).IsHomLift (𝟙 V) β₂)
    (hβ₃ : (Over.forget S).IsHomLift (𝟙 V) β₃) :
    (yonedaGrp.obj T).map β₃.op (sliceExtensionActionGroupPoint F.property.1 F.property.2 V
        ((((trivialDmStackGroupAction G F).mulWhisker ≫ₛ
          groupSchemeActionProductChangeGroup ρ (OnBase F)).app ⟨op V⟩).toFunctor.obj x)) =
      (yonedaGrp.obj T).map β₁.op (sliceExtensionActionGroupPoint F.property.1 F.property.2 V
          (((((trivialDmStackGroupAction G F).assoc ≫ₛ
            (trivialDmStackGroupAction G F).actWhisker) ≫ₛ
            groupSchemeActionProductChangeGroup ρ (OnBase F)).app ⟨op V⟩).toFunctor.obj x)) *
        (yonedaGrp.obj T).map β₂.op (sliceExtensionActionGroupPoint F.property.1 F.property.2 V
          ((((trivialDmStackGroupAction G F).faceDrop ≫ₛ
            groupSchemeActionProductChangeGroup ρ (OnBase F)).app ⟨op V⟩).toFunctor.obj x)) := by
  obtain ⟨-, k, h₀, h₁, h₂⟩ := exists_changeGroup_faces ρ F
  have aux : ∀ (mF bF rF : StackInGroupoids.Hom (tripDom (G := G.X) (OnBase F).toBase)
        (groupSchemeActionProduct T.X (OnBase F)).X)
      (_ : mF = k ≫ₛ (trivialDmStackGroupAction T F).mulWhisker)
      (_ : bF = k ≫ₛ ((trivialDmStackGroupAction T F).assoc ≫ₛ
        (trivialDmStackGroupAction T F).actWhisker))
      (_ : rF = k ≫ₛ (trivialDmStackGroupAction T F).faceDrop)
      (β₁ : b ⟶ ((bF.app ⟨op V⟩).toFunctor.obj x).snd.1.base)
      (β₂ : b ⟶ ((rF.app ⟨op V⟩).toFunctor.obj x).snd.1.base)
      (β₃ : b ⟶ ((mF.app ⟨op V⟩).toFunctor.obj x).snd.1.base)
      (_ : (Over.forget S).IsHomLift (𝟙 V) β₁) (_ : (Over.forget S).IsHomLift (𝟙 V) β₂)
      (_ : (Over.forget S).IsHomLift (𝟙 V) β₃),
      (yonedaGrp.obj T).map β₃.op (sliceExtensionActionGroupPoint F.property.1 F.property.2 V
          ((mF.app ⟨op V⟩).toFunctor.obj x)) =
        (yonedaGrp.obj T).map β₁.op (sliceExtensionActionGroupPoint F.property.1 F.property.2 V
            ((bF.app ⟨op V⟩).toFunctor.obj x)) *
          (yonedaGrp.obj T).map β₂.op (sliceExtensionActionGroupPoint F.property.1 F.property.2 V
            ((rF.app ⟨op V⟩).toFunctor.obj x)) := by
    intro mF bF rF hm hb hr β₁ β₂ β₃ hβ₁ hβ₂ hβ₃
    subst hm hb hr
    exact actionGroupPoint_mul F _ (eqToIso (trivialAction_actWhisker_fst T F))
      ((k.app ⟨op V⟩).toFunctor.obj x) β₁ β₂ β₃ hβ₁ hβ₂ hβ₃
  exact aux _ _ _ h₁ h₂ h₀ β₁ β₂ β₃ hβ₁ hβ₂ hβ₃

end HodgeAtoms
