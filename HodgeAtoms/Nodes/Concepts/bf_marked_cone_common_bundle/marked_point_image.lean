module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.realizes_obstruction_theory_cone_embedding


public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chosen_representative_map.chosen_representative_map
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.marked_image

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.image_points
import HodgeAtoms.Nodes.«def».stack_layer.object_property_saturated_image.api
import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
public section

set_option autoImplicit false
set_option cleanup.letToHave false

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory

attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max


open Pseudofunctor.CoGrothendieck (ι)

set_option backward.isDefEq.respectTransparency false in
theorem markedPointImage {S : Scheme.{0}} {C N : StackInGroupoids.{0}}
    (W : StackOver S) (V : ClosedSubstack W.X)
    (u : StackInGroupoids.Hom C N) (d : StackInGroupoids.Hom N W.X)
    (e : Bicategory.Equivalence C.toSchPseudofunctor V.toStack.toSchPseudofunctor)
    (comm : Nonempty ((e.hom ≫ (V.inclusionOver W).left :
      C.toSchPseudofunctor ⟶ W.X.toSchPseudofunctor) ≅ u ≫ d))
    {D : Type*} [Category* D] (M : W.X.toSchPseudofunctor.CoGrothendieck ⥤ D)
    (B : N.toSchPseudofunctor.CoGrothendieck ⥤ D)
    (h : Nonempty (B ≅ Pseudofunctor.CoGrothendieck.map d ⋙ M))
    (P : D → Prop) (hp : ∀ x y, (x ≅ y) → P y → P x) :
    (∃ y : W.X.toSchPseudofunctor.CoGrothendieck,
      V.objects.prop ⟨op y.base⟩ y.fiber ∧ P (M.obj y)) ↔
      ∃ z : C.toSchPseudofunctor.CoGrothendieck, P (B.obj ((Pseudofunctor.CoGrothendieck.map u).obj z)) := by
  obtain ⟨i⟩ := h
  constructor
  · rintro ⟨⟨T,y⟩,hy,hm⟩
    obtain ⟨n, hn, ⟨l⟩⟩ := (V.mem_iff_of_equivalence_image W u d e comm T y).mp hy
    obtain ⟨z, ⟨j⟩⟩ := (saturatedImage_prop_iff u _ _).mp hn
    refine ⟨⟨T,z⟩, hp _ _ ?_ hm⟩
    exact i.app _ ≪≫ M.mapIso ((ι W.X.toSchPseudofunctor T).mapIso
      ((d.app ⟨op T⟩).toFunctor.mapIso j ≪≫ l))
  · rintro ⟨⟨T,z⟩,hz⟩
    refine ⟨⟨T,(d.app ⟨op T⟩).toFunctor.obj ((u.app ⟨op T⟩).toFunctor.obj z)⟩,
      (V.mem_iff_of_equivalence_image W u d e comm T _).mpr ?_, hp _ _ (i.app ((Pseudofunctor.CoGrothendieck.map u).obj ⟨T,z⟩)).symm hz⟩
    exact ⟨_, (saturatedImage_prop_iff u _ _).mpr ⟨z, ⟨Iso.refl _⟩⟩, ⟨Iso.refl _⟩⟩

variable {C : Type 1} [SmallCategory C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{1}]
  [HasDerivedCategory.{1} (Sheaf J AddCommGrpCat.{1})]

set_option backward.isDefEq.respectTransparency false in
theorem markedPicardValue (D : DerivedCategory (Sheaf J AddCommGrpCat.{1}))
    {Pic : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat} (h : IsPicardStackOf D Pic)
    (T : C) (v : ((DerivedCategory.homologyFunctor _ 1).obj D).obj.obj (op T))
    (x y : Pic.CoGrothendieck) (e : x ≅ y)
    (hy : ∃ ρ : y.base ≅ T, picardPointClass D h y =
      ((DerivedCategory.homologyFunctor _ 1).obj D).obj.map ρ.hom.op v) :
    ∃ ρ : x.base ≅ T, picardPointClass D h x =
      ((DerivedCategory.homologyFunctor _ 1).obj D).obj.map ρ.hom.op v := by
  obtain ⟨ρ,hr⟩ := hy
  refine ⟨(Pseudofunctor.CoGrothendieck.forget Pic).mapIso e ≪≫ ρ, ?_⟩
  rw [picardPointClass_of_hom D h e.hom, hr]
  exact ConcreteCategory.congr_hom (((DerivedCategory.homologyFunctor _ 1).obj D).obj.map_comp
    ρ.hom.op e.hom.base.op).symm v

set_option backward.isDefEq.respectTransparency false in
theorem markedPicardRange (D E : Cᵒᵖ ⥤ AddCommGrpCat.{1})
    (f : D ⟶ E) {T U : C} (v : D.obj (op U))
    {A B : Type 1} (s : A → D.obj (op T)) (t : B → E.obj (op T))
    (hs : Function.Surjective s) (ht : Function.Injective t)
    (g : A → B) (comm : ∀ a, f.app (op T) (s a) = t (g a)) (m : B) :
    (∃ ρ : U ≅ T, f.app (op U) v = E.map ρ.hom.op (t m)) ↔
    ∃ (ρ : U ≅ T) (a : A), v = D.map ρ.hom.op (s a) ∧ g a = m := by
  constructor
  · rintro ⟨ρ, h⟩
    obtain ⟨a, ha⟩ := hs (D.map ρ.inv.op v)
    have e : v = D.map ρ.hom.op (s a) := by
      rw [ha, ← ConcreteCategory.comp_apply, ← D.map_comp, ← op_comp, Iso.hom_inv_id, op_id, D.map_id]
      rfl
    refine ⟨ρ, a, e, ht ?_⟩
    apply (ConcreteCategory.bijective_of_isIso (E.map ρ.hom.op)).injective
    rw [← comm, ← h, e]
    exact (NatTrans.naturality_apply f ρ.hom.op (s a)).symm
  · rintro ⟨ρ, a, rfl, rfl⟩
    exact ⟨ρ, (NatTrans.naturality_apply f ρ.hom.op (s a)).trans
      (congrArg (fun z => E.map ρ.hom.op z) (comm a))⟩

end HodgeAtoms.Stack
