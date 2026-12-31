module
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.EquivariantDmStackMorphism
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api
public import HodgeAtoms.Nodes.Concepts.coherent_action_realization.api
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.coherentActionUnderlyingMap
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.coherentActionUnderlyingMap.api
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.component_invariance
public import HodgeAtoms.Nodes.«def».stack_layer.group_scheme_action_product_map_projections
import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc
public import HodgeAtoms.Nodes.«def».stack_layer.labelled_total_category.api
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.equivariant_component
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.trivial_coherent_action_public.trivialDmStackGroupAction
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.equivariant_component_strict.base
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.equivariant_component_strict.cancel
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.equivariant_component_strict.groth
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.equivariant_component_strict.injective
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.equivariant_component_strict.invariant
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.equivariant_component_strict.label
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.equivariant_component_strict.lift.api
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.equivariant_component_strict.mul
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.equivariant_component_strict.natural.api
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.equivariant_component_strict.recovery.api
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.equivariant_component_strict.reflect
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.equivariant_component_strict.square
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.equivariant_component_strict.unit
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.equivariant_component_strict.whisker

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite HodgeAtoms.Stack
open scoped Pseudofunctor.StrongTrans Bicategory MonObj
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
local notation "Y(" X ")" => StackOver.ofSlice (X).val (X).property.1 (X).property.2
variable {S : Scheme.{0}} {G : Grp (Over S)}


/-- A strict lift of an action through an inclusion inherits both group laws. -/
theorem restrictDmActionStrict {G : Over S} [GrpObj G] {Z X : StackOver S}
    (f : StackOver.Hom Z X)
    (b : DmStackGroupAction (G := G) Z.X Z.toBase)
    (a : DmStackGroupAction (G := G) X.X X.toBase)
    (hi : ∀ u, Function.Injective (f.left.app u).toFunctor.obj)
    (hf : ∀ u, (f.left.app u).toFunctor.Faithful)
    (s : StackInGroupoids.Hom (groupSchemeActionProduct G Z).X Z.X)
    (hs : s.vcomp f.left = (groupSchemeActionProductMap G f).left.vcomp a.smul) :
    ∃ az : DmStackGroupAction (G := G) Z.X Z.toBase, az.smul = s := by
  let g := groupSchemeActionProductMap G f
  have hw : s.vcomp Z.toBase = (groupSchemeActionProduct G Z).toBase := by
    have w : f.left.vcomp X.toBase = Z.toBase := f.w
    exact (congrArg s.vcomp w.symm).trans
      ((strongTrans_vcomp_assoc _ _ _).symm.trans ((congrArg
        (fun p => Pseudofunctor.StrongTrans.vcomp p X.toBase) hs).trans
        ((strongTrans_vcomp_assoc _ _ _).trans
          ((congrArg g.left.vcomp a.smul_over).trans g.w))))
  let m : StackOver.Hom (groupSchemeActionProduct G Z) Z := Over.homMk s hw
  obtain ⟨u, v⟩ := groupSchemeActionProductMap_projections G m
  refine ⟨{ b with
      smul := s
      smul_over := hw
      actWhisker := (groupSchemeActionProductMap G m).left
      actWhisker_fst := u
      actWhisker_snd := v
      one_smul := ?_
      mul_smul := ?_ }, rfl⟩
  · apply cancelStrongTransOfInjective (A := Z.X) (B := Z.X) (C := X.X) f.left hi hf
    rw [strongTrans_vcomp_assoc, hs, ← strongTrans_vcomp_assoc, strictActionUnitLaw f b a,
      strongTrans_vcomp_assoc, a.one_smul]
    exact (Category.comp_id (obj := StackInGroupoids) f.left).trans
      (Category.id_comp (obj := StackInGroupoids) f.left).symm
  · obtain ⟨t, ht, ht'⟩ := strictActionMulLaw f b a
    have hwh := strictActionWhisker f a m hs
    apply cancelStrongTransOfInjective (A := tripDom (G := G) Z.toBase) (B := Z.X) (C := X.X) f.left hi hf
    rw [strongTrans_vcomp_assoc, hs, ← strongTrans_vcomp_assoc, ht, strongTrans_vcomp_assoc,
      a.mul_smul, strongTrans_vcomp_assoc _ s, hs, ← strongTrans_vcomp_assoc _ (groupSchemeActionProductMap G f).left a.smul,
      strongTrans_vcomp_assoc b.assoc, hwh, ← strongTrans_vcomp_assoc b.assoc, ht']
    simp only [strongTrans_vcomp_assoc]

/-- The realization condition is equivalent to a translation on the canonical labelled diagrams. -/
theorem strictRecoveryTranslation {X : FppfSliceStack S}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (act : DmStackGroupAction (G := G.X) (Y(X)).X (Y(X)).toBase) :
    DmActionRealizesCoherentAction (X := X) act A ↔
    let proj := groupSchemeActionProjectionPseudofunctor G.X (Y(X))
    let point := Pseudofunctor.CoGrothendieck.map proj ⋙ sliceExtensionTotalComparison X.val
    let moved := Pseudofunctor.CoGrothendieck.map act.smul ⋙ sliceExtensionTotalComparison X.val
    ∃ t : coherentActionRecoveryFunctor A X.property.1 point ⟶
        coherentActionRecoveryFunctor A X.property.1 moved,
      ∀ z, (Pseudofunctor.Grothendieck.forget A.action).IsHomLift
        (singleObjSectionLabel (P := yonedaGrp.obj G) (op z.fiber.snd.1.base)
          (sliceExtensionActionGroupPoint X.property.1 X.property.2 z.base z.fiber)) (t.app (op z)) := by
  rw [dmActionRealizesCoherentAction_iff]
  let proj := groupSchemeActionProjectionPseudofunctor G.X (Y(X))
  let point := Pseudofunctor.CoGrothendieck.map proj ⋙ sliceExtensionTotalComparison X.val
  let moved := Pseudofunctor.CoGrothendieck.map act.smul ⋙ sliceExtensionTotalComparison X.val
  let test := point ⋙ Pseudofunctor.CoGrothendieck.forget X.val
  let L := Pseudofunctor.Grothendieck.forget A.action
  constructor
  · rintro ⟨e₁,e₂,h₁,h₂,i₁,i₂,τ,h₃,h₄,hτ⟩
    obtain ⟨u, hu⟩ := recoveryUnitIso A X.property.1 test e₁ h₁ point i₁ h₃
    obtain ⟨v, hv⟩ := recoveryUnitIso A X.property.1 test e₂ h₂ moved i₂ h₄
    refine ⟨u.inv ≫ τ ≫ v.hom, fun z => ?_⟩
    let l := singleObjSectionLabel (P := yonedaGrp.obj G) (op z.fiber.snd.1.base)
      (sliceExtensionActionGroupPoint X.property.1 X.property.2 z.base z.fiber)
    have h : L.IsHomLift l (τ.app (op z)) :=
      IsHomLift.of_commsq L l _ (Functor.congr_obj h₁ _) (Functor.congr_obj h₂ _) (hτ z)
    let base := (yonedaGrp.obj G).singleObjSection.toFunctor.obj (op (test.obj z))
    have hl : L.IsHomLift (𝟙 base) (u.inv.app (op z)) :=
      @IsHomLift.lift_id_inv _ _ _ _ L base _ _ (u.app (op z)) (hu z)
    have hr : L.IsHomLift (𝟙 base) (v.hom.app (op z)) := hv z
    exact @IsHomLift.comp_lift_id_left _ _ _ _ L _ _ _ _ _ l _
      (@IsHomLift.comp_lift_id_right _ _ _ _ L _ _ _ _ _ l _ h _ hr) _ hl
  · rintro ⟨t, ht⟩
    have hb := strictSmulOverTest (G := G) (X := X) act
    obtain ⟨i₁, hi₁⟩ := coherentActionRecovery_iso A X.property.1 point test rfl
    obtain ⟨i₂, hi₂⟩ := coherentActionRecovery_iso A X.property.1 moved test hb
    exact ⟨_, _, coherentActionRecoveryForgetEq A X.property.1 point test rfl,
      coherentActionRecoveryForgetEq A X.property.1 moved test hb, i₁, i₂, t, hi₁, hi₂,
      fun z => (@IsHomLift.commSq _ _ _ _ L _ _ _ _ _ (t.app (op z)) (ht z)).w⟩

/-- A fully faithful equivariant inclusion reflects the labelled realization of a strict action. -/
theorem strictRecoveryRestrict {Z X : FppfSliceStack S}
    (D : CoherentGroupPresheafAction (yonedaGrp.obj G) Z.val)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (a : D.action ⟶ A.action)
    (ha : ∀ b, (a.app b).toFunctor.Full ∧ (a.app b).toFunctor.Faithful)
    (az : DmStackGroupAction (G := G.X) (Y(Z)).X (Y(Z)).toBase)
    (act : DmStackGroupAction (G := G.X) (Y(X)).X (Y(X)).toBase)
    (hact : DmActionRealizesCoherentAction (X := X) act A)
    (hs : az.smul.vcomp (coherentActionUnderlyingMap G Z D X A a).left =
      (groupSchemeActionProductMap G.X (coherentActionUnderlyingMap G Z D X A a)).left.vcomp act.smul) :
    DmActionRealizesCoherentAction (X := Z) az D := by
  let f := coherentActionUnderlyingMap G Z D X A a
  let r := (groupSchemeActionProductMap G.X f).left
  let P := (groupSchemeActionProduct G.X (Y(Z))).X.toSchPseudofunctor
  let proj := groupSchemeActionProjectionPseudofunctor G.X (Y(Z))
  let point := Pseudofunctor.CoGrothendieck.map proj ⋙ sliceExtensionTotalComparison Z.val
  let moved := Pseudofunctor.CoGrothendieck.map az.smul ⋙ sliceExtensionTotalComparison Z.val
  let F := coherentActionRecoveryFunctor D Z.property.1 point
  let H := coherentActionRecoveryFunctor D Z.property.1 moved
  let R := fun z : P.CoGrothendieckᵒᵖ =>
    (yonedaGrp.obj G).singleObjSection.toFunctor.obj (op z.unop.fiber.snd.1.base)
  let l : ∀ z, R z ⟶ R z := fun z => singleObjSectionLabel (P := yonedaGrp.obj G)
    (op z.unop.fiber.snd.1.base)
    (sliceExtensionActionGroupPoint Z.property.1 Z.property.2 z.unop.base z.unop.fiber)
  obtain ⟨t, ht⟩ := (strictRecoveryTranslation (X := X) A act).mp hact
  have hp := strictRecoverySquare D A a (W := (groupSchemeActionProduct G.X (Y(Z))).X)
    (V := (groupSchemeActionProduct G.X (Y(X))).X) proj
    (groupSchemeActionProjectionPseudofunctor G.X (Y(X))) r
    (groupSchemeActionProductMap_projections G.X f).2.symm
    (recoveryFunctor_vcomp D A a (W := (groupSchemeActionProduct G.X (Y(Z))).X) proj)
  have hq := strictRecoverySquare D A a (W := (groupSchemeActionProduct G.X (Y(Z))).X)
    (V := (groupSchemeActionProduct G.X (Y(X))).X) az.smul act.smul r hs
    (recoveryFunctor_vcomp D A a (W := (groupSchemeActionProduct G.X (Y(Z))).X) az.smul)
  have aux : ∃ τ : F ⋙ Pseudofunctor.Grothendieck.map a ⟶ H ⋙ Pseudofunctor.Grothendieck.map a,
      ∀ z, (Pseudofunctor.Grothendieck.forget A.action).IsHomLift (l z) (τ.app z) := by
    unfold F H point moved proj
    rw [hp, hq]
    refine ⟨Functor.whiskerLeft (Pseudofunctor.CoGrothendieck.map r).op t, fun z => ?_⟩
    have shift {B C : Type 1} [Category.{0} B] [Category.{0} C] (p : C ⥤ B)
        {u v : B} (h : u = v) {m : u ⟶ u} {n : v ⟶ v} (w : HEq m n)
        {x y : C} {φ : x ⟶ y} (hφ : p.IsHomLift m φ) : p.IsHomLift n φ := by
      subst v
      exact eq_of_heq w ▸ hφ
    obtain ⟨he, hlabel⟩ := strictGroupLabelProduct D A a z.unop.base z.unop.fiber
    exact shift _ (congrArg (fun b => (yonedaGrp.obj G).singleObjSection.toFunctor.obj (op b)) he)
      hlabel (ht ((Pseudofunctor.CoGrothendieck.map r).obj z.unop))
  obtain ⟨τ,hτ⟩ := aux
  obtain ⟨t',ht'⟩ := strictRecoveryLift a (grothMapFullyFaithful a ha) F H R l τ hτ
  exact (strictRecoveryTranslation (X := Z) D az).mpr ⟨t', fun z => ht' (op z)⟩

/-- Restriction to unit labels and slice extension preserve objectwise injectivity. -/
theorem coherentActionUnderlyingMap_injective {Z X : FppfSliceStack S}
    (D : CoherentGroupPresheafAction (yonedaGrp.obj G) Z.val)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (a : D.action ⟶ A.action)
    (ha : ∀ b, Function.Injective (a.app b).toFunctor.obj) :
    ∀ b, Function.Injective
      (((coherentActionUnderlyingMap G Z D X A a).left.app b).toFunctor.obj) := by
  rcases Z with ⟨Z, hZ⟩
  rcases X with ⟨X, hX⟩
  rcases D with ⟨D, hD⟩
  rcases A with ⟨A, hA⟩
  change (yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp D = Z at hD
  change (yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.comp A = X at hA
  subst Z X
  rw [coherentActionUnderlyingMap_eq]
  exact ofSliceMap_obj_injective hZ.1 hX.1 hZ.2 hX.2
    ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft a)
    (fun b => ha _)

variable {k : Type} [Field k] {r : ℕ}
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))

/-- A realized action of the split torus restricts to each component with strictly equivariant proper inclusion. -/
theorem exists_equivariantComponent_strict (X : AffineEquivariantDMStack k r)
    (act : DmStackGroupAction (G := (Tgrp).X) X.toStackOver.X X.toStackOver.toBase)
    (hact : DmActionRealizesCoherentAction (X := X.stack) act X.action)
    (c : ConnectedComponents (StackPoints X.toStackOver.X)) :
    ∃ (Z : AffineEquivariantDMStack k r) (a : Z.action.action ⟶ X.action.action),
      let i := coherentActionUnderlyingMap Tgrp Z.stack Z.action X.stack X.action a
      IsStackConnectedComponentInclusion i.left c ∧
      IsProperMorphismDMStacks Z.isDM X.isDM i ∧
      ∃ az : DmStackGroupAction (G := (Tgrp).X) Z.toStackOver.X Z.toStackOver.toBase,
        DmActionRealizesCoherentAction (X := Z.stack) az Z.action ∧
        Nonempty (EquivariantDmStackMorphism Z.toStackOver.X X.toStackOver.X
          Z.toStackOver.toBase X.toStackOver.toBase i.left az act) := by
  obtain ⟨Z, a, hinc, hp, ha, hi, hff, hm⟩ := strictComponentGeometry X c
  let f := coherentActionUnderlyingMap Tgrp Z.stack Z.action X.stack X.action a
  let g := groupSchemeActionProductMap (Tgrp).X f
  let P := groupSchemeActionProduct (Tgrp).X Z.toStackOver
  let p := g.left.vcomp act.smul
  obtain ⟨h₁, h₂⟩ := groupSchemeActionProductMap_projections (Tgrp).X f
  have him : ∀ b x, ∃ y, (f.left.app b).toFunctor.obj y = (p.app b).toFunctor.obj x := by
    rintro ⟨⟨U⟩⟩ x
    apply (hm U _).mpr
    intro t
    refine (component_inv_dm X act U ((g.left.app ⟨op U⟩).toFunctor.obj x) t).trans ?_
    apply (hm U _).mp
    exact ⟨((groupSchemeActionProjectionPseudofunctor (Tgrp).X Z.toStackOver).app
      ⟨op U⟩).toFunctor.obj x, (Functor.congr_obj
        (congrArg (fun u => (u.app ⟨op U⟩).toFunctor) h₂) x).symm⟩
  obtain ⟨s, hs⟩ := strictLiftStrongTrans (A := P.X) (B := Z.toStackOver.X)
    (C := X.toStackOver.X) f.left hff p him
  obtain ⟨az, haz⟩ := restrictDmActionStrict (Z := Z.toStackOver) (X := X.toStackOver)
    f (trivialDmStackGroupAction Tgrp Z.stack) act
    (coherentActionUnderlyingMap_injective Z.action X.action a hi) (fun b => (hff b).2) s hs
  have he : az.smul.vcomp f.left = g.left.vcomp act.smul := by rw [haz]; exact hs
  exact ⟨Z, a, hinc, hp, az, strictRecoveryRestrict (Z := Z.stack) (X := X.stack)
    Z.action X.action a ha az act hact he, ⟨⟨f.w, g.left, h₁, h₂, he⟩⟩⟩

end HodgeAtoms
