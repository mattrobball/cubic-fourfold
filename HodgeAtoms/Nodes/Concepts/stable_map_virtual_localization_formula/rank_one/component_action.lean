module

import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.component_invariance
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.coherentActionUnderlyingMap
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.coherentActionUnderlyingMap.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.g
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.isoP
import HodgeAtoms.Nodes.«def».chow.virtual_localization.rank_locus.of_slice_helpers
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_point_cover.cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.cone_dimension.conormal_atlas_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.local_saturated_predicates

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack Opposite
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

variable {k : Type} [Field k] {r : ℕ}

local notation "S" => Spec (CommRingCat.of k)
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
local notation "J" => (yonedaGrp.obj Tgrp).singleObjSection.toFunctor.toPseudofunctor

/-- The full substack of families lying in a specified component inherits the coherent action and the inclusion is fully faithful on every fibre. -/
theorem exists_componentAction (X : AffineEquivariantDMStack k r)
    (c : ConnectedComponents (StackPoints X.toStackOver.X)) :
    ∃ (Z : FppfSliceStack S) (D : CoherentGroupPresheafAction (yonedaGrp.obj Tgrp) Z.val)
      (a : D.action ⟶ X.action.action),
      (∀ b, (a.app b).toFunctor.Full ∧ (a.app b).toFunctor.Faithful) ∧
      (∀ b, Function.Injective (a.app b).toFunctor.obj) ∧
      let i := (coherentActionUnderlyingMap Tgrp Z D X.stack X.action a).left
      (∀ b, (i.app b).toFunctor.Full ∧ (i.app b).toFunctor.Faithful) ∧
      ∀ (T : Scheme.{0}) (x : X.toStackOver.X.toSchPseudofunctor.obj ⟨op T⟩),
        (∃ w, (i.app ⟨op T⟩).toFunctor.obj w = x) ↔
          ∀ t : T, ConnectedComponents.mk (StackPoints.ofObj (X := X.toStackOver.X) x t) = c := by
  rcases X with ⟨⟨F, hF⟩, ⟨A, hA⟩, dm⟩
  change (J).comp A = F at hA
  subst F
  let F := (J).comp A
  let X : AffineEquivariantDMStack k r := ⟨⟨F, hF⟩, ⟨A, rfl⟩, dm⟩
  let pred : ∀ U : Over S, ObjectProperty (F.obj ⟨op U⟩) := fun U x =>
    ∀ t : U.left, ConnectedComponents.mk (StackPoints.ofObj (X := X.toStackOver.X)
      (SliceExtension.mk U.hom x) t) = c
  have pull : ∀ {U V : Over S} (f : V ⟶ U) (x : F.obj ⟨op U⟩) (v : V.left),
      StackPoints.ofObj (X := X.toStackOver.X)
        (SliceExtension.mk V.hom ((F.map f.op.toLoc).toFunctor.obj x)) v =
      StackPoints.ofObj (X := X.toStackOver.X) (SliceExtension.mk U.hom x) (f.left v) := by
    intro U V f x v
    exact (stackPoints_ofObj_eq_of_iso (Y := X.toStackOver.X)
      (isoP (F := F) (w₁ := U.hom) f x) v).trans (Stack.ofObj_map f.left _ v)
  have iso : ∀ {U : Over S} {x y : F.obj ⟨op U⟩}, (x ≅ y) → pred U x → pred U y := by
    intro U x y e hx t
    exact (congrArg ConnectedComponents.mk (stackPoints_ofObj_eq_of_iso (Y := X.toStackOver.X)
      (sliceExtension_mk_iso (F := F) (g := U.hom) e) t).symm).trans (hx t)
  let Q : A.ObjectProperty := ⟨fun a => by
    rcases a with ⟨⟨b, ⟨⟩⟩⟩
    exact pred b.unop⟩
  have hQ : Q.IsClosedUnderMapObj := by
    constructor
    rintro ⟨⟨⟨U⟩, ⟨⟩⟩⟩ ⟨⟨⟨V⟩, ⟨⟩⟩⟩ x hx ⟨φ⟩
    let φ₁ := (yonedaGrp.obj Tgrp).singleObjSection.toFunctor.map φ.base
    let φ₂ := singleObjSectionLabel (P := yonedaGrp.obj Tgrp) (op V) φ.fiber
    have hfac : φ = φ₁ ≫ φ₂ := by
      apply Grothendieck.ext
      · dsimp [φ₁, φ₂]
        simp only [Category.id_comp]
        exact (Category.id_comp _).symm
      · exact (Category.comp_id _).symm
    have e : (A.map ⟨φ⟩).toFunctor.obj x ≅
        (A.map ⟨φ₂⟩).toFunctor.obj ((A.map ⟨φ₁⟩).toFunctor.obj x) :=
      eqToIso (congrArg (fun ψ => (A.map ⟨ψ⟩).toFunctor.obj x) hfac) ≪≫
        (Cat.Hom.toNatIso (A.mapComp ⟨φ₁⟩ ⟨φ₂⟩)).app x
    apply iso (U := V) e.symm
    exact component_inv_coherent X c V ⟨φ₂⟩ rfl ((A.map ⟨φ₁⟩).toFunctor.obj x)
      (fun v => (congrArg ConnectedComponents.mk (pull φ.base.unop x v)).trans (hx _))
  let R : F.ObjectProperty := ⟨fun a => pred a.as.unop⟩
  have hR : R.IsClosedUnderMapObj :=
    ⟨fun {_ _ x} hx f v => (congrArg ConnectedComponents.mk (pull f.as.unop x v)).trans (hx _)⟩
  have hIso : R.IsClosedUnderIsomorphisms :=
    ⟨fun a => ⟨fun e hx => iso (U := a.as.unop) e hx⟩⟩
  have hstack : F.IsStack (Scheme.fppfTopology.over S) := hF.2
  have hloc : SmoothArtin.IsLocalObjectProperty (Scheme.fppfTopology.over S) R := by
    intro U x D hD hx t
    have hle : Scheme.fppfTopology.{0} ≤ Scheme.jointlySurjectiveTopology := by
      rw [Scheme.jointlySurjectiveTopology_eq_toGrothendieck_jointlySurjectivePretopology]
      change Scheme.fppfPrecoverage.toGrothendieck ≤
        Scheme.jointlySurjectivePrecoverage.toPretopology.toGrothendieck
      rw [Precoverage.toGrothendieck_toPretopology_eq_toGrothendieck]
      exact Precoverage.toGrothendieck_mono
        (show Scheme.fppfPrecoverage ≤ Scheme.jointlySurjectivePrecoverage from inf_le_left)
    have hbase : Sieve.functorPushforward (Over.forget S) D ∈ Scheme.fppfTopology U.left := hD
    obtain ⟨_, _, ⟨V, f, u, hf, hu⟩, v, hv⟩ :=
      Scheme.mem_jointlySurjectiveTopology_iff_jointlySurjectivePretopology.mp (hle _ hbase) t
    rw [hu] at hv
    have he : f.left (u v) = t := hv
    exact (congrArg ConnectedComponents.mk ((congrArg
      (StackPoints.ofObj (X := X.toStackOver.X) (SliceExtension.mk U.hom x)) he.symm).trans
      (pull f x (u v)).symm)).trans (hx f hf (u v))
  let L := (J).comp Q.fullsubcategory
  have hg : ∀ U : (Over S)ᵒᵖ, IsGroupoid (L.obj ⟨U⟩) := by
    intro U
    have : IsGroupoid (A.obj ((J).obj ⟨U⟩)) := hF.1 U
    change IsGroupoid (Q.prop ((J).obj ⟨U⟩)).FullSubcategory
    infer_instance
  have hs : L.IsStack (Scheme.fppfTopology.over S) :=
    (SmoothArtin.fullsubcategory_isStack_iff _ hF.1 R).mpr hloc
  let Z : FppfSliceStack S := ⟨L, hg, hs⟩
  let D : CoherentGroupPresheafAction (yonedaGrp.obj Tgrp) L := ⟨Q.fullsubcategory, rfl⟩
  let α : L ⟶ F := (J).whiskerLeft Q.ι
  refine ⟨Z, D, Q.ι, fun b => ⟨ObjectProperty.full_ι _, ObjectProperty.faithful_ι _⟩,
    fun b x y h => ?_, ?_⟩
  · change (x : (Q.prop b).FullSubcategory).obj = y.obj at h
    exact ObjectProperty.FullSubcategory.ext h
  dsimp only
  rw [coherentActionUnderlyingMap_eq]
  obtain ⟨e, -⟩ := StackOver.ofSliceMap_comparison hg hF.1 hs hF.2 α
  constructor
  · intro b
    exact ⟨ofSlice_map_full _ _ _ _ α (fun _ => ObjectProperty.full_ι _) _ e b.as,
      ofSlice_map_faithful _ _ _ _ α (fun _ => ObjectProperty.faithful_ι _) _ e b.as⟩
  · intro T x
    constructor
    · rintro ⟨w, rfl⟩
      rw [← SliceExtension.mk_eta w, StackOver.ofSliceMap_app_mk]
      exact ((SliceExtension.base_eq w).symm ▸ w.1.fiber :
        L.obj ⟨op (Over.mk (SliceExtension.g w))⟩).property
    · intro hx
      let g := SliceExtension.g x
      let y : F.obj ⟨op (Over.mk g)⟩ := (SliceExtension.base_eq x).symm ▸ x.1.fiber
      have hy : SliceExtension.mk g y = x := SliceExtension.mk_eta x
      have hm : pred (Over.mk g) y := by
        intro t
        exact (congrArg ConnectedComponents.mk
          (congrArg (fun z => StackPoints.ofObj (X := X.toStackOver.X) z t) hy)).trans (hx t)
      refine ⟨SliceExtension.mk (F := L) g ⟨y, hm⟩, ?_⟩
      rw [StackOver.ofSliceMap_app_mk]
      exact hy

end HodgeAtoms
