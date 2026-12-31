module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.coherent_action_realization.api
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.coherentActionUnderlyingMap
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.coherentActionUnderlyingMap.api
import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_section_functor.naturality.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.component_invariance
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_point_cover.cover
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_immersion.split_torus_connected_fibres
import HodgeAtoms.Nodes.«def».stack_layer.split_torus_over_spec_iso
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.faces_support
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.g
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.pullObj_g

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite HodgeAtoms.Stack Limits
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans Bicategory MonObj

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

variable {k : Type} [Field k] {r : ℕ}

local notation "S" => Spec (CommRingCat.of k)
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
local notation "G0" => (Tgrp).X

/-- An action of a split torus preserves connected components of stack points. -/
theorem component_inv_dm
    (X : AffineEquivariantDMStack k r)
    (act : DmStackGroupAction (G := (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))).X)
      X.toStackOver.X X.toStackOver.toBase)
    (U : Scheme.{0}) (z : (groupSchemeActionProduct
      (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))).X X.toStackOver).X.toSchPseudofunctor.obj ⟨op U⟩)
    (u : U) :
    ConnectedComponents.mk (StackPoints.ofObj (X := X.toStackOver.X)
      ((act.smul.app ⟨op U⟩).toFunctor.obj z) u) =
    ConnectedComponents.mk (StackPoints.ofObj (X := X.toStackOver.X)
      ((groupSchemeActionProjectionPseudofunctor
        (TauCeti.SplitTorus.groupScheme k (ULift (Fin r))).X X.toStackOver).app ⟨op U⟩ |>.toFunctor.obj z) u) := by
  classical
  have hα : ∀ {T : Scheme.{0}} (y : ((schemeOverStack G0).X).toSchPseudofunctor.obj ⟨op T⟩),
      (((schemeOverStack G0).toBase.app ⟨op T⟩).toFunctor.obj y).down.as =
        y.down.as ≫ (G0).hom := by
    intro T y
    show (((schemeStackMap (G0).hom).app ⟨op T⟩).toFunctor.obj y).down.as =
      y.down.as ≫ (G0).hom
    exact schemeStackMap_point_down_as (G0).hom ⟨op T⟩ y
  have hβ : ∀ {T : Scheme.{0}} (y : X.toStackOver.X.toSchPseudofunctor.obj ⟨op T⟩),
      ((X.toStackOver.toBase.app ⟨op T⟩).toFunctor.obj y).down.as =
        SliceExtension.g y := fun y => rfl
  have hdis : ∀ {Tgt T : Scheme.{0}} (p q : (schemeStack Tgt).toSchPseudofunctor.obj ⟨op T⟩),
      p.down.as = q.down.as → p = q := by
    intro Tgt T p q h
    apply ULift.ext
    apply Discrete.ext
    exact h
  have hdisG : ∀ {T : Scheme.{0}}
      (p q : ((schemeOverStack G0).X).toSchPseudofunctor.obj ⟨op T⟩),
      p.down.as = q.down.as → p = q := by
    intro T p q h
    apply ULift.ext
    apply Discrete.ext
    exact h
  have hmk : ∀ {T : Scheme.{0}} (fobj : ((schemeOverStack G0).X).toSchPseudofunctor.obj ⟨op T⟩)
      (sobj : X.toStackOver.X.toSchPseudofunctor.obj ⟨op T⟩),
      fobj.down.as ≫ (G0).hom = SliceExtension.g sobj →
      ∃ w : (groupSchemeActionProduct G0 X.toStackOver).X.toSchPseudofunctor.obj ⟨op T⟩,
        w.fst = fobj ∧ w.snd = sobj := by
    intro T fobj sobj h
    refine ⟨⟨fobj, sobj, eqToIso ?_⟩, rfl, rfl⟩
    apply hdis
    rw [hα, hβ]
    exact h
  -- residue point setup
  let L : Scheme.{0} := Spec (U.residueField u)
  let i : L ⟶ U := U.fromSpecResidueField u
  let s : L := Classical.arbitrary L
  have hit : i s = u := U.fromSpecResidueField_apply u s
  let zL := ((groupSchemeActionProduct G0 X.toStackOver).X.toSchPseudofunctor.map i.op.toLoc).toFunctor.obj z
  let aL : L ⟶ (G0).left := zL.fst.down.as
  let b : L ⟶ S := aL ≫ (G0).hom
  have hb : SliceExtension.g zL.snd = b := by
    have h := Discrete.eq_of_hom zL.iso.hom
    rw [hα, hβ] at h
    exact h.symm
  -- connected pullback family
  let W : Scheme.{0} := pullback (G0).hom b
  let projW : W ⟶ L := pullback.snd (G0).hom b
  let gW : W ⟶ (G0).left := pullback.fst (G0).hom b
  have hgeo : GeometricallyConnected (G0).hom :=
    isSplitTorusOver_geometricallyConnected ⟨ULift (Fin r), inferInstance,
      ⟨(splitTorusOverSpecIso k (ULift (Fin r))).symm⟩⟩
  have hconn : ConnectedSpace W :=
    GeometricallyConnected.geometrically_connectedSpace (f := (G0).hom)
      (K := ↥(U.residueField u)) b _ _ (.of_hasPullback _ _)
  have hfin : Finite (ConnectedComponents (Stack.StackPoints X.toStackOver.X)) :=
    finite_connectedComponents_equivariant X
  let xL := zL.snd
  let xW := (X.toStackOver.X.toSchPseudofunctor.map projW.op.toLoc).toFunctor.obj xL
  have hgW : gW ≫ (G0).hom = SliceExtension.g xW := by
    have h1 : SliceExtension.g xW = projW ≫ SliceExtension.g xL := rfl
    rw [h1, hb]
    exact pullback.condition
  obtain ⟨zW, hzWfst, hzWsnd⟩ := hmk (show ((schemeOverStack G0).X).toSchPseudofunctor.obj ⟨op W⟩ from ⟨⟨gW⟩⟩) xW hgW
  -- objects with prescribed group coordinate over L
  have hza : ∀ (a : L ⟶ (G0).left), a ≫ (G0).hom = b →
      ∃ za : (groupSchemeActionProduct G0 X.toStackOver).X.toSchPseudofunctor.obj ⟨op L⟩,
        za.fst.down.as = a ∧ za.snd = xL := by
    intro a ha
    obtain ⟨za, hf, hs⟩ := hmk (show ((schemeOverStack G0).X).toSchPseudofunctor.obj ⟨op L⟩ from ⟨⟨a⟩⟩) xL (by rw [hb]; exact ha)
    exact ⟨za, by rw [hf], hs⟩
  -- evaluation along a section of W
  have heval : ∀ (a : L ⟶ (G0).left) (ha : a ≫ (G0).hom = b)
      (za : (groupSchemeActionProduct G0 X.toStackOver).X.toSchPseudofunctor.obj ⟨op L⟩),
      za.fst.down.as = a → za.snd = xL →
      ∃ w : W, Stack.StackPoints.ofObj (X := X.toStackOver.X)
          ((act.smul.app ⟨op W⟩).toFunctor.obj zW) w =
        Stack.StackPoints.ofObj (X := X.toStackOver.X)
          ((act.smul.app ⟨op L⟩).toFunctor.obj za) s := by
    intro a ha za hzafst hzasnd
    let f : L ⟶ W := pullback.lift a (𝟙 L) (by rw [Category.id_comp]; exact ha)
    have hfstf : f ≫ gW = a := pullback.lift_fst a (𝟙 L) _
    have hsndf : f ≫ projW = 𝟙 L := pullback.lift_snd a (𝟙 L) _
    refine ⟨f s, ?_⟩
    have hfstiso : (((groupSchemeActionProduct G0 X.toStackOver).X.toSchPseudofunctor.map
        f.op.toLoc).toFunctor.obj zW).fst ≅ za.fst := by
      apply eqToIso
      apply hdisG
      have e : (((groupSchemeActionProduct G0 X.toStackOver).X.toSchPseudofunctor.map
          f.op.toLoc).toFunctor.obj zW).fst.down.as = f ≫ gW := by
        show (((schemeOverStack G0).X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
          zW.fst).down.as = f ≫ gW
        rw [hzWfst]
        rfl
      rw [e, hfstf]
      exact hzafst.symm
    have hsndiso : (((groupSchemeActionProduct G0 X.toStackOver).X.toSchPseudofunctor.map
        f.op.toLoc).toFunctor.obj zW).snd ≅ za.snd := by
      have e1 : ((X.toStackOver.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj xW) ≅
          ((X.toStackOver.X.toSchPseudofunctor.map (f ≫ projW).op.toLoc).toFunctor.obj xL) :=
        ((Cat.Hom.toNatIso (X.toStackOver.X.toSchPseudofunctor.mapComp
          projW.op.toLoc f.op.toLoc)).app xL).symm
      have e2 : ((X.toStackOver.X.toSchPseudofunctor.map (f ≫ projW).op.toLoc).toFunctor.obj xL) ≅
          xL :=
        eqToIso (congrArg (fun g : L ⟶ L =>
          (X.toStackOver.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj xL) hsndf) ≪≫
          (Cat.Hom.toNatIso (X.toStackOver.X.toSchPseudofunctor.mapId ⟨op L⟩)).app xL
      have e3 : (((groupSchemeActionProduct G0 X.toStackOver).X.toSchPseudofunctor.map
          f.op.toLoc).toFunctor.obj zW).snd =
          (X.toStackOver.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj xW := by
        show (X.toStackOver.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj zW.snd = _
        rw [hzWsnd]
      exact eqToIso e3 ≪≫ e1 ≪≫ e2 ≪≫ eqToIso hzasnd.symm
    have hiso : ((groupSchemeActionProduct G0 X.toStackOver).X.toSchPseudofunctor.map
        f.op.toLoc).toFunctor.obj zW ≅ za :=
      CategoricalPullback.mkIso hfstiso hsndiso (by exact Discrete.hom_eq)
    have hnatiso : (act.smul.app ⟨op L⟩).toFunctor.obj
        (((groupSchemeActionProduct G0 X.toStackOver).X.toSchPseudofunctor.map
          f.op.toLoc).toFunctor.obj zW) ≅
        (X.toStackOver.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
          ((act.smul.app ⟨op W⟩).toFunctor.obj zW) :=
      (Cat.Hom.toNatIso (act.smul.naturality f.op.toLoc)).app zW
    calc Stack.StackPoints.ofObj (X := X.toStackOver.X)
          ((act.smul.app ⟨op W⟩).toFunctor.obj zW) (f s)
        = Stack.StackPoints.ofObj (X := X.toStackOver.X)
          ((X.toStackOver.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
            ((act.smul.app ⟨op W⟩).toFunctor.obj zW)) s :=
          (Stack.ofObj_map f _ s).symm
      _ = Stack.StackPoints.ofObj (X := X.toStackOver.X)
          ((act.smul.app ⟨op L⟩).toFunctor.obj
            (((groupSchemeActionProduct G0 X.toStackOver).X.toSchPseudofunctor.map
              f.op.toLoc).toFunctor.obj zW)) s :=
          stackPoints_ofObj_eq_of_iso hnatiso.symm s
      _ = Stack.StackPoints.ofObj (X := X.toStackOver.X)
          ((act.smul.app ⟨op L⟩).toFunctor.obj za) s :=
          stackPoints_ofObj_eq_of_iso (((act.smul.app ⟨op L⟩).toFunctor).mapIso hiso) s
  -- pointwise unit laws of the DM action
  have hunit_fst : ∀ y : X.toStackOver.X.toSchPseudofunctor.obj ⟨op L⟩,
      ((act.unitMap.app ⟨op L⟩).toFunctor.obj y).fst.down.as =
        SliceExtension.g y ≫ (Over.forget S).map (η[G0]) := by
    intro y
    have h := congrArg (fun τ : StackInGroupoids.Hom X.toStackOver.X (schemeStack (G0).left) =>
      ((τ.app ⟨op L⟩).toFunctor.obj y).down.as) act.unitMap_fst
    have h2 : ((act.unitMap.app ⟨op L⟩).toFunctor.obj y).fst.down.as =
        (((schemeStackMap ((Over.forget S).map (η[G0]))).app ⟨op L⟩).toFunctor.obj
          ((X.toStackOver.toBase.app ⟨op L⟩).toFunctor.obj y)).down.as := h
    rw [schemeStackMap_point_down_as, hβ] at h2
    exact h2
  have hunit_snd : ∀ y : X.toStackOver.X.toSchPseudofunctor.obj ⟨op L⟩,
      ((act.unitMap.app ⟨op L⟩).toFunctor.obj y).snd = y := by
    intro y
    have h := congrArg (fun τ : StackInGroupoids.Hom X.toStackOver.X X.toStackOver.X =>
      (τ.app ⟨op L⟩).toFunctor.obj y) act.unitMap_snd
    exact h
  have hone : ∀ y : X.toStackOver.X.toSchPseudofunctor.obj ⟨op L⟩,
      (act.smul.app ⟨op L⟩).toFunctor.obj ((act.unitMap.app ⟨op L⟩).toFunctor.obj y) = y := by
    intro y
    have h := congrArg (fun τ : StackInGroupoids.Hom X.toStackOver.X X.toStackOver.X =>
      (τ.app ⟨op L⟩).toFunctor.obj y) act.one_smul
    exact h
  -- the two evaluations
  obtain ⟨zaA, hzaAfst, hzaAsnd⟩ := hza aL rfl
  obtain ⟨wA, hwA⟩ := heval aL rfl zaA hzaAfst hzaAsnd
  let a1 : L ⟶ (G0).left := b ≫ (Over.forget S).map (η[G0])
  have ha1 : a1 ≫ (G0).hom = b := by
    have hw : (Over.forget S).map (η[G0]) ≫ (G0).hom = 𝟙 S := (η[G0]).w
    show (b ≫ (Over.forget S).map (η[G0])) ≫ (G0).hom = b
    rw [Category.assoc, hw, Category.comp_id]
  obtain ⟨za1, hza1fst, hza1snd⟩ := hza a1 ha1
  obtain ⟨w1, hw1⟩ := heval a1 ha1 za1 hza1fst hza1snd
  have hcc := cc_mk_ofObj_eq_of_connected (Y := X.toStackOver.X)
    ((act.smul.app ⟨op W⟩).toFunctor.obj zW) wA w1
  rw [hwA, hw1] at hcc
  -- identify the given-element evaluation with the action at u
  have hA : ConnectedComponents.mk (Stack.StackPoints.ofObj (X := X.toStackOver.X)
        ((act.smul.app ⟨op L⟩).toFunctor.obj zaA) s) =
      ConnectedComponents.mk (Stack.StackPoints.ofObj (X := X.toStackOver.X)
        ((act.smul.app ⟨op U⟩).toFunctor.obj z) u) := by
    have hisoA : zaA ≅ zL :=
      CategoricalPullback.mkIso (eqToIso (hdisG _ _ hzaAfst)) (eqToIso hzaAsnd)
        (by exact Discrete.hom_eq)
    have hnatA : (act.smul.app ⟨op L⟩).toFunctor.obj zL ≅
        (X.toStackOver.X.toSchPseudofunctor.map i.op.toLoc).toFunctor.obj
          ((act.smul.app ⟨op U⟩).toFunctor.obj z) :=
      (Cat.Hom.toNatIso (act.smul.naturality i.op.toLoc)).app z
    calc ConnectedComponents.mk (Stack.StackPoints.ofObj (X := X.toStackOver.X)
          ((act.smul.app ⟨op L⟩).toFunctor.obj zaA) s)
        = ConnectedComponents.mk (Stack.StackPoints.ofObj (X := X.toStackOver.X)
          ((act.smul.app ⟨op L⟩).toFunctor.obj zL) s) :=
          congrArg ConnectedComponents.mk (stackPoints_ofObj_eq_of_iso
            (((act.smul.app ⟨op L⟩).toFunctor).mapIso hisoA) s)
      _ = ConnectedComponents.mk (Stack.StackPoints.ofObj (X := X.toStackOver.X)
          ((X.toStackOver.X.toSchPseudofunctor.map i.op.toLoc).toFunctor.obj
            ((act.smul.app ⟨op U⟩).toFunctor.obj z)) s) :=
          congrArg ConnectedComponents.mk (stackPoints_ofObj_eq_of_iso hnatA s)
      _ = ConnectedComponents.mk (Stack.StackPoints.ofObj (X := X.toStackOver.X)
          ((act.smul.app ⟨op U⟩).toFunctor.obj z) u) := by
          rw [Stack.ofObj_map, hit]
  -- identify the unit evaluation with the projection at u
  have h1 : ConnectedComponents.mk (Stack.StackPoints.ofObj (X := X.toStackOver.X)
        ((act.smul.app ⟨op L⟩).toFunctor.obj za1) s) =
      ConnectedComponents.mk (Stack.StackPoints.ofObj (X := X.toStackOver.X)
        ((groupSchemeActionProjectionPseudofunctor G0 X.toStackOver).app ⟨op U⟩ |>.toFunctor.obj z) u) := by
    have hiso1 : za1 ≅ (act.unitMap.app ⟨op L⟩).toFunctor.obj xL :=
      CategoricalPullback.mkIso
        (eqToIso (hdisG _ _ (by
          rw [hza1fst, hunit_fst]
          exact congrArg (· ≫ (Over.forget S).map (η[G0])) hb.symm)))
        (eqToIso (by rw [hza1snd, hunit_snd]))
        (by exact Discrete.hom_eq)
    have hnat1 : xL ≅ (X.toStackOver.X.toSchPseudofunctor.map i.op.toLoc).toFunctor.obj
        (((groupSchemeActionProjectionPseudofunctor G0 X.toStackOver).app ⟨op U⟩).toFunctor.obj z) :=
      (Cat.Hom.toNatIso ((groupSchemeActionProjectionPseudofunctor G0
        X.toStackOver).naturality i.op.toLoc)).app z
    calc ConnectedComponents.mk (Stack.StackPoints.ofObj (X := X.toStackOver.X)
          ((act.smul.app ⟨op L⟩).toFunctor.obj za1) s)
        = ConnectedComponents.mk (Stack.StackPoints.ofObj (X := X.toStackOver.X) xL s) :=
          congrArg ConnectedComponents.mk (stackPoints_ofObj_eq_of_iso
            ((((act.smul.app ⟨op L⟩).toFunctor).mapIso hiso1) ≪≫ eqToIso (hone xL)) s)
      _ = ConnectedComponents.mk (Stack.StackPoints.ofObj (X := X.toStackOver.X)
          ((X.toStackOver.X.toSchPseudofunctor.map i.op.toLoc).toFunctor.obj
            (((groupSchemeActionProjectionPseudofunctor G0 X.toStackOver).app
              ⟨op U⟩).toFunctor.obj z)) s) :=
          congrArg ConnectedComponents.mk (stackPoints_ofObj_eq_of_iso hnat1 s)
      _ = ConnectedComponents.mk (Stack.StackPoints.ofObj (X := X.toStackOver.X)
          ((groupSchemeActionProjectionPseudofunctor G0 X.toStackOver).app ⟨op U⟩ |>.toFunctor.obj z) u) := by
          rw [Stack.ofObj_map, hit]
  exact hA.symm.trans (hcc.trans h1)

end HodgeAtoms
