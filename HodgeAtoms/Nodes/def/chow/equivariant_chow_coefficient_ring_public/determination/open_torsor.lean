module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_trivial_point
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_equivariant_chow_group_public.mixed
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.coherentActionUnderlyingMap
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.toStackOver
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_scheme
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_character_totspace
import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.scheme_quotient_open_torsor
import HodgeAtoms.Nodes.«def».chow.scheme_action_equivariant_chow_stack
import HodgeAtoms.Nodes.«def».chow.represented_slice_comparison
import HodgeAtoms.Nodes.«def».chow.trivial_action_mixed_stage_projection
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.property_transfer
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_stack_over_dm_ft
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.PureRelativeDimension
import Mathlib.AlgebraicGeometry.AffineSpace

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r : ℕ}

local notation "S" => Spec (CommRingCat.of k)
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))

/-- The free open of a stable pair gives an equivariant stack flat of the expected
pure dimension over the point, with quotient presenting the classifying map. -/
theorem exists_equivariant_open_torsor_over_point {v d : ℤ}
    (a : EdidinGrahamStablePair (K := k) r v d) :
    let Pt := equivariantChowPoint (k := k) r
    ∃ (Y : AffineEquivariantDMStack k r)
      (e : StackOver.Hom (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map a.pair.quotient.hom)))
        (stackActionQuotient Tgrp Y.stack Y.action)),
      e.left.IsFiberwiseEquiv ∧
      Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
        (e.left.vcomp (stackActionQuotientForget Tgrp Y.stack Y.action).left) a.classifying.left) ∧
      Y.stack.val = Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj a.pair.torsorObject.E) ∧
      IsFlatMorphismDMStacks (coherentActionUnderlyingMap Tgrp Y.stack Y.action Pt.stack Pt.action
        (equivariantChowToPoint Y)).left ∧
      IsPureRelativeDimensionDMStacks (coherentActionUnderlyingMap Tgrp Y.stack Y.action Pt.stack
        Pt.action (equivariantChowToPoint Y)).left a.pair.dimension := by
  intro Pt
  let := a.pair.action
  let U : Over S := a.pair.openTorsor.E
  have hU : U.hom = a.pair.openTorsor.eps.left ≫
      (AffineSpace (ULift.{u} (Fin a.pair.dimension)) S ↘ S) := a.pair.openTorsor.eps.w.symm
  have : IsOpenImmersion a.pair.openTorsor.eps.left := a.pair.isOpen
  have hsm : SmoothOfRelativeDimension a.pair.dimension
      (AffineSpace (ULift.{u} (Fin a.pair.dimension)) S ↘ S) :=
    AffineSpace.smoothOfRelativeDimension_fin a.pair.dimension
  have : Smooth (AffineSpace (ULift.{u} (Fin a.pair.dimension)) S ↘ S) :=
    ((smoothOfRelativeDimension_iff_smooth_and_pureRelativeDimension _).mp hsm).1
  have : PureRelativeDimension a.pair.dimension
      (AffineSpace (ULift.{u} (Fin a.pair.dimension)) S ↘ S) :=
    ((smoothOfRelativeDimension_iff_smooth_and_pureRelativeDimension _).mp hsm).2
  have : Flat U.hom := by rw [hU]; infer_instance
  have : PureRelativeDimension a.pair.dimension U.hom := by
    rw [hU]; exact PureRelativeDimension.isOpenImmersion_comp _ _
  have : IsSeparated U.hom := by rw [hU]; infer_instance
  have : LocallyOfFiniteType U.hom := by rw [hU]; infer_instance
  have : QuasiCompact U.hom := by
    let V := AffineSpace (ULift.{u} (Fin a.pair.dimension)) S
    have : IsLocallyNoetherian V := LocallyOfFiniteType.isLocallyNoetherian (V ↘ S)
    have : CompactSpace V := QuasiCompact.compactSpace_of_compactSpace (V ↘ S)
    have : AlgebraicGeometry.IsNoetherian V := AlgebraicGeometry.IsNoetherian.mk
    have hn : TopologicalSpace.NoetherianSpace V := AlgebraicGeometry.IsNoetherian.noetherianSpace
    refine ⟨fun _ _ _ => ?_⟩
    exact a.pair.openTorsor.eps.left.isOpenEmbedding.isInducing.isCompact_iff.mpr
      (@TopologicalSpace.NoetherianSpace.isCompact _ _ hn _)
  let : ModObj (Grp.X Tgrp) U := a.pair.torsorObject.act
  obtain ⟨X, A, hX, hA, -⟩ := stackActionQuotient_ofScheme Tgrp U
  let Y : AffineEquivariantDMStack k r := ⟨X, A, representedSliceDMFiniteType U X hX⟩
  obtain ⟨e, he, cell⟩ := quotientStack_openTorsor_equiv Tgrp a.pair.quotient
    a.pair.torsorObject X A hA a.classifying a.classifies
  refine ⟨Y, e, he, cell, hX, ?_⟩
  let PtSch : Over S := Over.mk (𝟙 S)
  let UOver : StackOver S := ⟨schemeStack U.left, schemeStackMap U.hom⟩
  let PtOver : StackOver S := ⟨schemeStack S, schemeStackMap (𝟙 S)⟩
  let π : StackOver.Hom UOver PtOver :=
    Over.homMk (schemeStackMap U.hom) (by
      apply strongTrans_eq_of_pt
      intro T x
      change (x.down.as ≫ U.hom) ≫ 𝟙 S = x.down.as ≫ U.hom
      exact Category.comp_id _)
  obtain ⟨eU, heU⟩ := ofSlice_ofPresheaf_equiv_schemeStack U X.property.1 X.property.2 hX
  obtain ⟨ePt, hePt⟩ := ofSlice_ofPresheaf_equiv_schemeStack PtSch
    Pt.stack.property.1 Pt.stack.property.2
    (Classical.choose_spec (equivariantChowPoint_exists (k := k) r)).1
  let f := coherentActionUnderlyingMap Tgrp Y.stack Y.action Pt.stack Pt.action
    (equivariantChowToPoint Y)
  let u : StackOver.Hom UOver Pt.toStackOver :=
    CategoryStruct.comp (X := UOver.toOver) (Y := Y.toStackOver.toOver)
      (Z := Pt.toStackOver.toOver) eU f
  let w : StackOver.Hom UOver Pt.toStackOver :=
    CategoryStruct.comp (X := UOver.toOver) (Y := PtOver.toOver)
      (Z := Pt.toStackOver.toOver) π ePt
  obtain ⟨i⟩ := stackOver_iso_of_target_equiv_base ePt hePt u w
  have : IsSeparated PtSch.hom := inferInstanceAs (IsSeparated (𝟙 S))
  have : LocallyOfFiniteType PtSch.hom := inferInstanceAs (LocallyOfFiniteType (𝟙 S))
  have : QuasiCompact PtSch.hom := inferInstanceAs (QuasiCompact (𝟙 S))
  exact (flat_pure_of_equiv f π eU.left heU ePt hePt i.hom.as
    (fun V => ⟨i.inv.as.app V, congrArg (fun m => m.as.app V) i.hom_inv_id,
      congrArg (fun m => m.as.app V) i.inv_hom_id⟩)
    (schemeStackOver_dm_ft U) (schemeStackOver_dm_ft PtSch)).2.2 a.pair.dimension
    (schemeStackMap_isFlatMorphismDMStacks (φ := U.hom))
    (schemeStackMap_isPureRelativeDimensionDMStacks (φ := U.hom))

end HodgeAtoms.Stack
