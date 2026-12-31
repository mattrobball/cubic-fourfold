module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Field.Defs
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.localized_rank_locus_chow_decomposition.open_image
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.localized_rank_locus_chow_decomposition.atlas_lift
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.rank_locus.rank_eq
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.rank_locus.exists
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.rank_locus.restriction.open_quotient
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.mixed_quotient_square
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
public import HodgeAtoms.Nodes.«def».chow.stack_points_empty_of_no_geometric_point
public import HodgeAtoms.Nodes.«def».stack_layer.spec_of_field
public import HodgeAtoms.Nodes.«def».stack_layer.spec_of_field.api
public import HodgeAtoms.Nodes.«def».chow.equivariant_chern_operations_compatible.rank_bound
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.AffineEquivariantDMStack
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map_public.stackActionQuotientMap
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.stackActionMixedQuotientMapAlong
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_equivariant_chow_group_public.mixed
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_atlas_map
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.rank_locus.torsor_equivariant_iso
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r : ℕ}
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))

/-- Rank of the pullback of a stack module along a stack morphism, evaluated at an object
over a test scheme, agrees with the rank of the original module at its image. -/
lemma rank_pullback_along_map_apply {Z Y : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom Z Y) (N : StackFiniteLocallyFreeModule Y)
    (T : Scheme.{u}) (x : Z.toSchPseudofunctor.obj ⟨op T⟩) (t : T) :
    ((stackFiniteLocallyFree_pullback p N).pullback ⟨T, x⟩).rank t =
      (N.pullback ⟨T, (p.app ⟨op T⟩).toFunctor.obj x⟩).rank t := by
  rfl

/-- On objects over a test scheme, the quotient of a rank locus consists precisely of the
objects whose pullback of `N` has rank `s` at every point. -/
theorem EquivariantRankLocus.quotient_mem_iff {F : AffineEquivariantDMStack k r}
    {N : StackFiniteLocallyFreeModule (stackActionQuotient Tgrp F.stack F.action).X} {s : ℕ}
    (L : EquivariantRankLocus F N s) (T : Scheme.{u})
    (b : (stackActionQuotient Tgrp F.stack F.action).X.toSchPseudofunctor.obj ⟨op T⟩) :
    (∃ a, Nonempty (((equivariantQuotientMap L.locus F L.inclusion).app ⟨op T⟩).toFunctor.obj a ≅
      b)) ↔ ∀ t : T, (N.pullback ⟨T, b⟩).rank t = s := by
  let QL := (stackActionQuotient Tgrp L.locus.stack L.locus.action).X
  let QF := (stackActionQuotient Tgrp F.stack F.action).X
  let q := equivariantQuotientMap L.locus F L.inclusion
  let atlasF := (stackActionQuotientAtlasMap Tgrp F.stack F.action).left
  constructor
  · rintro ⟨a, ⟨e⟩⟩ t
    have hL := L.rank_eq ⟨T, a⟩ t
    have h1 : ((stackFiniteLocallyFree_pullback q N).pullback ⟨T, a⟩).rank t = s := hL
    have h2 := rank_pullback_along_map_apply q N T a t
    let φ : (⟨T, (q.app ⟨op T⟩).toFunctor.obj a⟩ :
        QF.toSchPseudofunctor.CoGrothendieck) ⟶ ⟨T, b⟩ :=
      ⟨𝟙 T, e.hom ≫ ((QF.toSchPseudofunctor.mapId ⟨op T⟩).inv.toNatTrans.app b)⟩
    have hφt : φ.base t = t := by simp [φ]
    calc
      (N.pullback ⟨T, b⟩).rank t
          = (N.pullback ⟨T, (q.app ⟨op T⟩).toFunctor.obj a⟩).rank (φ.base t) :=
            (stackFiniteLocallyFree_rank_hom N φ t).symm
      _ = (N.pullback ⟨T, (q.app ⟨op T⟩).toFunctor.obj a⟩).rank t := by rw [hφt]
      _ = ((stackFiniteLocallyFree_pullback q N).pullback ⟨T, a⟩).rank t := h2.symm
      _ = s := h1
  · intro hrank
    have hi := representableOpenImmersion_equivariantQuotientMap L.inclusion L.isOpen
    obtain ⟨W, hW⟩ := exists_opens_essImage_iff q hi T b
    have hWtop : ∀ t : T, t ∈ W := by
      intro t
      obtain ⟨W', z, ψ, w, hψw⟩ := exists_atlas_lift F ⟨T, b⟩ t
      let y : F.toStackOver.X.toSchPseudofunctor.CoGrothendieck := ⟨W', z⟩
      have hy : ∀ v : W', ((stackFiniteLocallyFree_pullback atlasF N).pullback y).rank v = s := by
        intro v
        exact (rank_pullback_along_map_apply atlasF N W' z v).trans
          ((stackFiniteLocallyFree_rank_hom N ψ v).trans (hrank (ψ.base v)))
      obtain ⟨zL, ⟨eInc⟩⟩ := (L.mem_iff y).mpr hy
      let inclL := (coherentActionUnderlyingMap Tgrp L.locus.stack L.locus.action
        F.stack F.action L.inclusion).left
      obtain ⟨a, ⟨ea0⟩⟩ := exists_quotientMap_atlas_iso L.locus F L.inclusion W' zL
      let ea : (q.app ⟨op W'⟩).toFunctor.obj a ≅
          (atlasF.app ⟨op W'⟩).toFunctor.obj z :=
        ea0 ≪≫ (atlasF.app ⟨op W'⟩).toFunctor.mapIso eInc
      let ePsi : (atlasF.app ⟨op W'⟩).toFunctor.obj z ≅
          (QF.toSchPseudofunctor.map ψ.base.op.toLoc).toFunctor.obj b := by
        letI hG : IsGroupoid (QF.toSchPseudofunctor.obj ⟨op W'⟩) := QF.isGroupoid W'
        exact @asIso _ _ _ _ ψ.fiber (hG.all_isIso ψ.fiber)
      have hmem : ∃ a, Nonempty ((q.app ⟨op W'⟩).toFunctor.obj a ≅
          (QF.toSchPseudofunctor.map ψ.base.op.toLoc).toFunctor.obj b) :=
        ⟨a, ⟨ea ≪≫ ePsi⟩⟩
      have hsub := (hW W' ψ.base).mp hmem
      rw [← hψw]
      exact hsub w
    have hWuniv : W = ⊤ := SetLike.ext fun t => ⟨fun _ => trivial, fun _ => hWtop t⟩
    have hmemId := (hW T (𝟙 T)).mpr (fun v => by
      show v ∈ (W : Set T)
      rw [show W = ⊤ from hWuniv]
      trivial)
    obtain ⟨a, ⟨eid⟩⟩ := hmemId
    refine ⟨a, ⟨eid ≪≫ ?_⟩⟩
    have eMapId : (QF.toSchPseudofunctor.map (𝟙 T).op.toLoc).toFunctor.obj b ≅ b :=
      (Cat.Hom.toNatIso (QF.toSchPseudofunctor.mapId ⟨op T⟩)).app b
    exact eMapId

/-- On the mixed space of a stable pair, the image of the mixed rank locus consists precisely
of the objects where the pullback of `N` has rank `s` at every point. -/
theorem EquivariantRankLocus.mixed_mem_iff {F : AffineEquivariantDMStack k r}
    {N : StackFiniteLocallyFreeModule (stackActionQuotient Tgrp F.stack F.action).X} {s : ℕ}
    (L : EquivariantRankLocus F N s) {v d : ℤ}
    (a : EdidinGrahamStablePair (K := k) r v d) (T : Scheme.{u})
    (x : (a.mixed (stackActionQuotientForget Tgrp F.stack F.action)).X.toSchPseudofunctor.obj
      ⟨op T⟩) :
    (∃ w, Nonempty (((stackActionMixedQuotientMapAlong Tgrp L.locus.stack L.locus.action
      a.classifying F.stack F.action L.inclusion).left.app ⟨op T⟩).toFunctor.obj w ≅ x)) ↔
    ∀ t : T, ((stackFiniteLocallyFree_pullback
      (a.toQuotient (stackActionQuotientForget Tgrp F.stack F.action)).left N).pullback
        ⟨T, x⟩).rank t = s := by
  let qL : StackInGroupoids.Hom
      (a.mixed (stackActionQuotientForget Tgrp L.locus.stack L.locus.action)).X
      (stackActionQuotient Tgrp L.locus.stack L.locus.action).X :=
    (a.toQuotient (stackActionQuotientForget Tgrp L.locus.stack L.locus.action)).left
  let pF : StackInGroupoids.Hom
      (a.mixed (stackActionQuotientForget Tgrp F.stack F.action)).X
      (stackActionQuotient Tgrp F.stack F.action).X :=
    (a.toQuotient (stackActionQuotientForget Tgrp F.stack F.action)).left
  let m : StackInGroupoids.Hom
      (a.mixed (stackActionQuotientForget Tgrp L.locus.stack L.locus.action)).X
      (a.mixed (stackActionQuotientForget Tgrp F.stack F.action)).X :=
    (stackActionMixedQuotientMapAlong Tgrp L.locus.stack L.locus.action a.classifying
      F.stack F.action L.inclusion).left
  have hsq : IsTwoCartesian qL m (equivariantQuotientMap L.locus F L.inclusion) pF :=
    mixedQuotientMap_isTwoCartesian L.locus F L.inclusion a
  obtain ⟨cell, hLift⟩ := hsq.exists_lift_isEquivalence
  let px : (stackActionQuotient Tgrp F.stack F.action).X.toSchPseudofunctor.obj ⟨op T⟩ :=
    (pF.app ⟨op T⟩).toFunctor.obj x
  constructor
  · rintro ⟨w, ⟨e⟩⟩ t
    have hpull := rank_pullback_along_map_apply pF N T x t
    let hcell : ((equivariantQuotientMap L.locus F L.inclusion).app ⟨op T⟩).toFunctor.obj
          ((qL.app ⟨op T⟩).toFunctor.obj w) ≅
        (pF.app ⟨op T⟩).toFunctor.obj ((m.app ⟨op T⟩).toFunctor.obj w) :=
      TauCeti.Stack.twoFiberProduct.liftIso.{u + 1, u}
        (equivariantQuotientMap L.locus F L.inclusion) pF qL m cell ⟨op T⟩ w
    let e2 : ((equivariantQuotientMap L.locus F L.inclusion).app ⟨op T⟩).toFunctor.obj
        ((qL.app ⟨op T⟩).toFunctor.obj w) ≅ px :=
      hcell ≪≫ (pF.app ⟨op T⟩).toFunctor.mapIso e
    have hb := (EquivariantRankLocus.quotient_mem_iff (F := F) (N := N) (s := s)
      L T px).mp ⟨(qL.app ⟨op T⟩).toFunctor.obj w, ⟨e2⟩⟩
    exact hpull.trans (hb t)
  · intro hrank
    have hN : ∀ t : T, (N.pullback ⟨T, px⟩).rank t = s := by
      intro t
      exact (rank_pullback_along_map_apply pF N T x t).symm.trans (hrank t)
    obtain ⟨a', ⟨e'⟩⟩ := (EquivariantRankLocus.quotient_mem_iff (F := F) (N := N) (s := s)
      L T px).mpr hN
    let target : (TauCeti.Stack.twoFiberProduct.{u + 1, u}
      (equivariantQuotientMap L.locus F L.inclusion) pF).obj ⟨op T⟩ := ⟨a', x, e'⟩
    let LiftFun := (TauCeti.Stack.twoFiberProduct.lift.{u + 1, u}
      (equivariantQuotientMap L.locus F L.inclusion) pF qL m cell).app
      ⟨op T⟩ |>.toFunctor
    haveI hEqI : LiftFun.IsEquivalence := hLift (op T)
    have hEss : LiftFun.EssSurj := Functor.IsEquivalence.essSurj
    obtain ⟨w, ⟨eLift⟩⟩ := hEss.mem_essImage target
    refine ⟨w, ⟨?_⟩⟩
    letI hG : IsGroupoid ((a.mixed (stackActionQuotientForget Tgrp F.stack
        F.action)).X.toSchPseudofunctor.obj ⟨op T⟩) :=
      (a.mixed (stackActionQuotientForget Tgrp F.stack F.action)).X.isGroupoid T
    let eW : (m.app ⟨op T⟩).toFunctor.obj w ≅ x :=
      @asIso _ _ _ _ eLift.hom.snd (hG.all_isIso eLift.hom.snd)
    exact eW

/-- Every rank of a finite locally free module occurring at a point of an object of the
quotient stack is realized by a geometric point of the corresponding rank locus. -/
theorem quotient_rank_mem_support (F : AffineEquivariantDMStack k r)
    (N : StackFiniteLocallyFreeModule (stackActionQuotient Tgrp F.stack F.action).X)
    (b : (stackActionQuotient Tgrp F.stack F.action).X.toSchPseudofunctor.CoGrothendieck)
    (t : b.base) : Nonempty (GeometricPoint
      (equivariantRankLocus F N ((N.pullback b).rank t)).locus.toStackOver.X) := by
  classical
  let s := (N.pullback b).rank t
  let L := equivariantRankLocus F N s
  let atlasF := (stackActionQuotientAtlasMap Tgrp F.stack F.action).left
  obtain ⟨W, z, ψ, w, hψw⟩ := exists_atlas_lift F b t
  let y : F.toStackOver.X.toSchPseudofunctor.CoGrothendieck := ⟨W, z⟩
  have hrankw : ((stackFiniteLocallyFree_pullback atlasF N).pullback y).rank w = s := by
    change ((stackFiniteLocallyFree_pullback atlasF N).pullback ⟨W, z⟩).rank w = s
    rw [rank_pullback_along_map_apply atlasF N W z w]
    exact (stackFiniteLocallyFree_rank_hom N ψ w).trans (by rw [hψw])
  let K := W.residueField w
  let g : Spec K ⟶ W := W.fromSpecResidueField w
  let y' : F.toStackOver.X.toSchPseudofunctor.CoGrothendieck :=
    ⟨Spec K, (F.toStackOver.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj z⟩
  have hrankall : ∀ t' : Spec K,
      ((stackFiniteLocallyFree_pullback atlasF N).pullback y').rank t' = s := by
    intro t'
    have h := stackFiniteLocallyFree_rank_hom (stackFiniteLocallyFree_pullback atlasF N)
      (Pseudofunctor.CoGrothendieck.cartesianLift
        (F := F.toStackOver.X.toSchPseudofunctor) z g) t'
    rw [show g t' = w from W.fromSpecResidueField_apply w t'] at h
    exact h.trans hrankw
  obtain ⟨zL, _⟩ := (L.mem_iff y').mpr hrankall
  have hS : IsSpecOfField (Spec K) :=
    IsSpecOfField.ofSpec K (Field.toIsField K)
  let a : StackFieldPoint L.locus.toStackOver.X.toSchPseudofunctor :=
    ⟨Spec K, hS, zL⟩
  have hpts : Nonempty (StackPoints L.locus.toStackOver.X) := ⟨Quot.mk _ a⟩
  by_contra hno
  haveI : IsEmpty (StackPoints L.locus.toStackOver.X) :=
    stackPoints_isEmpty_of_not_nonempty_geometricPoint L.locus.toStackOver.X hno
  exact isEmptyElim hpts.some

end HodgeAtoms.Stack
