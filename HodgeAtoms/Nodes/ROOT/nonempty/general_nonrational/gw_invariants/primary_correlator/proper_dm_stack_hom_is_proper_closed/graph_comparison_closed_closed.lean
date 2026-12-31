module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.str_app
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.str
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api
import HodgeAtoms.Nodes.«def».stack_layer.points.basic
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map
import HodgeAtoms.Nodes.«def».stack_layer.universally_closed_space_hom.api.isClosedMap_of_uc
import HodgeAtoms.Nodes.«def».chow.stack_points.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.isom_space
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
import TauCeti.CategoryTheory.Sites.Descent.Discrete
import TauCeti.AlgebraicGeometry.Stack.Yoneda
import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
import HodgeAtoms.Nodes.«def».chow.stack_points.api
import HodgeAtoms.Nodes.«def».chow.stack_points.rel_trans
import HodgeAtoms.Nodes.«def».chow.stack_points_topology
import HodgeAtoms.Nodes.«def».chow.stack_point_of_object.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofObj_app_schemeMap
import HodgeAtoms.Nodes.«def».chow.stack_closed_substack_mem_of_reduced_points.point_compatibility
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.point_trans_public.pointTrans
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.instSubsingletonHom_CategoryObjLocallyDiscreteOppositeCatPre
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.qc_uc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.alg_space_pushforward_principal_divisor_dim_drop.generic_fibre_coefficient_eq_degree.basis_weight.reduced_image_horizontal_point_exists
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

private lemma schemePointHomeomorph (U : Scheme.{u}) :
    ∃ e : ↥U ≃ₜ Points (yoneda.obj U), ∀ s, e s = schemePoint U s := by
  have hfield : ∀ {L : Scheme.{u}}, IsSpecOfField L → Subsingleton L ∧ Nonempty L := by
    intro L hL
    obtain ⟨K, hK, ⟨eK⟩⟩ := hL
    let _ := hK.toField
    let e : L ≅ Spec (CommRingCat.of K) := eK
    refine ⟨⟨fun x y => ?_⟩, ⟨e.inv default⟩⟩
    rw [← Scheme.hom_inv_apply e x, ← Scheme.hom_inv_apply e y,
      Subsingleton.elim (e.hom x) (e.hom y)]
  let morOf : ∀ (a : FieldPoint (yoneda.obj U)), a.S ⟶ U := fun a => a.x
  let invFun : Points (yoneda.obj U) → ↥U :=
    Points.lift (fun a => letI := (hfield a.isSpecOfField).2; morOf a (Classical.arbitrary _)) (by
      rintro a b ⟨L, hL, i, j, hij⟩
      obtain ⟨hsub, hne⟩ := hfield hL
      obtain ⟨hsuba, _⟩ := hfield a.isSpecOfField
      obtain ⟨hsubb, _⟩ := hfield b.isSpecOfField
      letI := hne
      letI := hsuba
      letI := hsubb
      have hmor : i ≫ morOf a = j ≫ morOf b :=
        congrArg (fun z : (yoneda.obj U).obj (Opposite.op L) => (z : L ⟶ U)) hij
      calc morOf a (Classical.arbitrary a.S)
          = (i ≫ morOf a) (Classical.arbitrary L) := by
            have h1 : (Classical.arbitrary a.S) = i (Classical.arbitrary L) :=
              Subsingleton.elim _ _
            rw [h1]
            rfl
        _ = (j ≫ morOf b) (Classical.arbitrary L) := by rw [hmor]
        _ = morOf b (Classical.arbitrary b.S) := by
            have h2 : (Classical.arbitrary b.S) = j (Classical.arbitrary L) :=
              Subsingleton.elim _ _
            rw [h2]
            rfl)
  have hleft : Function.LeftInverse invFun (schemePoint U) := by
    intro s
    rw [schemePoint_eq]
    show Points.lift _ _ (Points.mk _) = s
    rw [Points.lift_mk]
    exact Scheme.fromSpecResidueField_apply _ _
  have hright : Function.RightInverse invFun (schemePoint U) := by
    intro x
    induction x using Points.ind with
    | mk a =>
      obtain ⟨K, hK, ⟨eK⟩⟩ := a.isSpecOfField
      let _ := hK.toField
      let e : a.S ≅ Spec (CommRingCat.of K) := eK
      let f : Spec (CommRingCat.of K) ⟶ U := e.inv ≫ morOf a
      obtain ⟨hsuba, hnea⟩ := hfield a.isSpecOfField
      letI := hnea
      letI := hsuba
      have h1 : invFun (Points.mk a) = morOf a (Classical.arbitrary _) := by
        show Points.lift _ _ (Points.mk a) = _
        simp only [Points.lift_mk]
      rw [h1]
      set u : ↥U := morOf a (Classical.arbitrary _) with hu
      have hu2 : u = f (IsLocalRing.closedPoint K) := by
        have h1 : (Classical.arbitrary a.S) = e.inv (IsLocalRing.closedPoint K) :=
          Subsingleton.elim _ _
        show morOf a _ = (e.inv ≫ morOf a) _
        rw [h1]
        rfl
      rw [hu2]
      apply Points.sound
      refine ⟨a.S, a.isSpecOfField, e.hom ≫ Spec.map (AlgebraicGeometry.Scheme.descResidueField (AlgebraicGeometry.Scheme.stalkClosedPointTo f)),
        𝟙 a.S, ?_⟩
      have hmor : (e.hom ≫ Spec.map (AlgebraicGeometry.Scheme.descResidueField (AlgebraicGeometry.Scheme.stalkClosedPointTo f))) ≫
            U.fromSpecResidueField (f (IsLocalRing.closedPoint K)) = morOf a := by
        calc (e.hom ≫ Spec.map (AlgebraicGeometry.Scheme.descResidueField (AlgebraicGeometry.Scheme.stalkClosedPointTo f))) ≫
              U.fromSpecResidueField (f (IsLocalRing.closedPoint K))
            = e.hom ≫ (Spec.map (AlgebraicGeometry.Scheme.descResidueField (AlgebraicGeometry.Scheme.stalkClosedPointTo f)) ≫
                U.fromSpecResidueField (f (IsLocalRing.closedPoint K))) := Category.assoc _ _ _
          _ = e.hom ≫ f := by
              rw [AlgebraicGeometry.Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField]
          _ = morOf a := by
              show e.hom ≫ e.inv ≫ morOf a = _
              rw [← Category.assoc, e.hom_inv_id, Category.id_comp]
      show (e.hom ≫ Spec.map (AlgebraicGeometry.Scheme.descResidueField (AlgebraicGeometry.Scheme.stalkClosedPointTo f))) ≫
          U.fromSpecResidueField (f (IsLocalRing.closedPoint K)) = 𝟙 a.S ≫ morOf a
      rw [Category.id_comp]
      exact hmor
  have hform : ∀ (W : Scheme.{u}) (u : yoneda.obj W ⟶ yoneda.obj U) (y : W),
      Points.map u (schemePoint W y) = schemePoint U ((yoneda.preimage u) y) := by
    intro W u y
    have hu : u.app (Opposite.op (Spec (W.residueField y))) (W.fromSpecResidueField y) =
        W.fromSpecResidueField y ≫ yoneda.preimage u := by
      have h1 : (yoneda.map (yoneda.preimage u)).app
            (Opposite.op (Spec (W.residueField y))) (W.fromSpecResidueField y) =
          W.fromSpecResidueField y ≫ yoneda.preimage u := rfl
      rwa [yoneda.map_preimage] at h1
    show Points.map u (Points.mk ⟨Spec (W.residueField y),
        ⟨W.residueField y, Field.toIsField _, ⟨Iso.refl _⟩⟩, W.fromSpecResidueField y⟩) = _
    rw [Points.map_mk, hu]
    apply Eq.symm
    apply Points.sound
    refine ⟨Spec (W.residueField y), ⟨W.residueField y, Field.toIsField _, ⟨Iso.refl _⟩⟩,
      Spec.map ((yoneda.preimage u).residueFieldMap y), 𝟙 _, ?_⟩
    show Spec.map ((yoneda.preimage u).residueFieldMap y) ≫
        U.fromSpecResidueField ((yoneda.preimage u) y) =
      𝟙 _ ≫ W.fromSpecResidueField y ≫ yoneda.preimage u
    rw [Category.id_comp]
    exact AlgebraicGeometry.Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField (yoneda.preimage u) y
  have htop : (inferInstance : TopologicalSpace (Points (yoneda.obj U))) =
      TopologicalSpace.coinduced (schemePoint U) inferInstance := by
    show (⨆ (W : Scheme.{u}) (u : yoneda.obj W ⟶ yoneda.obj U),
        TopologicalSpace.coinduced (fun y : W => Points.map u (schemePoint W y))
          inferInstance) = _
    apply le_antisymm
    · apply iSup_le
      intro W
      apply iSup_le
      intro u
      have hfun : (fun y : W => Points.map u (schemePoint W y)) =
          schemePoint U ∘ (yoneda.preimage u) := funext fun y => hform W u y
      rw [hfun]
      exact (coinduced_compose).symm.le.trans
          (coinduced_mono
            (continuous_iff_coinduced_le.mp (yoneda.preimage u).continuous))
    · calc TopologicalSpace.coinduced (schemePoint U) inferInstance
          = TopologicalSpace.coinduced (fun y : U => Points.map (𝟙 _) (schemePoint U y))
              inferInstance := by
            congr 1
            exact (funext fun y => pointsMap_id _ _).symm
        _ ≤ ⨆ u : yoneda.obj U ⟶ yoneda.obj U,
              TopologicalSpace.coinduced (fun y : U => Points.map u (schemePoint U y))
                inferInstance :=
            le_iSup (fun u : yoneda.obj U ⟶ yoneda.obj U =>
              TopologicalSpace.coinduced (fun y : U => Points.map u (schemePoint U y))
                inferInstance) (𝟙 (yoneda.obj U))
        _ ≤ _ := le_iSup (fun W : Scheme.{u} => ⨆ u : yoneda.obj W ⟶ yoneda.obj U,
              TopologicalSpace.coinduced (fun y : W => Points.map u (schemePoint W y))
                inferInstance) U
  have hbij : Function.Bijective (schemePoint U) :=
    ⟨hleft.injective, hright.surjective⟩
  refine ⟨(Equiv.ofBijective (schemePoint U) hbij).toHomeomorphOfContinuousOpen
    (by
      have hc : @Continuous _ _ _ (TopologicalSpace.coinduced (schemePoint U) inferInstance)
          (schemePoint U) := continuous_coinduced_rng
      rwa [← htop] at hc) (by
      intro V hV
      have ho : @IsOpen _ (TopologicalSpace.coinduced (schemePoint U) inferInstance)
          (schemePoint U '' V) := by
        show IsOpen (schemePoint U ⁻¹' (schemePoint U '' V))
        rwa [hleft.injective.preimage_image]
      rwa [← htop] at ho), fun s => rfl⟩

/-- For a test map `u` into the fibre product over the base, the two induced maps to the
separated target `Y` have the same structure morphism, so separatedness provides an algebraic
space representation of their isomorphism space whose projection to `U` is proper. -/
private lemma exists_isomRep_proper_of_testMap {B : Scheme.{u}} {X Y : StackOver B}
    (hY : dmFiniteTypeProperStacks.IsSeparatedStack Y)
    (p : StackOver.Hom X Y) (T : Scheme.{u})
    (t : StackInGroupoids.Hom (schemeStack T) Y.X)
    (U : Scheme.{u})
    (u : StackInGroupoids.Hom (schemeStack U)
      (twoFibreProductStack X.toBase (Pseudofunctor.StrongTrans.vcomp t Y.toBase))) :
    ∃ (R : SpaceRep
        ((u.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} X.toBase
          (Pseudofunctor.StrongTrans.vcomp t Y.toBase))).vcomp p.left)
        ((u.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} X.toBase
          (Pseudofunctor.StrongTrans.vcomp t Y.toBase))).vcomp t)),
      IsProperHom R.isomToBase := by
  classical
  let α := u.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} X.toBase
    (Pseudofunctor.StrongTrans.vcomp t Y.toBase))
  let β := u.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} X.toBase
    (Pseudofunctor.StrongTrans.vcomp t Y.toBase))
  let a := α.vcomp p.left
  let b := β.vcomp t
  have hstr : Y.str ((a.app ⟨op U⟩).toFunctor.obj ⟨⟨𝟙 U⟩⟩) =
      Y.str ((b.app ⟨op U⟩).toFunctor.obj ⟨⟨𝟙 U⟩⟩) := by
    have h1 : Y.str ((a.app ⟨op U⟩).toFunctor.obj ⟨⟨𝟙 U⟩⟩) =
        X.str ((u.app ⟨op U⟩).toFunctor.obj ⟨⟨𝟙 U⟩⟩).fst :=
      StackOver.Hom.str_app p U _
    have h2 : Y.str ((b.app ⟨op U⟩).toFunctor.obj ⟨⟨𝟙 U⟩⟩) =
        pt (yoneda.obj B)
          (((t.vcomp Y.toBase).app ⟨op U⟩).toFunctor.obj
            ((u.app ⟨op U⟩).toFunctor.obj ⟨⟨𝟙 U⟩⟩).snd) := rfl
    rw [h1, h2]
    exact Discrete.eq_of_hom ((u.app ⟨op U⟩).toFunctor.obj ⟨⟨𝟙 U⟩⟩).iso.hom
  obtain ⟨R, -⟩ := (hY.1.diagonal U a).2.2 U b
  exact ⟨R, hY.2 U a b hstr R⟩

/-- Cancelling an isomorphism appended to a composite. -/
private lemma comp_eq_comp_hom_comp_inv {𝒞 : Type*} [Category 𝒞] {A B C D : 𝒞} (f : A ⟶ B)
    (g : B ⟶ C) (e : C ≅ D) : f ≫ g = (f ≫ g ≫ e.hom) ≫ e.inv := by
  simp

set_option maxHeartbeats 1600000 in
/-- A comparison morphism to the fibre product over the base, compatible with both projections,
has closed map on point spaces when the target is a separated algebraic stack over the base. -/
@[blueprint "proper_dm_stack_hom_closed_graph_comparison_closed"]
theorem properDMStack_hom_graphComparison_closed_of_compat {B : Scheme.{u}} {X Y : StackOver B}
    (hY : dmFiniteTypeProperStacks.IsSeparatedStack Y)
    (p : StackOver.Hom X Y) (T : Scheme.{u})
    (t : StackInGroupoids.Hom (schemeStack T) Y.X)
    (L : StackInGroupoids.Hom (twoFibreProductStack p.left t)
      (twoFibreProductStack X.toBase (Pseudofunctor.StrongTrans.vcomp t Y.toBase)))
    (hfst : Nonempty (((show (twoFibreProductStack p.left t).toSchPseudofunctor ⟶
          (twoFibreProductStack X.toBase
            (Pseudofunctor.StrongTrans.vcomp t Y.toBase)).toSchPseudofunctor from L) ≫
        TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} X.toBase (Pseudofunctor.StrongTrans.vcomp t Y.toBase)) ≅
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left t))
    (hsnd : Nonempty (((show (twoFibreProductStack p.left t).toSchPseudofunctor ⟶
          (twoFibreProductStack X.toBase
            (Pseudofunctor.StrongTrans.vcomp t Y.toBase)).toSchPseudofunctor from L) ≫
        TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} X.toBase (Pseudofunctor.StrongTrans.vcomp t Y.toBase)) ≅
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left t)) :
    @IsClosedMap _ _ (dmFiniteTypeProperStacks.pointsTopology _)
      (dmFiniteTypeProperStacks.pointsTopology _) (stackPointsMap L) := by
  classical
  intro C hC
  change @IsClosed _ (StackPoints.instTopologicalSpace _) (stackPointsMap L '' C)
  rw [← isOpen_compl_iff, isOpen_iSup_iff]
  intro U
  rw [isOpen_iSup_iff]
  intro u
  rw [isOpen_coinduced, Set.preimage_compl, isOpen_compl_iff]
  obtain ⟨eU, heU⟩ := schemePointHomeomorph U
  obtain ⟨R, hRproper⟩ := exists_isomRep_proper_of_testMap hY p T t U u
  have hclosedPts : IsClosedMap (Points.map R.isomToBase) :=
    isClosedMap_of_isUniversallyClosedHom _ hRproper.2.2
  obtain ⟨e1⟩ := hfst
  obtain ⟨e2⟩ := hsnd
  -- notation
  let Q := twoFibreProductStack p.left t
  let XBs := twoFibreProductStack X.toBase (Pseudofunctor.StrongTrans.vcomp t Y.toBase)
  let α' := u.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} X.toBase
    (Pseudofunctor.StrongTrans.vcomp t Y.toBase))
  let β' := u.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} X.toBase
    (Pseudofunctor.StrongTrans.vcomp t Y.toBase))
  let a := α'.vcomp p.left
  let b := β'.vcomp t
  let ι := equalizer.ι R.toSource R.toBase
  -- the morphism `h_U ×_{a, Y, b} h_U ⟶ X ×_Y h_T` induced by `α'` and `β'`
  let eΦ : (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} a b ≫ α') ≫ p.left ≅
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} a b ≫ β') ≫ t :=
    Pseudofunctor.StrongTrans.associator _ _ _ ≪≫ TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} a b ≪≫
      (Pseudofunctor.StrongTrans.associator _ _ _).symm
  let Φ : TauCeti.Stack.twoFiberProduct.{u + 1, u} a b ⟶ Q.toSchPseudofunctor :=
    TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} p.left t _ _ eΦ
  let c : ∀ S : Scheme.{u}, R.space.obj (op S) → Q.toSchPseudofunctor.obj ⟨op S⟩ :=
    fun S z => (Φ.app ⟨op S⟩).toFunctor.obj (R.objOf z)
  have hN : ∀ {S S' : Scheme.{u}} (v : S' ⟶ S) (z : R.space.obj (op S)),
      Nonempty (c S' (R.space.map v.op z) ≅
        (Q.toSchPseudofunctor.map v.op.toLoc).toFunctor.obj (c S z)) := by
    intro S S' v z
    exact ⟨(Φ.app ⟨op S'⟩).toFunctor.mapIso ((R.naturality v.op).app
        (show ULift.{u + 1} (Discrete (R.space.obj (op S))) from ⟨⟨z⟩⟩)) ≪≫
      (Cat.Hom.toNatIso (Φ.naturality v.op.toLoc)).app (R.objOf z)⟩
  -- the components of the two compatibilities of `L`
  let e1c : ∀ (S : Scheme.{u})
      (w : CategoricalPullback (p.left.app ⟨op S⟩).toFunctor (t.app ⟨op S⟩).toFunctor),
      ((L.app ⟨op S⟩).toFunctor.obj w).fst ≅ w.fst := fun S w =>
    { hom := (e1.hom.as.app ⟨op S⟩).toNatTrans.app w
      inv := (e1.inv.as.app ⟨op S⟩).toNatTrans.app w
      hom_inv_id := congrArg (fun m => (m.as.app ⟨op S⟩).toNatTrans.app w) e1.hom_inv_id
      inv_hom_id := congrArg (fun m => (m.as.app ⟨op S⟩).toNatTrans.app w) e1.inv_hom_id }
  let e2c : ∀ (S : Scheme.{u})
      (w : CategoricalPullback (p.left.app ⟨op S⟩).toFunctor (t.app ⟨op S⟩).toFunctor),
      ((L.app ⟨op S⟩).toFunctor.obj w).snd ≅ w.snd := fun S w =>
    { hom := (e2.hom.as.app ⟨op S⟩).toNatTrans.app w
      inv := (e2.inv.as.app ⟨op S⟩).toNatTrans.app w
      hom_inv_id := congrArg (fun m => (m.as.app ⟨op S⟩).toNatTrans.app w) e2.hom_inv_id
      inv_hom_id := congrArg (fun m => (m.as.app ⟨op S⟩).toNatTrans.app w) e2.inv_hom_id }
  -- the map from the points of the isomorphism space to the points of `X ×_Y h_T`
  let Ψ : Points R.isomSpace → StackPoints Q :=
    Points.lift (fun fp => StackPoints.mk ⟨fp.S, fp.isSpecOfField, c fp.S (ι.app (op fp.S) fp.x)⟩)
      (by
        rintro fp fp' ⟨M, hM, i, j, hij⟩
        have hr : R.space.map i.op (ι.app (op fp.S) fp.x) =
            R.space.map j.op (ι.app (op fp'.S) fp'.x) := by
          have h' : ι.app (op M) (((equalizer R.toSource R.toBase).map i.op) fp.x) =
              ι.app (op M) (((equalizer R.toSource R.toBase).map j.op) fp'.x) :=
            congrArg (ι.app (op M)) hij
          rwa [ι.naturality_apply i.op fp.x, ι.naturality_apply j.op fp'.x] at h'
        obtain ⟨f1⟩ := hN i (ι.app (op fp.S) fp.x)
        obtain ⟨f2⟩ := hN j (ι.app (op fp'.S) fp'.x)
        exact StackPoints.mk_eq_of_pullback_iso _ _ hM i j
          (f1.symm ≪≫ eqToIso (congrArg (c M) hr) ≪≫ f2))
  have hΨcont : Continuous Ψ := by
    refine continuous_iSup_dom.2 fun W => continuous_iSup_dom.2 fun w => ?_
    rw [continuous_coinduced_dom]
    let z : R.space.obj (op W) := ι.app (op W) (yonedaEquiv w)
    have hfun : (Ψ ∘ fun y : W => Points.map w (schemePoint W y)) =
        StackPoints.ofObj (c W z) := by
      funext y
      have hw : w.app (op (Spec (W.residueField y))) (W.fromSpecResidueField y) =
          R.isomSpace.map (W.fromSpecResidueField y).op (yonedaEquiv w) := by
        rw [yonedaEquiv_apply, ← NatTrans.naturality_apply]
        simp
      have hz : ι.app _ (w.app (op (Spec (W.residueField y))) (W.fromSpecResidueField y)) =
          R.space.map (W.fromSpecResidueField y).op z := by
        rw [hw]
        exact ι.naturality_apply _ _
      obtain ⟨f1⟩ := hN (W.fromSpecResidueField y) z
      rw [Function.comp_apply, schemePoint_eq, Points.map_mk, StackPoints.ofObj_eq_quot_mk]
      show Points.lift _ _ (Points.mk _) = _
      rw [Points.lift_mk]
      show StackPoints.mk ⟨_, _, c _ (ι.app _ (w.app (op (Spec (W.residueField y)))
        (W.fromSpecResidueField y)))⟩ = _
      rw [hz]
      exact StackPoints.mk_eq_of_pullback_iso _ _ (IsSpecOfField.ofSpec _ (Field.toIsField _))
        (𝟙 _) (𝟙 _) ((Q.toSchPseudofunctor.map (𝟙 _).op.toLoc).toFunctor.mapIso f1)
    rw [hfun]
    have hc := ofObj_continuous (c W z)
    rw [dmFiniteTypeProperStacks_pointsTopology] at hc
    exact hc
  have hident : ∀ pt : Points R.isomSpace,
      stackPointsMap L (Ψ pt) =
        StackPoints.ofScheme u (eU.symm (Points.map R.isomToBase pt)) := by
    intro pt
    induction pt using Points.ind with
    | mk fp =>
      obtain ⟨S, hS, x⟩ := fp
      let z := ι.app (op S) x
      let k := R.objOf z
      let f : S ⟶ U := CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U)
        (op S) k.snd
      have hk : k.fst = k.snd :=
        (CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) (op S)).injective
          (congrArg (fun φ => φ.app (op S) x) (equalizer.condition R.toSource R.toBase))
      have hS' := hS
      obtain ⟨s0⟩ : Nonempty S := by
        obtain ⟨K, hK, ⟨eK⟩⟩ := hS'
        let _ := hK.toField
        let e : S ≅ Spec (CommRingCat.of K) := eK
        exact ⟨e.inv default⟩
      have hbase : Points.map R.isomToBase (Points.mk ⟨S, hS, x⟩) = eU (f s0) := by
        rw [heU, Points.map_mk, schemePoint_eq]
        apply Points.sound
        refine ⟨Spec (S.residueField s0), IsSpecOfField.ofSpec _ (Field.toIsField _),
          S.fromSpecResidueField s0, Spec.map (f.residueFieldMap s0), ?_⟩
        exact (Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField f s0).symm
      have hΨ : Ψ (Points.mk ⟨S, hS, x⟩) = (Quot.mk _ ⟨S, hS, c S z⟩ : StackPoints Q) :=
        Points.lift_mk _ _ _
      rw [hbase, eU.symm_apply_apply, ← StackPoints.ofObj_app_schemeMap u f s0,
        StackPoints.ofObj_eq_quot_mk, hΨ, stackPointsMap_mk]
      let iso0 : (L.app ⟨op S⟩).toFunctor.obj (c S z) ≅
          (u.app ⟨op S⟩).toFunctor.obj (show ULift.{u + 1} (Discrete (S ⟶ U)) from ⟨⟨f⟩⟩) :=
        CategoricalPullback.mkIso
          (e1c S (c S z) ≪≫
            eqToIso (congrArg (fun w => ((u.app ⟨op S⟩).toFunctor.obj w).fst) hk))
          (e2c S (c S z))
          (@Subsingleton.elim _
            (instSubsingletonHomαCategoryObjLocallyDiscreteOppositeCatPresheafPseudofunctorMkOp
              (yoneda.obj B) _ _) _ _)
      exact StackPoints.mk_eq_of_pullback_iso _ _ (IsSpecOfField.ofSpec _ (Field.toIsField _))
        (S.fromSpecResidueField s0) (𝟙 _)
        ((XBs.toSchPseudofunctor.map (S.fromSpecResidueField s0).op.toLoc).toFunctor.mapIso iso0 ≪≫
          ((Cat.Hom.toNatIso (XBs.toSchPseudofunctor.mapId _)).app _).symm)
  have hset : (StackPoints.ofScheme u) ⁻¹' (stackPointsMap L '' C) =
      eU ⁻¹' (Points.map R.isomToBase '' (Ψ ⁻¹' C)) := by
    ext y
    constructor
    · rintro ⟨cc, hcC, hcy⟩
      obtain ⟨⟨S, hS, c0⟩, rfl⟩ : ∃ a : StackFieldPoint Q.toSchPseudofunctor,
          (Quot.mk _ a : StackPoints Q) = cc :=
        Quot.exists_rep (show StackPoints Q from cc)
      rw [stackPointsMap_mk, StackPoints.ofScheme_eq_ofObj, StackPoints.ofObj_eq_quot_mk] at hcy
      obtain ⟨K, hK, i, j, ⟨E⟩⟩ := stackPoints_exact.1 hcy
      let σ1 := ((schemeStack U).toSchPseudofunctor.map (U.fromSpecResidueField y).op.toLoc).toFunctor.obj
        (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)
      let σ := ((schemeStack U).toSchPseudofunctor.map j.op.toLoc).toFunctor.obj σ1
      let c0' : CategoricalPullback (p.left.app ⟨op K⟩).toFunctor (t.app ⟨op K⟩).toFunctor :=
        (Q.toSchPseudofunctor.map i.op.toLoc).toFunctor.obj c0
      let E' : (L.app ⟨op K⟩).toFunctor.obj c0' ≅ (u.app ⟨op K⟩).toFunctor.obj σ :=
        (Cat.Hom.toNatIso (L.naturality i.op.toLoc)).app c0 ≪≫ E ≪≫
          (XBs.toSchPseudofunctor.map j.op.toLoc).toFunctor.mapIso
            ((Cat.Hom.toNatIso (u.naturality (U.fromSpecResidueField y).op.toLoc)).app
              (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)).symm ≪≫
          ((Cat.Hom.toNatIso (u.naturality j.op.toLoc)).app σ1).symm
      let φ : c0'.fst ≅ ((u.app ⟨op K⟩).toFunctor.obj σ).fst :=
        (e1c K c0').symm ≪≫
          { hom := E'.hom.fst
            inv := E'.inv.fst
            hom_inv_id := congrArg CategoricalPullback.Hom.fst E'.hom_inv_id
            inv_hom_id := congrArg CategoricalPullback.Hom.fst E'.inv_hom_id }
      let ψ : c0'.snd ≅ ((u.app ⟨op K⟩).toFunctor.obj σ).snd :=
        (e2c K c0').symm ≪≫
          { hom := E'.hom.snd
            inv := E'.inv.snd
            hom_inv_id := congrArg CategoricalPullback.Hom.snd E'.hom_inv_id
            inv_hom_id := congrArg CategoricalPullback.Hom.snd E'.inv_hom_id }
      let k' : CategoricalPullback (a.app ⟨op K⟩).toFunctor (b.app ⟨op K⟩).toFunctor :=
        ⟨σ, σ, (p.left.app ⟨op K⟩).toFunctor.mapIso φ.symm ≪≫ c0'.iso ≪≫
          (t.app ⟨op K⟩).toFunctor.mapIso ψ⟩
      let _ := R.isEquivalence (op K)
      let z : R.space.obj (op K) := ((R.equiv (op K)).objPreimage k').down.as
      let ez : R.objOf z ≅ k' := (R.equiv (op K)).objObjPreimageIso k'
      have hcond : R.toSource.app (op K) z = R.toBase.app (op K) z := by
        rw [SpaceRep.toBase_app]
        exact (CategoryTheory.Pseudofunctor.ofPresheaf.eq_of_hom ez.hom.fst).trans
          (CategoryTheory.Pseudofunctor.ofPresheaf.eq_of_hom ez.hom.snd).symm
      let m : yoneda.obj K ⟶ R.space := yonedaEquiv.symm z
      have hm : m ≫ R.toSource = m ≫ R.toBase := yonedaEquiv.injective (by
        rw [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply]
        exact hcond)
      let xz : R.isomSpace.obj (op K) := yonedaEquiv (equalizer.lift m hm)
      have hxz : ι.app (op K) xz = z := by
        show ι.app (op K) (yonedaEquiv (equalizer.lift m hm)) = z
        rw [← yonedaEquiv_comp, equalizer.lift_ι, Equiv.apply_symm_apply]
      let D : (Φ.app ⟨op K⟩).toFunctor.obj k' ≅ c0' :=
        CategoricalPullback.mkIso φ.symm ψ.symm (by
          have hcomp : (eΦ.hom.as.app ⟨op K⟩).toNatTrans.app k' = k'.iso.hom :=
            (rfl : _ = 𝟙 _ ≫ k'.iso.hom ≫ 𝟙 _).trans (by simp)
          show _ = (eΦ.hom.as.app ⟨op K⟩).toNatTrans.app k' ≫ _
          rw [hcomp]
          exact comp_eq_comp_hom_comp_inv _ _ ((t.app ⟨op K⟩).toFunctor.mapIso ψ))
      refine ⟨Points.mk ⟨K, hK, xz⟩, ?_, ?_⟩
      · have hΨpt : Ψ (Points.mk ⟨K, hK, xz⟩) = (Quot.mk _ ⟨S, hS, c0⟩ : StackPoints Q) := by
          show Points.lift _ _ (Points.mk _) = _
          rw [Points.lift_mk]
          show StackPoints.mk ⟨K, hK, c K (ι.app (op K) xz)⟩ = _
          rw [hxz]
          exact StackPoints.mk_eq_of_pullback_iso hK hS hK (𝟙 K) i
            ((Cat.Hom.toNatIso (Q.toSchPseudofunctor.mapId _)).app _ ≪≫
              (Φ.app ⟨op K⟩).toFunctor.mapIso ez ≪≫ D)
        show Ψ (Points.mk ⟨K, hK, xz⟩) ∈ C
        rw [hΨpt]
        exact hcC
      · rw [heU, Points.map_mk, schemePoint_eq]
        apply Points.sound
        refine ⟨K, hK, 𝟙 K, j, ?_⟩
        have h1 : R.isomToBase.app (op K) xz =
            CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) (op K) σ := by
          show R.toBase.app (op K) (ι.app (op K) xz) = _
          rw [hxz, SpaceRep.toBase_app]
          exact CategoryTheory.Pseudofunctor.ofPresheaf.eq_of_hom ez.hom.snd
        show 𝟙 K ≫ R.isomToBase.app (op K) xz = j ≫ U.fromSpecResidueField y
        rw [h1, Category.id_comp]
        show j ≫ U.fromSpecResidueField y ≫ 𝟙 U = _
        rw [Category.comp_id]
    · rintro ⟨pt, hpt, hpty⟩
      refine ⟨Ψ pt, hpt, ?_⟩
      rw [hident, hpty, eU.symm_apply_apply]
  rw [hset]
  exact (hclosedPts (Ψ ⁻¹' C) (hC.preimage hΨcont)).preimage eU.continuous

end HodgeAtoms.Stack
