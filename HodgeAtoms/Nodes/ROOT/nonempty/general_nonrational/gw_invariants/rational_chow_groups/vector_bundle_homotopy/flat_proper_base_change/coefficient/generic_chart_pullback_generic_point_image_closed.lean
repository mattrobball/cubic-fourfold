module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.RingTheory.HopkinsLevitzki
import HodgeAtoms.Nodes.«def».chow.stack_points_topology.api
import HodgeAtoms.Nodes.«def».chow.stack_points_scheme
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_object.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.qc_uc
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle
import HodgeAtoms.Nodes.«def».chow.stack_points.api.api

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- Minted sub-step of `genericChartPullbackGenericPointImage`: the
field-point image of a proper morphism `q : W ⟶ V` is closed in the
point space of `V`. Route: by `StackPoints.isOpen_iff_ofScheme` it
suffices that the preimage of the image under every scheme-valued
chart `t : h_T ⟶ V` is closed in `T`; that preimage is the range of
the base-changed point map `|W ×_V h_T| ⟶ |T|`, which is closed by
clause (4) of `IsProperMorphismDMStacks` applied to `hq` (the two
sets agree because a field point of `W` over a common field with a
point of `U` under `t` is exactly a point of the 2-fibre product).
Searched `IsClosedMap stackPointsMap` proper morphism: the library
has this only for closed-substack inclusions
(`ClosedSubstack.pointsMap_isClosed_range`), not for a proper
morphism between integral closed substacks, so it is proved here. BRIDGED via
clause (4) of `IsProperMorphismDMStacks` (`hq.2.2.2`, closedness of
`|W ×_V h_T| ⟶ |T|`), `StackPoints.isOpen_iff_ofScheme`, the
homeomorphism `isHomeomorph_stackPointsOfScheme_id`, and
`stackPoints_exact`/`pointsMap_mk` for the common-field point
identification. -/
@[blueprint "generic_chart_pullback_generic_point_image_closed"]
theorem genericChartPullbackGenericPointImageClosed {K : Type u} [Field K]
    {S X : StackOver (Spec (CommRingCat.of K))}
    (W : IntegralClosedSubstack S) (V : IntegralClosedSubstack X)
    (q : StackOver.Hom (W.W.toStackOver S) (V.W.toStackOver X))
    (hq : IsProperMorphismDMStacks (closedSubstack_inherits_stack_properties S W)
      (closedSubstack_inherits_stack_properties X V) q) :
    @IsClosed (dmFiniteTypeProperStacks.points V.W.toStack)
      (dmFiniteTypeProperStacks.pointsTopology V.W.toStack)
      {y | ∃ a : StackFieldPoint W.W.toStack.toSchPseudofunctor,
        y = (show dmFiniteTypeProperStacks.points V.W.toStack from
          Quot.mk _ ⟨a.S, a.isSpecOfField, (q.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)} := by
  classical
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points V.W.toStack) :=
    StackPoints.instTopologicalSpace V.W.toStack
  have pullComp : ∀ {A B C : Scheme.{u}} (u : A ⟶ B) (v : B ⟶ C)
      (o : V.W.toStack.toSchPseudofunctor.obj ⟨op C⟩),
      (V.W.toStack.toSchPseudofunctor.map (u ≫ v).op.toLoc).toFunctor.obj o ≅
        (V.W.toStack.toSchPseudofunctor.map u.op.toLoc).toFunctor.obj
          ((V.W.toStack.toSchPseudofunctor.map v.op.toLoc).toFunctor.obj o) := by
    intro A B C u v o
    let e := V.W.toStack.toSchPseudofunctor.mapComp v.op.toLoc u.op.toLoc
    exact {
      hom := e.hom.toNatTrans.app o
      inv := e.inv.toNatTrans.app o
      hom_inv_id := by simp
      inv_hom_id := by simp }
  have natApp : ∀ {W' L : Scheme.{u}}
      (r : StackInGroupoids.Hom (schemeStack W') V.W.toStack) (f : L ⟶ W'),
      (r.app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk f)) ≅
        (V.W.toStack.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
          ((r.app ⟨op W'⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 W')))) := by
    intro W' L r f
    let x₀ : (schemeStack W').toSchPseudofunctor.obj ⟨op W'⟩ :=
      ULift.up (Discrete.mk (𝟙 W'))
    have hmap : ((schemeStack W').toSchPseudofunctor.map f.op.toLoc).toFunctor.obj x₀ =
        ULift.up (Discrete.mk f) := by
      change ULift.up (Discrete.mk (f ≫ 𝟙 W')) = ULift.up (Discrete.mk f)
      simp
    let e := r.naturality f.op.toLoc
    have he : ((schemeStack W').toSchPseudofunctor.map f.op.toLoc ≫
        r.app ⟨op L⟩).toFunctor.obj x₀ ≅
        (r.app ⟨op W'⟩ ≫ V.W.toStack.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj x₀ := {
      hom := e.hom.toNatTrans.app x₀
      inv := e.inv.toNatTrans.app x₀
      hom_inv_id := by simp
      inv_hom_id := by simp }
    exact eqToIso (congrArg (r.app ⟨op L⟩).toFunctor.obj hmap.symm) ≪≫ he
  have h4 := hq.2.2.2
  rw [dmFiniteTypeProperStacks_pointsTopology, ← isOpen_compl_iff,
    StackPoints.isOpen_iff_ofScheme]
  intro U t
  rw [Set.preimage_compl, isOpen_compl_iff]
  have hset : (StackPoints.ofScheme t) ⁻¹'
        {y | ∃ a : StackFieldPoint W.W.toStack.toSchPseudofunctor,
          y = (show dmFiniteTypeProperStacks.points V.W.toStack from
            Quot.mk _ ⟨a.S, a.isSpecOfField, (q.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)} =
      (StackPoints.ofScheme
        (Pseudofunctor.StrongTrans.id (schemeStack U).toSchPseudofunctor)) ⁻¹'
        Set.range (Classical.choose (points_map_continuous
          (X := twoFibreProductStack q.left t) (Y := schemeStack U)
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q.left t))) := by
    ext y
    have hrepU : StackPoints.ofScheme t y =
        (Quot.mk _ (⟨Spec (U.residueField y),
          ⟨U.residueField y, Field.toIsField _, ⟨Iso.refl _⟩⟩,
          (V.W.toStack.toSchPseudofunctor.map
            (U.fromSpecResidueField y).op.toLoc).toFunctor.obj
            ((t.app ⟨op U⟩).toFunctor.obj
              (ULift.up (Discrete.mk (𝟙 U))))⟩ :
          StackFieldPoint V.W.toStack.toSchPseudofunctor) :
          StackPoints V.W.toStack) := by
      rw [StackPoints.ofScheme_eq_ofObj, StackPoints.ofObj_eq_quot_mk]
    have heUy : StackPoints.ofScheme
          (Pseudofunctor.StrongTrans.id (schemeStack U).toSchPseudofunctor) y =
        (Quot.mk _ (⟨Spec (U.residueField y),
          ⟨U.residueField y, Field.toIsField _, ⟨Iso.refl _⟩⟩,
          (ULift.up (Discrete.mk (U.fromSpecResidueField y)) :
            (schemeStack U).toSchPseudofunctor.obj
              ⟨op (Spec (U.residueField y))⟩)⟩ :
          StackFieldPoint (schemeStack U).toSchPseudofunctor) :
          StackPoints (schemeStack U)) := by
      rw [StackPoints.ofScheme_eq_ofObj, StackPoints.ofObj_eq_quot_mk]
      congr 2
    constructor
    · intro hy
      obtain ⟨a, ha⟩ := hy
      rw [hrepU] at ha
      obtain ⟨L, hL, i1, j1, ⟨e1⟩⟩ := stackPoints_exact.mp ha
      let wL : W.W.toStack.toSchPseudofunctor.obj ⟨op L⟩ :=
        (W.W.toStack.toSchPseudofunctor.map j1.op.toLoc).toFunctor.obj a.x
      have isoW : (q.left.app ⟨op L⟩).toFunctor.obj wL ≅
          (t.app ⟨op L⟩).toFunctor.obj
            (ULift.up (Discrete.mk (i1 ≫ U.fromSpecResidueField y))) :=
        (Cat.Hom.toNatIso (q.left.naturality j1.op.toLoc)).app a.x ≪≫ e1.symm ≪≫
          (pullComp i1 (U.fromSpecResidueField y) _).symm ≪≫
          (natApp t (i1 ≫ U.fromSpecResidueField y)).symm
      let zObj : CategoryTheory.Limits.CategoricalPullback (q.left.app ⟨op L⟩).toFunctor
          (t.app ⟨op L⟩).toFunctor :=
        ⟨wL, ULift.up (Discrete.mk (i1 ≫ U.fromSpecResidueField y)), isoW⟩
      refine ⟨(Quot.mk _ ⟨L, hL, zObj⟩ :
        dmFiniteTypeProperStacks.points (twoFibreProductStack q.left t)), ?_⟩
      rw [pointsMap_mk, heUy]
      refine Quot.sound ⟨L, hL, 𝟙 L, i1, ⟨?_⟩⟩
      exact eqToIso (by
        change ULift.up (Discrete.mk (𝟙 L ≫ (i1 ≫ U.fromSpecResidueField y))) =
          ULift.up (Discrete.mk (i1 ≫ U.fromSpecResidueField y))
        simp)
    · intro hy
      obtain ⟨z, hz⟩ := hy
      obtain ⟨⟨S, hS, zObj⟩, hzrep⟩ := StackPoints.exists_rep z
      rw [StackPoints.mk_eq_quot_mk] at hzrep
      obtain ⟨w, σobj, iso_z⟩ := zObj
      obtain ⟨σ0, hσ0⟩ : ∃ σ0 : S ⟶ U,
          σobj = ULift.up (Discrete.mk σ0) := ⟨σobj.down.as, rfl⟩
      subst hσ0
      have hpz : Classical.choose (points_map_continuous
            (X := twoFibreProductStack q.left t) (Y := schemeStack U)
            (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q.left t)) z =
          (Quot.mk _ (⟨S, hS, ULift.up (Discrete.mk σ0)⟩ :
            StackFieldPoint (schemeStack U).toSchPseudofunctor) :
            StackPoints (schemeStack U)) := by
        rw [← hzrep, pointsMap_mk]
        rfl
      rw [hpz, heUy] at hz
      obtain ⟨L', hL', i2, j2, ⟨e2⟩⟩ := stackPoints_exact.mp hz
      have hσ : i2 ≫ σ0 = j2 ≫ U.fromSpecResidueField y :=
        hom_eq (yoneda.obj U) e2.hom
      refine ⟨⟨L', hL',
        (W.W.toStack.toSchPseudofunctor.map i2.op.toLoc).toFunctor.obj w⟩, ?_⟩
      rw [hrepU]
      apply stackPoints_exact.mpr
      refine ⟨L', hL', j2, 𝟙 L', ⟨?_⟩⟩
      exact (pullComp j2 (U.fromSpecResidueField y) _).symm ≪≫
        eqToIso (congrArg (fun s => (V.W.toStack.toSchPseudofunctor.map
          s.op.toLoc).toFunctor.obj _) hσ.symm) ≪≫
        pullComp i2 σ0 _ ≪≫
        (V.W.toStack.toSchPseudofunctor.map i2.op.toLoc).toFunctor.mapIso
          (natApp t σ0).symm ≪≫
        (V.W.toStack.toSchPseudofunctor.map i2.op.toLoc).toFunctor.mapIso
          iso_z.symm ≪≫
        (Cat.Hom.toNatIso (q.left.naturality i2.op.toLoc)).symm.app w ≪≫
        ((Cat.Hom.toNatIso (V.W.toStack.toSchPseudofunctor.mapId
          ⟨op L'⟩)).app _).symm
  have hclosed := h4 U t Set.univ
    (@isClosed_univ _ (dmFiniteTypeProperStacks.pointsTopology _))
  rw [Set.image_univ] at hclosed
  have hcont : @Continuous U (dmFiniteTypeProperStacks.points (schemeStack U)) _
      (dmFiniteTypeProperStacks.pointsTopology _)
      (StackPoints.ofScheme
        (Pseudofunctor.StrongTrans.id (schemeStack U).toSchPseudofunctor)) := by
    rw [dmFiniteTypeProperStacks_pointsTopology]
    exact (isHomeomorph_stackPointsOfScheme_id U).continuous
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points (schemeStack U)) :=
    dmFiniteTypeProperStacks.pointsTopology _
  have hfinal := hclosed.preimage hcont
  exact hset ▸ hfinal

end HodgeAtoms.Stack
