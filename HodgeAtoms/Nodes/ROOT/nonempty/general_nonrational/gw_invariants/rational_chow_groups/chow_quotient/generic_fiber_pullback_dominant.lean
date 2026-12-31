module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.RingTheory.HopkinsLevitzki
import HodgeAtoms.Nodes.«def».chow.pointed_etale_chart_refinement_common_field_point
import HodgeAtoms.Nodes.«def».chow.stack_closed_substack_mem_of_reduced_points.point_compatibility
import HodgeAtoms.Nodes.«def».chow.stack_points.api
import HodgeAtoms.Nodes.«def».chow.stack_points.api.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_object.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api
import HodgeAtoms.Nodes.«def».chow.stack_points_topology.api
import HodgeAtoms.Nodes.«def».chow.stack_points_scheme
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.qc_uc
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- The projection of a 2-Cartesian chart pullback of a proper
dense-field-point-image `q : W ⟶ V` along a chart `aV` is dominant:
the field-point image of `q` is closed (properness) and dense, hence
all of the points of `V`, so every point of `U_V` lifts through the
Cartesian square. Step of `genericFibrePullbackChart`. -/
@[blueprint "stack_generic_fiber_pullback_dominant"]
theorem genericFibrePullbackDominant {B : Scheme.{u}}
    {S X : StackOver B}
    (W : IntegralClosedSubstack S) (V : IntegralClosedSubstack X)
    (q : StackOver.Hom (W.W.toStackOver S) (V.W.toStackOver X))
    (hq : IsProperMorphismDMStacks (closedSubstack_inherits_stack_properties S W)
      (closedSubstack_inherits_stack_properties X V) q)
    (hdense : @Dense (dmFiniteTypeProperStacks.points V.W.toStack)
      (dmFiniteTypeProperStacks.pointsTopology V.W.toStack)
      {y | ∃ a : StackFieldPoint W.W.toStack.toSchPseudofunctor,
        y = (show dmFiniteTypeProperStacks.points V.W.toStack from
          Quot.mk _ ⟨a.S, a.isSpecOfField, (q.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)})
    (U_V : Scheme.{u})
    (aV : StackInGroupoids.Hom (schemeStack U_V) V.W.toStack)
    (P : Scheme.{u}) (h : P ⟶ U_V)
    (aW : StackInGroupoids.Hom (schemeStack P) W.W.toStack)
    (hcart : IsTwoCartesian aW (HodgeAtoms.schemeStackMap h) q.left aV) :
    IsDominant h := by
  classical
  have hclosed : @IsClosed (dmFiniteTypeProperStacks.points V.W.toStack)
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
  have hall : ∀ y : dmFiniteTypeProperStacks.points V.W.toStack,
      y ∈ {y | ∃ a : StackFieldPoint W.W.toStack.toSchPseudofunctor,
        y = (show dmFiniteTypeProperStacks.points V.W.toStack from
          Quot.mk _ ⟨a.S, a.isSpecOfField, (q.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)} := by
    intro y
    have hy := hdense y
    have hcl : @closure (dmFiniteTypeProperStacks.points V.W.toStack)
        (dmFiniteTypeProperStacks.pointsTopology V.W.toStack)
        {y | ∃ a : StackFieldPoint W.W.toStack.toSchPseudofunctor,
          y = (show dmFiniteTypeProperStacks.points V.W.toStack from
            Quot.mk _ ⟨a.S, a.isSpecOfField, (q.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)} =
        {y | ∃ a : StackFieldPoint W.W.toStack.toSchPseudofunctor,
          y = (show dmFiniteTypeProperStacks.points V.W.toStack from
            Quot.mk _ ⟨a.S, a.isSpecOfField, (q.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)} :=
      @IsClosed.closure_eq _ (dmFiniteTypeProperStacks.pointsTopology V.W.toStack) _ hclosed
    rwa [hcl] at hy
  have hlift : Function.Surjective h.base := by
    intro y
    obtain ⟨a, ha⟩ := hall (StackPoints.ofScheme aV y)
    -- Lift the matching field point through the 2-Cartesian square, as in
    -- `genericChartPullbackGenericPointLift`, at the arbitrary point `y`.
    set rW : StackInGroupoids.Hom (schemeStack a.S) V.W.toStack :=
      pointTrans V.W.toStack.toSchPseudofunctor a.S
        ((q.left.app ⟨op a.S⟩).toFunctor.obj a.x) with hrW
    obtain ⟨y0⟩ : Nonempty a.S := by
      obtain ⟨K, hK, ⟨e⟩⟩ := a.isSpecOfField
      letI := hK.toField
      exact ⟨e.inv (IsLocalRing.closedPoint K)⟩
    have hrw : StackPoints.ofScheme rW y0 =
        (show dmFiniteTypeProperStacks.points V.W.toStack from
          Quot.mk _ ⟨a.S, a.isSpecOfField, (q.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩) := by
      rw [StackPoints.ofScheme_eq_ofObj, hrW, StackPoints.ofObj_eq_quot_mk,
        ← StackPoints.mk_eq_quot_mk]
      refine StackPoints.sound (StackPoints.rel_iff.mpr ⟨Spec (a.S.residueField y0),
        ⟨a.S.residueField y0, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _,
        a.S.fromSpecResidueField y0, ⟨?_⟩⟩)
      let F := V.W.toStack.toSchPseudofunctor
      let eId : ∀ {T : Scheme.{u}} (z : F.obj ⟨op T⟩),
          (F.map (𝟙 T).op.toLoc).toFunctor.obj z ≅ z := fun z =>
        ⟨(Cat.Hom.toNatIso (F.mapId ⟨op _⟩)).hom.app z,
          (Cat.Hom.toNatIso (F.mapId ⟨op _⟩)).inv.app z, by simp, by simp⟩
      exact (eId _).trans
        ((F.map (a.S.fromSpecResidueField y0).op.toLoc).toFunctor.mapIso (eId _))
    have hEq : StackPoints.ofScheme aV y = StackPoints.ofScheme rW y0 := by
      rw [hrw]
      exact ha
    obtain ⟨L, _hL, iU, jW, hiU, _hjW, ⟨hisoV⟩⟩ :=
      pointedEtaleChartRefinementCommonFieldPoint aV rW y y0 hEq
    obtain ⟨⟨_h1, _h2, _h3, apex, fst, snd, comm, hequiv⟩, hapex, hf, hs⟩ := hcart
    subst hapex
    have hfst : fst = aW := eq_of_heq hf
    subst hfst
    have hsnd : snd = HodgeAtoms.schemeStackMap h := eq_of_heq hs
    subst hsnd
    set wL : W.W.toStack.toSchPseudofunctor.obj ⟨op L⟩ :=
      (W.W.toStack.toSchPseudofunctor.map jW.op.toLoc).toFunctor.obj a.x with hwL
    have hrWobj : (rW.app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk jW)) =
        (V.W.toStack.toSchPseudofunctor.map jW.op.toLoc).toFunctor.obj
          ((q.left.app ⟨op a.S⟩).toFunctor.obj a.x) := rfl
    rw [hrWobj] at hisoV
    have hiso : (q.left.app ⟨op L⟩).toFunctor.obj wL ≅
        (aV.app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk iU)) :=
      (q.left.naturalityObjIso jW.op.toLoc a.x).trans hisoV.symm
    have hess := (hequiv (op L)).essSurj
    obtain ⟨pL, ⟨e⟩⟩ := hess.mem_essImage
      { fst := wL
        snd := ULift.up (Discrete.mk iU)
        iso := hiso }
    set ℓ : L ⟶ P := pL.down.as with hℓdef
    have hℓ : ℓ ≫ h = iU := Discrete.eq_of_hom e.hom.snd
    obtain ⟨l0⟩ : Nonempty L := by
      obtain ⟨K, hK, ⟨eL⟩⟩ := _hL
      letI := hK.toField
      exact ⟨eL.inv (IsLocalRing.closedPoint K)⟩
    exact ⟨ℓ l0, by rw [show h.base (ℓ l0) = (ℓ ≫ h) l0 from rfl, hℓ]; exact hiU l0⟩
  exact ⟨hlift.denseRange⟩

end HodgeAtoms.Stack
