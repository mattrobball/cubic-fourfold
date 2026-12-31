module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_ambient_atlas_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_ambient_cells_agree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.geometric_relative_ambient_difference
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_ambient_atlas_lift.square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_ambient_atlas_lift.api
import HodgeAtoms.Nodes.def.stack_layer.smooth_atlas.atlas_pullback_smooth_surj
import HodgeAtoms.Nodes.def.stack_layer.representable_with.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.composition_representable_etale_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.scheme_stack_map_open_immersion_etale
import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct.RightEquiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.lft_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.space_rep_presentation_hit_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence.bicategoricalEquivalence_hom_app_obj
import HodgeAtoms.Nodes.def.stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.def.stack_layer.representation_source_projection.toSource_app
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composite_representation.rep_points.api
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.representability_for_artin_clauses_transport
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.chart_fibre_presheaf_public.categoricalPullbackULift_eq_of_hom
import HodgeAtoms.Nodes.def.stack_layer.discrete_hom_composition_public.mapNatTransHomOfStrongTransIso
import HodgeAtoms.Nodes.def.stack_layer.discrete_hom_composition.homOfStrongTrans_app
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».scheme_stack_map_app_obj_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api

public noncomputable section

open CategoryTheory Bicategory Pseudofunctor AlgebraicGeometry Opposite Limits
open TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

local notation "SS" X:arg => StackInGroupoids.toSchPseudofunctor (schemeStack X)

/-- Shrinking a neighbourhood in the ambient scheme along a closed immersion: agreement
after an étale map factoring through the closed immersion spreads to all test schemes
landing in a small affine open neighbourhood of the point. -/
@[blueprint "relative_ambient_difference_add_compose_chartwise_shrink"]
theorem relativeAmbientShrinkAgreement_addCompose
    {Z T W Y : Scheme.{u}} {j : Z ⟶ T} {e : Y ⟶ Z} {f g : T ⟶ W}
    [AlgebraicGeometry.IsClosedImmersion j] [Etale e] {z : Z} (hz : z ∈ Set.range ⇑e)
    (hfg : e ≫ j ≫ f = e ≫ j ≫ g) :
    ∃ U : T.Opens, IsAffineOpen U ∧ j z ∈ U ∧
      ∀ (B : Scheme.{u}) (b : B ⟶ Z), Set.range ⇑(b ≫ j) ⊆ ↑U →
        b ≫ j ≫ f = b ≫ j ≫ g := by
  -- The image of the étale map `e` is open, so its complement is closed.
  have : UniversallyOpen e := UniversallyOpen.of_flat e
  have hopen_e : IsOpenMap ⇑e := e.isOpenMap
  have hrange_open : IsOpen (Set.range ⇑e) := by
    have h := hopen_e Set.univ isOpen_univ
    simpa using h
  -- The closed immersion `j` sends that closed complement to a closed subset of `T`
  -- not containing `j z`.
  have hjclosed : Topology.IsClosedEmbedding ⇑j := AlgebraicGeometry.IsClosedImmersion.isClosedEmbedding j
  set C : Set T := ⇑j '' (Set.range ⇑e)ᶜ with hCdef
  have hCclosed : IsClosed C :=
    hjclosed.isClosedMap _ (isClosed_compl_iff.mpr hrange_open)
  have hzC : j z ∉ C := by
    rintro ⟨z', hz', hzz'⟩
    have hzz : z' = z := hjclosed.injective hzz'
    subst hzz
    exact hz' hz
  -- Shrink to an affine open neighbourhood of `j z` inside `Cᶜ`.
  let U0 : T.Opens := ⟨Cᶜ, hCclosed.isOpen_compl⟩
  have hzU0 : j z ∈ U0 := hzC
  obtain ⟨U, hUaff, hzU, hUsub⟩ := exists_isAffineOpen_mem_and_subset hzU0
  refine ⟨U, hUaff, hzU, fun B b hb => ?_⟩
  -- Any test map landing in `U` has image in the range of `e`.
  have hbZ : Set.range ⇑b ⊆ Set.range ⇑e := by
    intro w hw
    obtain ⟨t, rfl⟩ := hw
    by_contra hnot
    have h1 : ⇑(b ≫ j) t ∈ C := ⟨⇑b t, hnot, by simp⟩
    have h2 : ⇑(b ≫ j) t ∈ ↑U := hb ⟨t, rfl⟩
    have h3 : ⇑(b ≫ j) t ∈ Cᶜ := hUsub h2
    exact h3 h1
  -- Pulling `e` back along `b` gives a surjective étale, hence epimorphic, projection.
  have hrange : Set.range ⇑(Limits.pullback.fst b e) = Set.univ := by
    rw [Scheme.Pullback.range_fst]
    exact Set.eq_univ_of_forall fun t => hbZ ⟨t, rfl⟩
  have : Surjective (Limits.pullback.fst b e) := ⟨Set.range_eq_univ.mp hrange⟩
  have : Epi (Limits.pullback.fst b e) := inferInstance
  -- Cancel that projection using `hfg`.
  have key : Limits.pullback.fst b e ≫ (b ≫ j ≫ f) =
      Limits.pullback.fst b e ≫ (b ≫ j ≫ g) := by
    calc Limits.pullback.fst b e ≫ (b ≫ j ≫ f)
        = (Limits.pullback.fst b e ≫ b) ≫ (j ≫ f) := (Category.assoc _ _ _).symm
      _ = (Limits.pullback.snd b e ≫ e) ≫ (j ≫ f) := by rw [Limits.pullback.condition]
      _ = Limits.pullback.snd b e ≫ (e ≫ j ≫ f) := Category.assoc _ _ _
      _ = Limits.pullback.snd b e ≫ (e ≫ j ≫ g) := by rw [hfg]
      _ = (Limits.pullback.snd b e ≫ e) ≫ (j ≫ g) := (Category.assoc _ _ _).symm
      _ = (Limits.pullback.fst b e ≫ b) ≫ (j ≫ g) := by rw [Limits.pullback.condition]
      _ = Limits.pullback.fst b e ≫ (b ≫ j ≫ g) := Category.assoc _ _ _
  exact (cancel_epi (Limits.pullback.fst b e)).mp key

/-- Shrinking to an affine open of the ambient scheme also shrinks the pullback
along the closed immersion: the point stays in the smaller pullback and the two
ambient maps agree after the smaller first projection. -/
@[blueprint "relative_ambient_difference_add_compose_chartwise_shrink_pullback"]
theorem relativeAmbientShrinkPullbackAgreement_addCompose
    {T P' U' W Y : Scheme.{u}} {r' : T ⟶ P'} {i' : U' ⟶ P'} [AlgebraicGeometry.IsClosedImmersion i']
    {f g : T ⟶ W} {e : Y ⟶ pullback r' i'} [Etale e] {y : ↥(pullback r' i')}
    (hy : y ∈ Set.range ⇑e)
    (hfg : e ≫ pullback.fst r' i' ≫ f = e ≫ pullback.fst r' i' ≫ g) :
    ∃ A : T.Opens, IsAffineOpen A ∧
      pullback.snd r' i' y ∈ Set.range ⇑(pullback.snd (A.ι ≫ r') i') ∧
      pullback.fst (A.ι ≫ r') i' ≫ A.ι ≫ f =
        pullback.fst (A.ι ≫ r') i' ≫ A.ι ≫ g := by
  obtain ⟨A, hAaff, hjy, hagree⟩ :=
    relativeAmbientShrinkAgreement_addCompose (j := pullback.fst r' i') (e := e) (f := f) (g := g)
      hy hfg
  refine ⟨A, hAaff, ?_, ?_⟩
  · -- The point `b y` lies over `r' (j y)`, and `j y` lies in the affine open `A`.
    have hcond : r' (pullback.fst r' i' y) = i' (pullback.snd r' i' y) := by
      simp only [← Scheme.Hom.comp_apply, ← pullback.condition]
    rw [Scheme.Pullback.range_snd]
    simp only [Set.mem_preimage, ← hcond]
    obtain ⟨a, ha⟩ : pullback.fst r' i' y ∈ Set.range ⇑A.ι := by
      rw [Scheme.Opens.range_ι]; exact hjy
    exact ⟨a, by rw [Scheme.Hom.comp_apply, ha]⟩
  · -- Lift the smaller pullback to the original pullback, then apply agreement in `A`.
    let s : pullback (A.ι ≫ r') i' ⟶ pullback r' i' :=
      pullback.lift (pullback.fst (A.ι ≫ r') i' ≫ A.ι) (pullback.snd (A.ι ≫ r') i')
        (by rw [Category.assoc]; exact pullback.condition)
    have hs_fst : s ≫ pullback.fst r' i' = pullback.fst (A.ι ≫ r') i' ≫ A.ι :=
      pullback.lift_fst _ _ _
    have hrange : Set.range ⇑(s ≫ pullback.fst r' i') ⊆ ↑A := by
      rw [hs_fst, ← Scheme.Opens.range_ι]
      rintro p ⟨t, rfl⟩
      exact ⟨pullback.fst (A.ι ≫ r') i' t, by simp⟩
    calc pullback.fst (A.ι ≫ r') i' ≫ A.ι ≫ f
        = (pullback.fst (A.ι ≫ r') i' ≫ A.ι) ≫ f := (Category.assoc _ _ _).symm
      _ = (s ≫ pullback.fst r' i') ≫ f := by rw [hs_fst]
      _ = s ≫ pullback.fst r' i' ≫ f := Category.assoc _ _ _
      _ = s ≫ pullback.fst r' i' ≫ g := hagree _ s hrange
      _ = (s ≫ pullback.fst r' i') ≫ g := (Category.assoc _ _ _).symm
      _ = (pullback.fst (A.ι ≫ r') i' ≫ A.ι) ≫ g := by rw [hs_fst]
      _ = pullback.fst (A.ι ≫ r') i' ≫ A.ι ≫ g := Category.assoc _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- Cell computation for restricting a compatible atlas lift: the restricted point's
comparison isomorphism is transported from the original point by the naturality
isomorphisms, using the original cell equation. -/
@[blueprint "relative_ambient_difference_add_compose_chartwise_restrict_cell"]
theorem restrictCell_addCompose
    {S : StackInGroupoids.{0}} {P P' T W W' D : Scheme.{0}}
    (p : SS P ⟶ S.toSchPseudofunctor) (p' : SS P' ⟶ S.toSchPseudofunctor)
    (v : SS T ⟶ S.toSchPseudofunctor)
    (x : StackInGroupoids.Hom (schemeStack W) (twoFibreProductStack p v))
    (x' : StackInGroupoids.Hom (schemeStack W') (twoFibreProductStack p' v))
    (q : P' ⟶ P)
    (cell : (show SS P' ⟶ S.toSchPseudofunctor from (schemeStackMap q).vcomp p) ≅ p')
    (d : D ⟶ W') (f : W' ⟶ W)
    (eu0 : ((x.app (LocallyDiscrete.mk (op W'))).toFunctor.obj
        (⟨⟨f⟩⟩ : ULift (Discrete (W' ⟶ W)))).fst =
      ((schemeStackMap q).app (LocallyDiscrete.mk (op W'))).toFunctor.obj
        ((x'.app (LocallyDiscrete.mk (op W'))).toFunctor.obj
          (⟨⟨𝟙 W'⟩⟩ : ULift (Discrete (W' ⟶ W')))).fst)
    (ev0 : ((x.app (LocallyDiscrete.mk (op W'))).toFunctor.obj
        (⟨⟨f⟩⟩ : ULift (Discrete (W' ⟶ W)))).snd =
      ((x'.app (LocallyDiscrete.mk (op W'))).toFunctor.obj
        (⟨⟨𝟙 W'⟩⟩ : ULift (Discrete (W' ⟶ W')))).snd)
    (hcell0 : ((x.app (LocallyDiscrete.mk (op W'))).toFunctor.obj
            (⟨⟨f⟩⟩ : ULift (Discrete (W' ⟶ W)))).iso.hom ≫
        (v.app (LocallyDiscrete.mk (op W'))).toFunctor.map (eqToHom ev0) =
      (p.app (LocallyDiscrete.mk (op W'))).toFunctor.map (eqToHom eu0) ≫
        (cell.hom.as.app (LocallyDiscrete.mk (op W'))).toNatTrans.app
          ((x'.app (LocallyDiscrete.mk (op W'))).toFunctor.obj
            (⟨⟨𝟙 W'⟩⟩ : ULift (Discrete (W' ⟶ W')))).fst ≫
        ((x'.app (LocallyDiscrete.mk (op W'))).toFunctor.obj
          (⟨⟨𝟙 W'⟩⟩ : ULift (Discrete (W' ⟶ W')))).iso.hom) :
    ∃ (euD : ((x.app (LocallyDiscrete.mk (op D))).toFunctor.obj
          (⟨⟨d ≫ f⟩⟩ : ULift (Discrete (D ⟶ W)))).fst =
        ((schemeStackMap q).app (LocallyDiscrete.mk (op D))).toFunctor.obj
          (((((schemeStackMap d).vcomp x').app (LocallyDiscrete.mk (op D))).toFunctor.obj
            (⟨⟨𝟙 D⟩⟩ : ULift (Discrete (D ⟶ D)))).fst))
      (evD : ((x.app (LocallyDiscrete.mk (op D))).toFunctor.obj
          (⟨⟨d ≫ f⟩⟩ : ULift (Discrete (D ⟶ W)))).snd =
        ((((schemeStackMap d).vcomp x').app (LocallyDiscrete.mk (op D))).toFunctor.obj
          (⟨⟨𝟙 D⟩⟩ : ULift (Discrete (D ⟶ D)))).snd),
      ((x.app (LocallyDiscrete.mk (op D))).toFunctor.obj
          (⟨⟨d ≫ f⟩⟩ : ULift (Discrete (D ⟶ W)))).iso.hom ≫
        (v.app (LocallyDiscrete.mk (op D))).toFunctor.map (eqToHom evD) =
      (p.app (LocallyDiscrete.mk (op D))).toFunctor.map (eqToHom euD) ≫
        (cell.hom.as.app (LocallyDiscrete.mk (op D))).toNatTrans.app
          (((((schemeStackMap d).vcomp x').app (LocallyDiscrete.mk (op D))).toFunctor.obj
            (⟨⟨𝟙 D⟩⟩ : ULift (Discrete (D ⟶ D)))).fst) ≫
        ((((schemeStackMap d).vcomp x').app (LocallyDiscrete.mk (op D))).toFunctor.obj
          (⟨⟨𝟙 D⟩⟩ : ULift (Discrete (D ⟶ D)))).iso.hom := by
  have ha''eq : (((schemeStackMap d).vcomp x').app
        (LocallyDiscrete.mk (op D))).toFunctor.obj
        (⟨⟨𝟙 D⟩⟩ : ULift (Discrete (D ⟶ D))) =
      (x'.app (LocallyDiscrete.mk (op D))).toFunctor.obj
        (⟨⟨d⟩⟩ : ULift (Discrete (D ⟶ W'))) := by
    change (x'.app (LocallyDiscrete.mk (op D))).toFunctor.obj
        (((schemeStackMap d).app (LocallyDiscrete.mk (op D))).toFunctor.obj
          ((Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj D) (op D)).symm (𝟙 D))) = _
    rw [schemeStackMap_app_obj_point]
    simp only [CategoryTheory.Category.id_comp]
    rfl
  rw [ha''eq]
  -- naturality isomorphisms at the points
  have hNxT : (x.app (LocallyDiscrete.mk (op D))).toFunctor.obj
        (⟨⟨d ≫ f⟩⟩ : ULift (Discrete (D ⟶ W))) ≅
      ((twoFibreProductStack p v).toSchPseudofunctor.map
        (d.op.toLoc)).toFunctor.obj
        ((x.app (LocallyDiscrete.mk (op W'))).toFunctor.obj
          (⟨⟨f⟩⟩ : ULift (Discrete (W' ⟶ W)))) :=
    x.naturalityObjIso (d.op.toLoc) (⟨⟨f⟩⟩ : ULift (Discrete (W' ⟶ W)))
  have hNx'T : (x'.app (LocallyDiscrete.mk (op D))).toFunctor.obj
        (⟨⟨d⟩⟩ : ULift (Discrete (D ⟶ W'))) ≅
      ((twoFibreProductStack p' v).toSchPseudofunctor.map
        (d.op.toLoc)).toFunctor.obj
        ((x'.app (LocallyDiscrete.mk (op W'))).toFunctor.obj
          (⟨⟨𝟙 W'⟩⟩ : ULift (Discrete (W' ⟶ W')))) :=
    x'.naturalityObjIso (d.op.toLoc) (⟨⟨𝟙 W'⟩⟩ : ULift (Discrete (W' ⟶ W')))
  -- discrete equalities from the naturality isomorphisms
  have hNxFstEq : ((x.app (LocallyDiscrete.mk (op D))).toFunctor.obj
        (⟨⟨d ≫ f⟩⟩ : ULift (Discrete (D ⟶ W)))).fst =
      (((twoFibreProductStack p v).toSchPseudofunctor.map
        (d.op.toLoc)).toFunctor.obj
        ((x.app (LocallyDiscrete.mk (op W'))).toFunctor.obj
          (⟨⟨f⟩⟩ : ULift (Discrete (W' ⟶ W))))).fst :=
    ULift.ext (Discrete.ext hNxT.hom.fst.eq)
  have hNxSndEq : ((x.app (LocallyDiscrete.mk (op D))).toFunctor.obj
        (⟨⟨d ≫ f⟩⟩ : ULift (Discrete (D ⟶ W)))).snd =
      (((twoFibreProductStack p v).toSchPseudofunctor.map
        (d.op.toLoc)).toFunctor.obj
        ((x.app (LocallyDiscrete.mk (op W'))).toFunctor.obj
          (⟨⟨f⟩⟩ : ULift (Discrete (W' ⟶ W))))).snd :=
    ULift.ext (Discrete.ext hNxT.hom.snd.eq)
  have hNx'FstEq : ((x'.app (LocallyDiscrete.mk (op D))).toFunctor.obj
        (⟨⟨d⟩⟩ : ULift (Discrete (D ⟶ W')))).fst =
      (((twoFibreProductStack p' v).toSchPseudofunctor.map
        (d.op.toLoc)).toFunctor.obj
        ((x'.app (LocallyDiscrete.mk (op W'))).toFunctor.obj
          (⟨⟨𝟙 W'⟩⟩ : ULift (Discrete (W' ⟶ W'))))).fst :=
    ULift.ext (Discrete.ext hNx'T.hom.fst.eq)
  have hNx'SndEq : ((x'.app (LocallyDiscrete.mk (op D))).toFunctor.obj
        (⟨⟨d⟩⟩ : ULift (Discrete (D ⟶ W')))).snd =
      (((twoFibreProductStack p' v).toSchPseudofunctor.map
        (d.op.toLoc)).toFunctor.obj
        ((x'.app (LocallyDiscrete.mk (op W'))).toFunctor.obj
          (⟨⟨𝟙 W'⟩⟩ : ULift (Discrete (W' ⟶ W'))))).snd :=
    ULift.ext (Discrete.ext hNx'T.hom.snd.eq)
  set euD := hNxFstEq.trans ((congrArg
      ((SS P).map d.op.toLoc).toFunctor.obj eu0).trans
      ((ULift.ext (Discrete.ext
        (((schemeStackMap q).naturalityObjIso
          (d.op.toLoc)
          (((x'.app (LocallyDiscrete.mk (op W'))).toFunctor.obj
            (⟨⟨𝟙 W'⟩⟩ : ULift (Discrete (W' ⟶ W')))).fst)).hom.eq)).symm).trans
      (congrArg ((schemeStackMap q).app (LocallyDiscrete.mk (op D))).toFunctor.obj
        hNx'FstEq.symm))) with heuD
  set evD := hNxSndEq.trans ((congrArg ((SS T).map d.op.toLoc).toFunctor.obj ev0).trans
      hNx'SndEq.symm) with hevD
  refine ⟨euD, evD, ?_⟩
  have hNxFst : hNxT.hom.fst = eqToHom hNxFstEq := Discrete.hom_eq
  have hNxSnd : hNxT.hom.snd = eqToHom hNxSndEq := Discrete.hom_eq
  have hNx'Fst : hNx'T.hom.fst = eqToHom hNx'FstEq := Discrete.hom_eq
  have hNx'Snd : hNx'T.hom.snd = eqToHom hNx'SndEq := Discrete.hom_eq
  have hw := hNxT.hom.w
  have hw' := hNx'T.hom.w
  simp only [TauCeti.Stack.twoFiberProduct.map_obj_iso',
    TauCeti.Stack.twoFiberProduct.mapIso_hom] at hw hw'
  have ha''iso : ((x'.app (LocallyDiscrete.mk (op D))).toFunctor.obj
        (⟨⟨d⟩⟩ : ULift (Discrete (D ⟶ W')))).iso.hom =
      (p'.app (LocallyDiscrete.mk (op D))).toFunctor.map hNx'T.hom.fst ≫
        (((twoFibreProductStack p' v).toSchPseudofunctor.map
          (d.op.toLoc)).toFunctor.obj
          ((x'.app (LocallyDiscrete.mk (op W'))).toFunctor.obj
            (⟨⟨𝟙 W'⟩⟩ : ULift (Discrete (W' ⟶ W'))))).iso.hom ≫
        (v.app (LocallyDiscrete.mk (op D))).toFunctor.map (eqToHom hNx'SndEq.symm) := by
    have hα : (v.app (LocallyDiscrete.mk (op D))).toFunctor.map (eqToHom hNx'SndEq.symm) =
        ((v.app (LocallyDiscrete.mk (op D))).toFunctor.mapIso (eqToIso hNx'SndEq)).inv := rfl
    rw [hα, ← Category.assoc, Iso.eq_comp_inv]
    simp only [CategoryTheory.Functor.mapIso_hom, CategoryTheory.eqToIso.hom, ← hNx'Snd]
    exact hw'.symm
  calc ((x.app (LocallyDiscrete.mk (op D))).toFunctor.obj
          (⟨⟨d ≫ f⟩⟩ : ULift (Discrete (D ⟶ W)))).iso.hom ≫
        (v.app (LocallyDiscrete.mk (op D))).toFunctor.map (eqToHom evD)
      = ((x.app (LocallyDiscrete.mk (op D))).toFunctor.obj
            (⟨⟨d ≫ f⟩⟩ : ULift (Discrete (D ⟶ W)))).iso.hom ≫
          (v.app (LocallyDiscrete.mk (op D))).toFunctor.map hNxT.hom.snd ≫
          (v.app (LocallyDiscrete.mk (op D))).toFunctor.map
            (eqToHom (congrArg ((SS T).map d.op.toLoc).toFunctor.obj ev0)) ≫
          (v.app (LocallyDiscrete.mk (op D))).toFunctor.map
            (eqToHom hNx'SndEq.symm) := by
        show _ ≫ (v.app (LocallyDiscrete.mk (op D))).toFunctor.map
            (eqToHom (hNxSndEq.trans
              ((congrArg ((SS T).map d.op.toLoc).toFunctor.obj ev0).trans
                hNx'SndEq.symm))) = _
        rw [← eqToHom_trans hNxSndEq
            ((congrArg ((SS T).map d.op.toLoc).toFunctor.obj ev0).trans hNx'SndEq.symm),
          ← eqToHom_trans (congrArg ((SS T).map d.op.toLoc).toFunctor.obj ev0) hNx'SndEq.symm,
          CategoryTheory.Functor.map_comp,
          CategoryTheory.Functor.map_comp, ← hNxSnd]
    _ = (p.app (LocallyDiscrete.mk (op D))).toFunctor.map hNxT.hom.fst ≫
          (((twoFibreProductStack p v).toSchPseudofunctor.map
            (d.op.toLoc)).toFunctor.obj
            ((x.app (LocallyDiscrete.mk (op W'))).toFunctor.obj
              (⟨⟨f⟩⟩ : ULift (Discrete (W' ⟶ W))))).iso.hom ≫
          (v.app (LocallyDiscrete.mk (op D))).toFunctor.map
            (eqToHom (congrArg ((SS T).map d.op.toLoc).toFunctor.obj ev0)) ≫
          (v.app (LocallyDiscrete.mk (op D))).toFunctor.map
            (eqToHom hNx'SndEq.symm) := by
        simp only [← Category.assoc]
        rw [← hw]
    _ = (p.app (LocallyDiscrete.mk (op D))).toFunctor.map (eqToHom euD) ≫
          (cell.hom.as.app (LocallyDiscrete.mk (op D))).toNatTrans.app
            (((x'.app (LocallyDiscrete.mk (op D))).toFunctor.obj
              (⟨⟨d⟩⟩ : ULift (Discrete (D ⟶ W')))).fst) ≫
          ((x'.app (LocallyDiscrete.mk (op D))).toFunctor.obj
            (⟨⟨d⟩⟩ : ULift (Discrete (D ⟶ W')))).iso.hom := by
        rw [ha''iso]
        change (p.app (LocallyDiscrete.mk (op D))).toFunctor.map hNxT.hom.fst ≫
              (((TauCeti.Stack.twoFiberProduct p v).map d.op.toLoc).toFunctor.obj
                ((x.app (LocallyDiscrete.mk (op W'))).toFunctor.obj
                  (⟨⟨f⟩⟩ : ULift (Discrete (W' ⟶ W))))).iso.hom ≫
              (v.app (LocallyDiscrete.mk (op D))).toFunctor.map
                (eqToHom (congrArg ((SS T).map d.op.toLoc).toFunctor.obj ev0)) ≫
              (v.app (LocallyDiscrete.mk (op D))).toFunctor.map
                (eqToHom hNx'SndEq.symm) =
            (p.app (LocallyDiscrete.mk (op D))).toFunctor.map (eqToHom euD) ≫
              (cell.hom.as.app (LocallyDiscrete.mk (op D))).toNatTrans.app
                (((x'.app (LocallyDiscrete.mk (op D))).toFunctor.obj
                  (⟨⟨d⟩⟩ : ULift (Discrete (D ⟶ W')))).fst) ≫
              (p'.app (LocallyDiscrete.mk (op D))).toFunctor.map hNx'T.hom.fst ≫
              (((TauCeti.Stack.twoFiberProduct p' v).map d.op.toLoc).toFunctor.obj
                ((x'.app (LocallyDiscrete.mk (op W'))).toFunctor.obj
                  (⟨⟨𝟙 W'⟩⟩ : ULift (Discrete (W' ⟶ W'))))).iso.hom ≫
              (v.app (LocallyDiscrete.mk (op D))).toFunctor.map
                (eqToHom hNx'SndEq.symm)
        rw [heuD, ← eqToHom_trans hNxFstEq _,
          ← eqToHom_trans (congrArg ((SS P).map d.op.toLoc).toFunctor.obj eu0) _,
          ← eqToHom_trans (ULift.ext (Discrete.ext         (((schemeStackMap q).naturalityObjIso           (d.op.toLoc)           (((x'.app (LocallyDiscrete.mk (op W'))).toFunctor.obj             (⟨⟨𝟙 W'⟩⟩ : ULift (Discrete (W' ⟶ W')))).fst)).hom.eq)).symm) _]
        simp only [TauCeti.Stack.twoFiberProduct.map_obj_iso',
          TauCeti.Stack.twoFiberProduct.mapIso_hom]
        simp only [hNxFst, hNx'Fst, CategoryTheory.Functor.map_comp,
          Category.assoc]
        have hB1 : (v.naturality d.op.toLoc.as.toLoc).inv.toNatTrans.app
              (((x.app (LocallyDiscrete.mk (op W'))).toFunctor.obj
                (⟨⟨f⟩⟩ : ULift (Discrete (W' ⟶ W)))).snd) ≫
            (v.app (LocallyDiscrete.mk (op D))).toFunctor.map
              (eqToHom (congrArg ((SS T).map d.op.toLoc).toFunctor.obj ev0)) =
          (S.toSchPseudofunctor.map d.op.toLoc.as.toLoc).toFunctor.map
              ((v.app (LocallyDiscrete.mk (op W'))).toFunctor.map (eqToHom ev0)) ≫
            (v.naturality d.op.toLoc.as.toLoc).inv.toNatTrans.app
              (((x'.app (LocallyDiscrete.mk (op W'))).toFunctor.obj
                (⟨⟨𝟙 W'⟩⟩ : ULift (Discrete (W' ⟶ W')))).snd) := by
          have h := Pseudofunctor.StrongTrans.naturalityObjIso_inv_naturality v
            d.op.toLoc (eqToHom ev0)
          rw [Pseudofunctor.StrongTrans.naturalityObjIso_inv,
            Pseudofunctor.StrongTrans.naturalityObjIso_inv,
            show ((SS T).map d.op.toLoc).toFunctor.map (eqToHom ev0) =
              eqToHom (congrArg ((SS T).map d.op.toLoc).toFunctor.obj ev0) from
                CategoryTheory.eqToHom_map _ _] at h
          exact h.symm
        have hB2 : (p.naturality d.op.toLoc.as.toLoc).hom.toNatTrans.app
              (((x.app (LocallyDiscrete.mk (op W'))).toFunctor.obj
                (⟨⟨f⟩⟩ : ULift (Discrete (W' ⟶ W)))).fst) ≫
            (S.toSchPseudofunctor.map d.op.toLoc.as.toLoc).toFunctor.map
              ((p.app (LocallyDiscrete.mk (op W'))).toFunctor.map (eqToHom eu0)) =
          (p.app (LocallyDiscrete.mk (op D))).toFunctor.map
              (eqToHom (congrArg ((SS P).map d.op.toLoc).toFunctor.obj eu0)) ≫
            (p.naturality d.op.toLoc.as.toLoc).hom.toNatTrans.app
              (((schemeStackMap q).app (LocallyDiscrete.mk (op W'))).toFunctor.obj
                (((x'.app (LocallyDiscrete.mk (op W'))).toFunctor.obj
                  (⟨⟨𝟙 W'⟩⟩ : ULift (Discrete (W' ⟶ W')))).fst)) := by
          have h := Pseudofunctor.StrongTrans.naturalityObjIso_hom_naturality p
            d.op.toLoc (eqToHom eu0)
          rw [Pseudofunctor.StrongTrans.naturalityObjIso_hom,
            Pseudofunctor.StrongTrans.naturalityObjIso_hom,
            show ((SS P).map d.op.toLoc).toFunctor.map (eqToHom eu0) =
              eqToHom (congrArg ((SS P).map d.op.toLoc).toFunctor.obj eu0) from
                CategoryTheory.eqToHom_map _ _] at h
          exact h.symm
        have hB5a : (p.app (LocallyDiscrete.mk (op D))).toFunctor.map
              (eqToHom (congrArg ((schemeStackMap q).app
                (LocallyDiscrete.mk (op D))).toFunctor.obj hNx'FstEq.symm)) ≫
            (cell.hom.as.app (LocallyDiscrete.mk (op D))).toNatTrans.app
              (((x'.app (LocallyDiscrete.mk (op D))).toFunctor.obj
                (⟨⟨d⟩⟩ : ULift (Discrete (D ⟶ W')))).fst) =
          (cell.hom.as.app (LocallyDiscrete.mk (op D))).toNatTrans.app
              ((((TauCeti.Stack.twoFiberProduct p' v).map d.op.toLoc).toFunctor.obj
                ((x'.app (LocallyDiscrete.mk (op W'))).toFunctor.obj
                  (⟨⟨𝟙 W'⟩⟩ : ULift (Discrete (W' ⟶ W'))))).fst) ≫
            (p'.app (LocallyDiscrete.mk (op D))).toFunctor.map
              (eqToHom hNx'FstEq.symm) := by
          have h := (cell.hom.as.app (LocallyDiscrete.mk (op D))).toNatTrans.naturality
            (eqToHom hNx'FstEq.symm)
          have hmap : (((schemeStackMap q).vcomp p).app
                (LocallyDiscrete.mk (op D))).toFunctor.map (eqToHom hNx'FstEq.symm) =
              (p.app (LocallyDiscrete.mk (op D))).toFunctor.map
                (eqToHom (congrArg ((schemeStackMap q).app
                  (LocallyDiscrete.mk (op D))).toFunctor.obj hNx'FstEq.symm)) := by
            show (p.app (LocallyDiscrete.mk (op D))).toFunctor.map
                  (((schemeStackMap q).app (LocallyDiscrete.mk (op D))).toFunctor.map
                    (eqToHom hNx'FstEq.symm)) = _
            rw [CategoryTheory.eqToHom_map]
          rw [hmap] at h
          exact h
        have hnatqeq : ((schemeStackMap q).app (LocallyDiscrete.mk (op D))).toFunctor.obj
              (((SS P').map d.op.toLoc).toFunctor.obj
                (((x'.app (LocallyDiscrete.mk (op W'))).toFunctor.obj
                  (⟨⟨𝟙 W'⟩⟩ : ULift (Discrete (W' ⟶ W')))).fst)) =
            ((SS P).map d.op.toLoc).toFunctor.obj
              (((schemeStackMap q).app (LocallyDiscrete.mk (op W'))).toFunctor.obj
                (((x'.app (LocallyDiscrete.mk (op W'))).toFunctor.obj
                  (⟨⟨𝟙 W'⟩⟩ : ULift (Discrete (W' ⟶ W')))).fst)) :=
          ULift.ext (Discrete.ext
            (((schemeStackMap q).naturalityObjIso d.op.toLoc
              (((x'.app (LocallyDiscrete.mk (op W'))).toFunctor.obj
                (⟨⟨𝟙 W'⟩⟩ : ULift (Discrete (W' ⟶ W')))).fst)).hom.eq))
        have hB5bc' : (p.app (LocallyDiscrete.mk (op D))).toFunctor.map
              (eqToHom hnatqeq.symm) ≫
            (cell.hom.as.app (LocallyDiscrete.mk (op D))).toNatTrans.app
              ((((TauCeti.Stack.twoFiberProduct p' v).map d.op.toLoc).toFunctor.obj
                ((x'.app (LocallyDiscrete.mk (op W'))).toFunctor.obj
                  (⟨⟨𝟙 W'⟩⟩ : ULift (Discrete (W' ⟶ W'))))).fst) ≫
            (p'.naturality d.op.toLoc).hom.toNatTrans.app
              (((x'.app (LocallyDiscrete.mk (op W'))).toFunctor.obj
                (⟨⟨𝟙 W'⟩⟩ : ULift (Discrete (W' ⟶ W')))).fst) =
          (p.naturality d.op.toLoc).hom.toNatTrans.app
              (((schemeStackMap q).app (LocallyDiscrete.mk (op W'))).toFunctor.obj
                (((x'.app (LocallyDiscrete.mk (op W'))).toFunctor.obj
                  (⟨⟨𝟙 W'⟩⟩ : ULift (Discrete (W' ⟶ W')))).fst)) ≫
            (S.toSchPseudofunctor.map d.op.toLoc).toFunctor.map
              ((cell.hom.as.app (LocallyDiscrete.mk (op W'))).toNatTrans.app
                (((x'.app (LocallyDiscrete.mk (op W'))).toFunctor.obj
                  (⟨⟨𝟙 W'⟩⟩ : ULift (Discrete (W' ⟶ W')))).fst)) := by
          have hcellnat := Pseudofunctor.StrongTrans.app_comp_naturalityObjIso_hom
            cell.hom d.op.toLoc
            (((x'.app (LocallyDiscrete.mk (op W'))).toFunctor.obj
              (⟨⟨𝟙 W'⟩⟩ : ULift (Discrete (W' ⟶ W')))).fst)
          rw [Pseudofunctor.StrongTrans.naturalityObjIso_hom,
            Pseudofunctor.StrongTrans.naturalityObjIso_hom] at hcellnat
          have hvcomp : (((schemeStackMap q).vcomp p).naturality
                d.op.toLoc).hom.toNatTrans.app
                (((x'.app (LocallyDiscrete.mk (op W'))).toFunctor.obj
                  (⟨⟨𝟙 W'⟩⟩ : ULift (Discrete (W' ⟶ W')))).fst) =
              (p.app (LocallyDiscrete.mk (op D))).toFunctor.map
                  (((schemeStackMap q).naturality d.op.toLoc).hom.toNatTrans.app
                    (((x'.app (LocallyDiscrete.mk (op W'))).toFunctor.obj
                      (⟨⟨𝟙 W'⟩⟩ : ULift (Discrete (W' ⟶ W')))).fst)) ≫
                (p.naturality d.op.toLoc).hom.toNatTrans.app
                  (((schemeStackMap q).app (LocallyDiscrete.mk (op W'))).toFunctor.obj
                    (((x'.app (LocallyDiscrete.mk (op W'))).toFunctor.obj
                      (⟨⟨𝟙 W'⟩⟩ : ULift (Discrete (W' ⟶ W')))).fst)) :=
            Pseudofunctor.StrongTrans.comp_naturality_hom_app
              (schemeStackMap q) p d.op.toLoc _
          have hnatq : ((schemeStackMap q).naturality d.op.toLoc).hom.toNatTrans.app
                (((x'.app (LocallyDiscrete.mk (op W'))).toFunctor.obj
                  (⟨⟨𝟙 W'⟩⟩ : ULift (Discrete (W' ⟶ W')))).fst) =
              eqToHom hnatqeq := by
            rw [← Pseudofunctor.StrongTrans.naturalityObjIso_hom]
            exact Discrete.hom_eq
          have he1 : ((((TauCeti.Stack.twoFiberProduct p' v).map d.op.toLoc).toFunctor.obj
                ((x'.app (LocallyDiscrete.mk (op W'))).toFunctor.obj
                  (⟨⟨𝟙 W'⟩⟩ : ULift (Discrete (W' ⟶ W'))))).fst) =
              ((SS P').map d.op.toLoc).toFunctor.obj
                (((x'.app (LocallyDiscrete.mk (op W'))).toFunctor.obj
                  (⟨⟨𝟙 W'⟩⟩ : ULift (Discrete (W' ⟶ W')))).fst) :=
            TauCeti.Stack.twoFiberProduct.map_obj_fst' p' v d.op.toLoc _
          show (p.app (LocallyDiscrete.mk (op D))).toFunctor.map
                (eqToHom hnatqeq.symm) ≫
              (cell.hom.as.app (LocallyDiscrete.mk (op D))).toNatTrans.app
                (((SS P').map d.op.toLoc).toFunctor.obj
                  (((x'.app (LocallyDiscrete.mk (op W'))).toFunctor.obj
                    (⟨⟨𝟙 W'⟩⟩ : ULift (Discrete (W' ⟶ W')))).fst)) ≫
              (p'.naturality d.op.toLoc).hom.toNatTrans.app
                (((x'.app (LocallyDiscrete.mk (op W'))).toFunctor.obj
                  (⟨⟨𝟙 W'⟩⟩ : ULift (Discrete (W' ⟶ W')))).fst) =
            (p.naturality d.op.toLoc).hom.toNatTrans.app
                (((schemeStackMap q).app (LocallyDiscrete.mk (op W'))).toFunctor.obj
                  (((x'.app (LocallyDiscrete.mk (op W'))).toFunctor.obj
                    (⟨⟨𝟙 W'⟩⟩ : ULift (Discrete (W' ⟶ W')))).fst)) ≫
              (S.toSchPseudofunctor.map d.op.toLoc).toFunctor.map
                ((cell.hom.as.app (LocallyDiscrete.mk (op W'))).toNatTrans.app
                  (((x'.app (LocallyDiscrete.mk (op W'))).toFunctor.obj
                    (⟨⟨𝟙 W'⟩⟩ : ULift (Discrete (W' ⟶ W')))).fst))
          rw [hcellnat, hvcomp, hnatq]
          simp [← CategoryTheory.Functor.map_comp, eqToHom_trans]
        have hB5bc : (p.app (LocallyDiscrete.mk (op D))).toFunctor.map
              (eqToHom hnatqeq.symm) ≫
            (cell.hom.as.app (LocallyDiscrete.mk (op D))).toNatTrans.app
              ((((TauCeti.Stack.twoFiberProduct p' v).map d.op.toLoc).toFunctor.obj
                ((x'.app (LocallyDiscrete.mk (op W'))).toFunctor.obj
                  (⟨⟨𝟙 W'⟩⟩ : ULift (Discrete (W' ⟶ W'))))).fst) ≫
            (Pseudofunctor.StrongTrans.naturality p' d.op.toLoc.as.toLoc).hom.toNatTrans.app
              (((x'.app (LocallyDiscrete.mk (op W'))).toFunctor.obj
                (⟨⟨𝟙 W'⟩⟩ : ULift (Discrete (W' ⟶ W')))).fst) =
          (p.naturality d.op.toLoc.as.toLoc).hom.toNatTrans.app
              (((schemeStackMap q).app (LocallyDiscrete.mk (op W'))).toFunctor.obj
                (((x'.app (LocallyDiscrete.mk (op W'))).toFunctor.obj
                  (⟨⟨𝟙 W'⟩⟩ : ULift (Discrete (W' ⟶ W')))).fst)) ≫
            (S.toSchPseudofunctor.map d.op.toLoc.as.toLoc).toFunctor.map
              ((cell.hom.as.app (LocallyDiscrete.mk (op W'))).toNatTrans.app
                (((x'.app (LocallyDiscrete.mk (op W'))).toFunctor.obj
                  (⟨⟨𝟙 W'⟩⟩ : ULift (Discrete (W' ⟶ W')))).fst)) :=
          hB5bc'
        have hcomp : (S.toSchPseudofunctor.map d.op.toLoc.as.toLoc).toFunctor.map
              (((x.app (LocallyDiscrete.mk (op W'))).toFunctor.obj
                (⟨⟨f⟩⟩ : ULift (Discrete (W' ⟶ W)))).iso.hom) ≫
            (S.toSchPseudofunctor.map d.op.toLoc.as.toLoc).toFunctor.map
              ((v.app (LocallyDiscrete.mk (op W'))).toFunctor.map (eqToHom ev0)) =
          (S.toSchPseudofunctor.map d.op.toLoc.as.toLoc).toFunctor.map
            ((((x.app (LocallyDiscrete.mk (op W'))).toFunctor.obj
                (⟨⟨f⟩⟩ : ULift (Discrete (W' ⟶ W)))).iso.hom ≫
              (v.app (LocallyDiscrete.mk (op W'))).toFunctor.map (eqToHom ev0))) :=
          (CategoryTheory.Functor.map_comp _ _ _).symm
        have hcomp2 : (p.app (LocallyDiscrete.mk (op D))).toFunctor.map
              (eqToHom hNxFstEq) ≫
            (p.app (LocallyDiscrete.mk (op D))).toFunctor.map
              (eqToHom (congrArg ((SS P).map d.op.toLoc).toFunctor.obj eu0)) =
          (p.app (LocallyDiscrete.mk (op D))).toFunctor.map
            (eqToHom (hNxFstEq.trans
              (congrArg ((SS P).map d.op.toLoc).toFunctor.obj eu0))) := by
          rw [← CategoryTheory.Functor.map_comp, eqToHom_trans]
        have hcancel : (p'.app (LocallyDiscrete.mk (op D))).toFunctor.map
              (eqToHom hNx'FstEq.symm) ≫
            (p'.app (LocallyDiscrete.mk (op D))).toFunctor.map
              (eqToHom hNx'FstEq) = 𝟙 _ := by
          simp [← CategoryTheory.Functor.map_comp, eqToHom_trans]
        have hB1r : ∀ {Z : S.toSchPseudofunctor.obj (LocallyDiscrete.mk (op D))}
            (h : _ ⟶ Z), _ := fun h => congrArg (· ≫ h) hB1
        have hcompr : ∀ {Z : S.toSchPseudofunctor.obj (LocallyDiscrete.mk (op D))}
            (h : _ ⟶ Z), _ := fun h => congrArg (· ≫ h) hcomp
        have hB2r : ∀ {Z : S.toSchPseudofunctor.obj (LocallyDiscrete.mk (op D))}
            (h : _ ⟶ Z), _ := fun h => congrArg (· ≫ h) hB2
        have hcomp2r : ∀ {Z : S.toSchPseudofunctor.obj (LocallyDiscrete.mk (op D))}
            (h : _ ⟶ Z), _ := fun h => congrArg (· ≫ h) hcomp2
        have hB5ar : ∀ {Z : S.toSchPseudofunctor.obj (LocallyDiscrete.mk (op D))}
            (h : _ ⟶ Z), _ := fun h => congrArg (· ≫ h) hB5a
        have hcancelr : ∀ {Z : S.toSchPseudofunctor.obj (LocallyDiscrete.mk (op D))}
            (h : _ ⟶ Z), _ := fun h => congrArg (· ≫ h) hcancel
        have hB5bcr : ∀ {Z : S.toSchPseudofunctor.obj (LocallyDiscrete.mk (op D))}
            (h : _ ⟶ Z), _ := fun h => congrArg (· ≫ h) hB5bc
        rw [← Category.assoc ((p.app (LocallyDiscrete.mk (op D))).toFunctor.map (eqToHom (congrArg ((schemeStackMap q).app (LocallyDiscrete.mk (op D))).toFunctor.obj hNx'FstEq.symm))) ((cell.hom.as.app (LocallyDiscrete.mk (op D))).toNatTrans.app (((x'.app (LocallyDiscrete.mk (op D))).toFunctor.obj (⟨⟨d⟩⟩ : ULift (Discrete (D ⟶ W')))).fst)), hB5a]
        rw [Category.assoc ((cell.hom.as.app (LocallyDiscrete.mk (op D))).toNatTrans.app ((((TauCeti.Stack.twoFiberProduct p' v).map d.op.toLoc).toFunctor.obj ((x'.app (LocallyDiscrete.mk (op W'))).toFunctor.obj (⟨⟨𝟙 W'⟩⟩ : ULift (Discrete (W' ⟶ W'))))).fst)) ((p'.app (LocallyDiscrete.mk (op D))).toFunctor.map (eqToHom hNx'FstEq.symm))]
        rw [← Category.assoc ((p'.app (LocallyDiscrete.mk (op D))).toFunctor.map (eqToHom hNx'FstEq.symm)) ((p'.app (LocallyDiscrete.mk (op D))).toFunctor.map (eqToHom hNx'FstEq)), hcancel, Category.id_comp]
        rw [← Category.assoc ((cell.hom.as.app (LocallyDiscrete.mk (op D))).toNatTrans.app ((((TauCeti.Stack.twoFiberProduct p' v).map d.op.toLoc).toFunctor.obj ((x'.app (LocallyDiscrete.mk (op W'))).toFunctor.obj (⟨⟨𝟙 W'⟩⟩ : ULift (Discrete (W' ⟶ W'))))).fst)) ((Pseudofunctor.StrongTrans.naturality p' d.op.toLoc.as.toLoc).hom.toNatTrans.app (((x'.app (LocallyDiscrete.mk (op W'))).toFunctor.obj (⟨⟨𝟙 W'⟩⟩ : ULift (Discrete (W' ⟶ W')))).fst))]
        rw [← Category.assoc ((p.app (LocallyDiscrete.mk (op D))).toFunctor.map (eqToHom hnatqeq.symm)), hB5bc]
        rw [← Category.assoc ((v.naturality d.op.toLoc.as.toLoc).inv.toNatTrans.app (((x.app (LocallyDiscrete.mk (op W'))).toFunctor.obj (⟨⟨f⟩⟩ : ULift (Discrete (W' ⟶ W)))).snd)) ((v.app (LocallyDiscrete.mk (op D))).toFunctor.map (eqToHom (congrArg ((SS T).map d.op.toLoc).toFunctor.obj ev0))), hB1]
        rw [Category.assoc ((S.toSchPseudofunctor.map d.op.toLoc.as.toLoc).toFunctor.map ((v.app (LocallyDiscrete.mk (op W'))).toFunctor.map (eqToHom ev0))) ((v.naturality d.op.toLoc.as.toLoc).inv.toNatTrans.app (((x'.app (LocallyDiscrete.mk (op W'))).toFunctor.obj (⟨⟨𝟙 W'⟩⟩ : ULift (Discrete (W' ⟶ W')))).snd))]
        rw [← Category.assoc ((S.toSchPseudofunctor.map d.op.toLoc.as.toLoc).toFunctor.map (((x.app (LocallyDiscrete.mk (op W'))).toFunctor.obj (⟨⟨f⟩⟩ : ULift (Discrete (W' ⟶ W)))).iso.hom)) ((S.toSchPseudofunctor.map d.op.toLoc.as.toLoc).toFunctor.map ((v.app (LocallyDiscrete.mk (op W'))).toFunctor.map (eqToHom ev0))), hcomp, hcell0,
          CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
        simp only [Category.assoc]
        rw [← Category.assoc ((p.naturality d.op.toLoc.as.toLoc).hom.toNatTrans.app (((x.app (LocallyDiscrete.mk (op W'))).toFunctor.obj (⟨⟨f⟩⟩ : ULift (Discrete (W' ⟶ W)))).fst)) ((S.toSchPseudofunctor.map d.op.toLoc.as.toLoc).toFunctor.map ((p.app (LocallyDiscrete.mk (op W'))).toFunctor.map (eqToHom eu0))), hB2]
        simp only [Category.assoc]
        · exact congrArg _
            ((TauCeti.Stack.twoFiberProduct.map_obj_fst' p' v d.op.toLoc _).symm.trans
              hNx'FstEq.symm)
        · exact (ULift.ext (Discrete.ext
              (((schemeStackMap q).naturalityObjIso d.op.toLoc _).hom.eq))).symm.trans
            (congrArg _
              ((TauCeti.Stack.twoFiberProduct.map_obj_fst' p' v d.op.toLoc _).symm.trans
                hNx'FstEq.symm))
        · exact (TauCeti.Stack.twoFiberProduct.map_obj_fst' p v d.op.toLoc _).trans
            ((congrArg _ eu0).trans
              ((ULift.ext (Discrete.ext
                  (((schemeStackMap q).naturalityObjIso d.op.toLoc _).hom.eq))).symm.trans
                (congrArg _
                  ((TauCeti.Stack.twoFiberProduct.map_obj_fst' p' v d.op.toLoc _).symm.trans
                    hNx'FstEq.symm))))

set_option backward.isDefEq.respectTransparency false in
/-- Restricting a compatible atlas lift along an étale refinement of the source chart gives
a compatible lift for the restricted chart. -/
@[blueprint "relative_ambient_difference_add_compose_chartwise_restrict"]
theorem relativeAmbientAtlasLift_restrict_addCompose
    {S : StackInGroupoids.{0}} {P P' T W W' D : Scheme.{0}}
    (p : SS P ⟶ S.toSchPseudofunctor) (p' : SS P' ⟶ S.toSchPseudofunctor)
    (v : SS T ⟶ S.toSchPseudofunctor)
    (x : StackInGroupoids.Hom (schemeStack W) (twoFibreProductStack p v))
    (x' : StackInGroupoids.Hom (schemeStack W') (twoFibreProductStack p' v))
    (q : P' ⟶ P)
    (cell : (show SS P' ⟶ S.toSchPseudofunctor from (schemeStackMap q).vcomp p) ≅ p')
    (d : D ⟶ W') (f : W' ⟶ W)
    (hf : IsRelativeAmbientAtlasLift p p' v x x' q f cell) :
    IsRelativeAmbientAtlasLift p p' v x ((schemeStackMap d).vcomp x') q (d ≫ f) cell := by
  rw [IsRelativeAmbientAtlasLift_eq] at hf ⊢
  obtain ⟨eu0, ev0, hcell0⟩ := hf
  obtain ⟨euD, evD, hcell⟩ := restrictCell_addCompose p p' v x x' q cell d f eu0 ev0 hcell0
  exact ⟨euD, evD, hcell⟩


set_option backward.isDefEq.respectTransparency false in
/-- Final assembly of the local lift: packaging an étale affine refinement carrying a
compatible lift and the closed-pullback agreement into the existential conclusion. -/
@[blueprint "relative_ambient_difference_add_compose_chartwise_local_lift_final"]
theorem localLiftFinal_addCompose
    {S : StackInGroupoids.{0}} {P P' U' T W W' D : Scheme.{0}}
    (p : SS P ⟶ S.toSchPseudofunctor) (p' : SS P' ⟶ S.toSchPseudofunctor)
    (v : SS T ⟶ S.toSchPseudofunctor)
    (x : StackInGroupoids.Hom (schemeStack W) (twoFibreProductStack p v))
    (x' : StackInGroupoids.Hom (schemeStack W') (twoFibreProductStack p' v))
    (q₁ : P' ⟶ P)
    (cell₁ : (show SS P' ⟶ S.toSchPseudofunctor from (schemeStackMap q₁).vcomp p) ≅ p')
    (r' : W' ⟶ P') (i' : U' ⟶ P') (f₀ : W' ⟶ W) (z₀ : ↥(pullback r' i'))
    (hD : IsAffine D) (d : D ⟶ W') (hd : Etale d) (K : D ⟶ W)
    (hK : IsRelativeAmbientAtlasLift p p' v x ((schemeStackMap d).vcomp x') q₁ K cell₁)
    (hagree : pullback.fst (d ≫ r') i' ≫ (d ≫ f₀) =
      pullback.fst (d ≫ r') i' ≫ K)
    (hy : ∃ y : ↥(pullback (d ≫ r') i'),
      ((pullback.lift (pullback.fst (d ≫ r') i' ≫ d) (pullback.snd (d ≫ r') i')
          (by rw [Category.assoc]; exact pullback.condition) :
          pullback (d ≫ r') i' ⟶ pullback r' i') y) = z₀) :
    ∃ (D : Scheme.{0}) (_ : IsAffine D) (d : D ⟶ W') (_ : Etale d) (K : D ⟶ W),
      IsRelativeAmbientAtlasLift p p' v x ((schemeStackMap d).vcomp x') q₁ K cell₁ ∧
      pullback.fst (d ≫ r') i' ≫ (d ≫ f₀) = pullback.fst (d ≫ r') i' ≫ K ∧
      ∃ y : ↥(pullback (d ≫ r') i'),
        ((pullback.lift (pullback.fst (d ≫ r') i' ≫ d) (pullback.snd (d ≫ r') i')
            (by rw [Category.assoc]; exact pullback.condition) :
            pullback (d ≫ r') i' ⟶ pullback r' i') y) = z₀ :=
  ⟨D, hD, d, hd, K, hK, hagree, hy⟩

end HodgeAtoms.Stack
