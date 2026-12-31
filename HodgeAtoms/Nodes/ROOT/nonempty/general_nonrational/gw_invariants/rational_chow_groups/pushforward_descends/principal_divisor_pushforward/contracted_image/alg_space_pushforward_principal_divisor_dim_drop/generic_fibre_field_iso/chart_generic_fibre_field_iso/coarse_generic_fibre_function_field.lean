module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.AlgebraicCycle.OverField
public import TauCeti.AlgebraicGeometry.AlgebraicCycle.Principal
public import HodgeAtoms.Nodes.def.stack_layer.users.chow_quotient.normalization_pushforward_proper
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.dm_stack_principal_divisor
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.coarse_moduli_space_dm_stack
import HodgeAtoms.Nodes.«def».chow.stack_coarse_generic_function_field
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.coarsePairNativeComparison
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.substackFunctionField.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.integral_points_generic
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.points_map_of_scheme
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_surjective
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child4
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.etale_quotient_chart.representable_of_fiberwise_equiv
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.stack_points_map_continuous
import HodgeAtoms.Nodes.«def».chow.stack_point_of_object.api
import HodgeAtoms.Nodes.«def».chow.stack_points_topology.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle
import HodgeAtoms.Nodes.«def».chow.stack_chow_scheme.div_forward.coeff_eq.genericPointEvaluation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.contracted_image.alg_space_pushforward_principal_divisor_dim_drop.generic_fibre_field_iso.chart_generic_fibre_field_iso.generic_fibre_chart_surjective
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofObj_app_schemeMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.dm_integral_substack_generic_point_eq.stack_points_generic_eq_qs_base
import TauCeti.AlgebraicGeometry.Morphisms.Dominant
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence.bicategoricalEquivalence_hom_app_obj
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api
import HodgeAtoms.Nodes.«def».stack_layer.spec_of_field.api
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition.homOfStrongTrans_app
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf
import TauCeti.AlgebraicGeometry.ResidueField
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.coarse_open_point_map
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.coarse_open_point_map.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.dense_affine_open.decent_algebraic_space_points_closure_eq

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

private theorem genericFibre_fieldIso_chartGenericFibreFieldIso_chartAppObj
    {X : StackInGroupoids.{u}} {G : SchPseudofunctor.{u}} {S₀ : Scheme.{u}}
    {φsrc : X.toSchPseudofunctor.StrongTrans G}
    {tB : (schemeStack S₀).toSchPseudofunctor.StrongTrans G}
    (R : SpaceRep φsrc tB) {F : Scheme.{u}} (e : yoneda.obj F ≅ R.space)
    {S : Scheme.{u}} (u : S ⟶ F) :
    ((((HodgeAtoms.Stack.ofPresheafHom e.hom).vcomp
        (R.bicategoricalEquivalence.hom.vcomp
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} φsrc tB))).app
        (.mk (op S))).toFunctor.obj
      (show (schemeStack F).toSchPseudofunctor.obj (.mk (op S)) from ⟨⟨u⟩⟩)) =
      ((R.equiv (op S)).obj ⟨⟨e.hom.app (op S) u⟩⟩).fst := by
  have h0 : ((HodgeAtoms.Stack.ofPresheafHom e.hom).app (.mk (op S))).toFunctor.obj
      (show (schemeStack F).toSchPseudofunctor.obj (.mk (op S)) from ⟨⟨u⟩⟩) =
      (⟨⟨e.hom.app (op S) u⟩⟩ : ULift.{u + 1} (Discrete (R.space.obj (op S)))) := rfl
  change ((R.bicategoricalEquivalence.hom.app (.mk (op S))).toFunctor.obj
    (((HodgeAtoms.Stack.ofPresheafHom e.hom).app (.mk (op S))).toFunctor.obj
      (show (schemeStack F).toSchPseudofunctor.obj (.mk (op S)) from ⟨⟨u⟩⟩))).fst = _
  rw [h0]
  exact congrArg (fun c => c.fst)
    (SpaceRep.bicategoricalEquivalence_hom_app_obj R (op S) ⟨⟨e.hom.app (op S) u⟩⟩)

private theorem genericFibre_fieldIso_chartGenericFibreFieldIso_coarseGenericFibreBetaGeneric {K : Type u}
    [Field K]
    (M₁ M₂ : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))))
    (hM₂_int : integralAlgebraicSpace M₂.left)
    (B : Scheme.{u}) (jB : yoneda.obj B ⟶ M₂.left.obj) [IsIntegral B]
    (hjB_dense : DenseRange (Points.map jB))
    (MW₁ : IntegralClosedSubstack (StackOver.ofAlgSpace M₁))
    (νM₁ : normalizationDatum (StackOver.ofAlgSpace M₁) MW₁)
    (φsrc : νM₁.source.X.toSchPseudofunctor.StrongTrans
      (StackOver.ofAlgSpace M₂).X.toSchPseudofunctor)
    (tB : (schemeStack (Spec (B.residueField (genericPoint B)))).toSchPseudofunctor.StrongTrans
      (StackOver.ofAlgSpace M₂).X.toSchPseudofunctor)
    (htB : tB = HodgeAtoms.Stack.ofPresheafHom
      (yoneda.map (B.fromSpecResidueField (genericPoint B)) ≫ jB))
    (R : SpaceRep φsrc tB)
    (F : Scheme.{u}) [IsIntegral F] (e : yoneda.obj F ≅ R.space)
    {ξ : StackPoints νM₁.source.X}
    (hξgen : closure ({ξ} : Set (StackPoints νM₁.source.X)) = Set.univ) :
    coarseOpenPointMap φsrc ξ =
      Points.map jB (schemePoint B (genericPoint B)) := by
  subst htB
  have hschemePoint_surj : ∀ (T : Scheme.{u}), Function.Surjective (schemePoint T) := by
    intro T p
    obtain ⟨ξp, rfl⟩ := Points.exists_rep p
    obtain ⟨-, hne⟩ := isSpecOfField_subsingleton ξp.isSpecOfField
    let s : ξp.S := Classical.choice hne
    let m : ξp.S ⟶ T := yoneda.preimage (yonedaEquiv.symm ξp.x)
    refine ⟨m s, ?_⟩
    rw [← schemePoint_map, schemePoint_eq, Points.map_mk]
    apply Points.sound
    refine ⟨Spec (ξp.S.residueField s), ⟨_, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _,
      ξp.S.fromSpecResidueField s, ?_⟩
    simp [m, CategoryTheory.yonedaEquiv, CategoryTheory.yoneda]
  have hgenB : closure ({Points.map jB (schemePoint B (genericPoint B))} :
      Set (Points M₂.left.obj)) = Set.univ := by
    have hcontB : Continuous (fun v : B => Points.map jB (schemePoint B v)) :=
      continuous_iSup_rng (i := B)
        (continuous_iSup_rng (i := jB) continuous_coinduced_rng)
    have hd : Dense ({genericPoint B} : Set B) := by
      rw [dense_iff_closure_eq]
      exact @genericPoint_closure ↥B _ _ _
    have hsub : Set.range (fun v : B => Points.map jB (schemePoint B v)) ⊆
        closure ({Points.map jB (schemePoint B (genericPoint B))} : Set (Points M₂.left.obj)) := by
      have h := hcontB.range_subset_closure_image_dense
        (s := ({genericPoint B} : Set B)) hd
      rwa [Set.image_singleton] at h
    have hrange : Set.range (fun v : B => Points.map jB (schemePoint B v)) =
        Set.range (Points.map jB) := by
      ext y
      constructor
      · rintro ⟨v, rfl⟩
        exact ⟨schemePoint B v, rfl⟩
      · rintro ⟨p, rfl⟩
        obtain ⟨b, hb⟩ := hschemePoint_surj B p
        exact ⟨b, by simp [hb]⟩
    apply Set.eq_univ_of_univ_subset
    rw [← hjB_dense.closure_range, ← hrange]
    exact closure_minimal hsub isClosed_closure
  have hβsrc_pt : coarseOpenPointMap φsrc ξ =
      Points.map jB (schemePoint B (genericPoint B)) := by
    -- A point of `F` over the generic point gives a source point over it.
    let LF : Scheme.{u} := Spec (F.residueField (genericPoint F))
    have hLFspec : IsSpecOfField LF :=
      IsSpecOfField.ofSpec (F.residueField (genericPoint F)) (Field.toIsField _)
    let rL : R.space.obj (op LF) :=
      R.space.map (F.fromSpecResidueField (genericPoint F)).op (e.hom.app (op F) (𝟙 F))
    let cL := (R.equiv (op LF)).obj
      (show ULift.{u + 1} (Discrete (R.space.obj (op LF))) from ⟨⟨rL⟩⟩)
    let pFsrcPt : StackPoints νM₁.source.X :=
      StackPoints.mk ⟨LF, hLFspec, cL.fst⟩
    have hFsrc : coarseOpenPointMap φsrc pFsrcPt =
        Points.map jB (schemePoint B (genericPoint B)) := by
      have hpt1 : pt M₂.left.obj ((φsrc.app (.mk (op LF))).toFunctor.obj cL.fst) =
          pt M₂.left.obj
            (((HodgeAtoms.Stack.ofPresheafHom
              (yoneda.map (B.fromSpecResidueField (genericPoint B)) ≫ jB)).app
              (.mk (op LF))).toFunctor.obj cL.snd) :=
        hom_eq _ cL.iso.hom
      have hpt2 : pt M₂.left.obj
            (((HodgeAtoms.Stack.ofPresheafHom
              (yoneda.map (B.fromSpecResidueField (genericPoint B)) ≫ jB)).app
              (.mk (op LF))).toFunctor.obj cL.snd) =
          jB.app (op LF)
            ((pt (yoneda.obj (Spec (B.residueField (genericPoint B)))) cL.snd) ≫
              B.fromSpecResidueField (genericPoint B)) := by
        calc pt M₂.left.obj
              (((HodgeAtoms.Stack.ofPresheafHom
                (yoneda.map (B.fromSpecResidueField (genericPoint B)) ≫ jB)).app
                (.mk (op LF))).toFunctor.obj cL.snd)
            = (yoneda.map (B.fromSpecResidueField (genericPoint B)) ≫ jB).app (op LF)
                (pt (yoneda.obj (Spec (B.residueField (genericPoint B)))) cL.snd) := rfl
          _ = jB.app (op LF)
              ((pt (yoneda.obj (Spec (B.residueField (genericPoint B)))) cL.snd) ≫
                B.fromSpecResidueField (genericPoint B)) := rfl
      have hnat : M₂.left.obj.map
            (pt (yoneda.obj (Spec (B.residueField (genericPoint B)))) cL.snd).op
            (jB.app _ (B.fromSpecResidueField (genericPoint B))) =
          jB.app (op LF)
            ((pt (yoneda.obj (Spec (B.residueField (genericPoint B)))) cL.snd) ≫
              B.fromSpecResidueField (genericPoint B)) := by
        rw [← jB.naturality_apply]
        rfl
      simp only [pFsrcPt, StackPoints.mk, coarseOpenPointMap, StackPoints.lift,
        schemePoint_eq, Points.map_mk]
      apply Points.sound
      refine ⟨LF, hLFspec, 𝟙 LF,
        pt (yoneda.obj (Spec (B.residueField (genericPoint B)))) cL.snd, ?_⟩
      show M₂.left.obj.map (𝟙 LF).op
          (pt M₂.left.obj ((φsrc.app (.mk (op LF))).toFunctor.obj cL.fst)) =
        M₂.left.obj.map
          (pt (yoneda.obj (Spec (B.residueField (genericPoint B)))) cL.snd).op
          (jB.app _ (B.fromSpecResidueField (genericPoint B)))
      rw [hnat, ← hpt2, ← hpt1]
      simp
    have hcalc : ∀ {T : Scheme.{u}}
        (t : StackInGroupoids.Hom (schemeStack T) νM₁.source.X) (z : T),
        coarseOpenPointMap φsrc (StackPoints.ofScheme t z)
          = Points.map (homOfStrongTrans (t.vcomp φsrc)) (schemePoint T z) := by
      intro T t z
      have hnatpt : pt M₂.left.obj
          ((φsrc.app (.mk (op (Spec (T.residueField z))))).toFunctor.obj
            (((νM₁.source.X).toSchPseudofunctor.map
              (T.fromSpecResidueField z).op.toLoc).toFunctor.obj
              ((t.app (.mk (op T))).toFunctor.obj
                (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)))) =
        pt M₂.left.obj
          ((φsrc.app (.mk (op (Spec (T.residueField z))))).toFunctor.obj
            ((t.app (.mk (op (Spec (T.residueField z))))).toFunctor.obj
              (((schemeStack T).toSchPseudofunctor.map
                (T.fromSpecResidueField z).op.toLoc).toFunctor.obj
                (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)))) :=
        hom_eq _ (((φsrc.app (.mk (op (Spec (T.residueField z))))).toFunctor.map
          ((Cat.Hom.toNatIso (t.naturality (T.fromSpecResidueField z).op.toLoc)).app _).inv))
      simp only [StackPoints.ofScheme_eq_ofObj, StackPoints.ofObj_eq_quot_mk,
        coarseOpenPointMap, StackPoints.lift, schemePoint_eq, Points.map_mk]
      congr 1
      congr 1
    have hβsrc_cont : Continuous (coarseOpenPointMap φsrc) := by
      rw [continuous_def]
      intro O hO
      rw [StackPoints.isOpen_iff_ofScheme]
      intro T t
      have heq : (StackPoints.ofScheme t) ⁻¹' ((coarseOpenPointMap φsrc) ⁻¹' O)
          = (fun z : T => Points.map (homOfStrongTrans (t.vcomp φsrc)) (schemePoint T z)) ⁻¹' O := by
        ext z
        simp only [Set.mem_preimage]
        rw [hcalc t z]
      rw [heq]
      have hO' := hO
      rw [isOpen_iSup_iff] at hO'
      specialize hO' T
      rw [isOpen_iSup_iff] at hO'
      specialize hO' (homOfStrongTrans (t.vcomp φsrc))
      rw [isOpen_coinduced] at hO'
      exact hO'
    have hβsrc_dense : DenseRange (coarseOpenPointMap φsrc) := by
      intro y
      have hy : y ∈ closure ({Points.map jB (schemePoint B (genericPoint B))} :
          Set (Points M₂.left.obj)) := by
        rw [hgenB]; exact Set.mem_univ y
      have hsubq0 : ({Points.map jB (schemePoint B (genericPoint B))} :
          Set (Points M₂.left.obj)) ⊆ Set.range (coarseOpenPointMap φsrc) :=
        Set.singleton_subset_iff.mpr ⟨pFsrcPt, hFsrc⟩
      exact closure_mono hsubq0 hy
    have hβξ_closure : closure ({coarseOpenPointMap φsrc ξ} :
        Set (Points M₂.left.obj)) = Set.univ := by
      apply Set.eq_univ_of_forall
      intro y
      have hsub : Set.range (coarseOpenPointMap φsrc) ⊆
          closure ({coarseOpenPointMap φsrc ξ} : Set (Points M₂.left.obj)) := by
        calc Set.range (coarseOpenPointMap φsrc)
            = coarseOpenPointMap φsrc '' closure ({ξ} :
                Set (StackPoints νM₁.source.X)) := by
              rw [hξgen, Set.image_univ]
          _ ⊆ closure ({coarseOpenPointMap φsrc ξ} :
                Set (Points M₂.left.obj)) := by
              simpa using image_closure_subset_closure_image hβsrc_cont
                (s := ({ξ} : Set (StackPoints νM₁.source.X)))
      have hy : y ∈ closure (Set.range (coarseOpenPointMap φsrc)) := by
        rw [hβsrc_dense.closure_range]; exact Set.mem_univ y
      exact closure_minimal hsub isClosed_closure hy
    apply decent_algebraic_space_points_closure_eq M₂.left hM₂_int.1
    rw [hβξ_closure, hgenB]
  exact hβsrc_pt

/-- The generic point of the normalization source lies in the range of the chart from the
representing scheme `F` of the generic fibre: over a common field point, the generic source
object and the generic object of `F` become isomorphic in the source stack, through the
representation of the 2-fibre product. -/
private theorem genericFibre_fieldIso_chartGenericFibreFieldIso_coarseGenericFibreRange {K : Type u}
    [Field K]
    (M₁ M₂ : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))))
    (MW₁ : IntegralClosedSubstack (StackOver.ofAlgSpace M₁))
    (νM₁ : normalizationDatum (StackOver.ofAlgSpace M₁) MW₁)
    (B : Scheme.{u}) (jB : yoneda.obj B ⟶ M₂.left.obj) [IsIntegral B]
    (φsrc : νM₁.source.X.toSchPseudofunctor.StrongTrans
      (StackOver.ofAlgSpace M₂).X.toSchPseudofunctor)
    (tB : (schemeStack (Spec (B.residueField (genericPoint B)))).toSchPseudofunctor.StrongTrans
      (StackOver.ofAlgSpace M₂).X.toSchPseudofunctor)
    (htB : tB = HodgeAtoms.Stack.ofPresheafHom
      (yoneda.map (B.fromSpecResidueField (genericPoint B)) ≫ jB))
    (R : SpaceRep φsrc tB)
    (F : Scheme.{u}) [IsIntegral F] (e : yoneda.obj F ≅ R.space)
    {Sη : Scheme.{u}} {hSη : IsSpecOfField Sη}
    {xη : νM₁.sourceWhole.W.toStack.toSchPseudofunctor.obj (.mk (op Sη))}
    {ξ : StackPoints νM₁.source.X}
    (hξmk : ξ = StackPoints.mk ⟨Sη, hSη,
      (((ClosedSubstack.inclusionOver νM₁.source νM₁.sourceWhole.W).left).app
        ⟨op Sη⟩).toFunctor.obj xη⟩)
    (hβsrc_pt : coarseOpenPointMap φsrc ξ =
      Points.map jB (schemePoint B (genericPoint B))) :
    ξ ∈ Set.range (StackPoints.ofScheme
      ((HodgeAtoms.Stack.ofPresheafHom e.hom).vcomp
        (R.bicategoricalEquivalence.hom.vcomp
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} φsrc tB)))) := by
  let incl : StackInGroupoids.Hom νM₁.sourceWhole.W.toStack νM₁.source.X :=
    (ClosedSubstack.inclusionOver νM₁.source νM₁.sourceWhole.W).left
  set pF : StackInGroupoids.Hom (schemeStack F) νM₁.source.X :=
    (HodgeAtoms.Stack.ofPresheafHom e.hom).vcomp
      (R.bicategoricalEquivalence.hom.vcomp
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} φsrc tB)) with hpFdef
  let βpt : M₂.left.obj.obj (op Sη) :=
    pt M₂.left.obj ((φsrc.app ⟨op Sη⟩).toFunctor.obj
      ((incl.app ⟨op Sη⟩).toFunctor.obj xη))
  have hptEq : (Points.mk (⟨Sη, hSη, βpt⟩ : FieldPoint M₂.left.obj) :
      Points M₂.left.obj) =
      Points.map jB (schemePoint B (genericPoint B)) := by
    have h1 : coarseOpenPointMap φsrc ξ =
        (Points.mk (⟨Sη, hSη, βpt⟩ : FieldPoint M₂.left.obj) : Points M₂.left.obj) := by
      rw [hξmk]
      exact coarseOpenPointMap_mk φsrc _
    rw [← h1]
    exact hβsrc_pt
  rw [schemePoint_eq, Points.map_mk] at hptEq
  obtain ⟨L, hL, aL, bL, hcomm⟩ := points_mk_eq_iff.1 hptEq
  let yL : νM₁.source.X.toSchPseudofunctor.obj (.mk (op L)) :=
    (νM₁.source.X.toSchPseudofunctor.map aL.op.toLoc).toFunctor.obj
      ((incl.app ⟨op Sη⟩).toFunctor.obj xη)
  have hptL : pt M₂.left.obj ((φsrc.app ⟨op L⟩).toFunctor.obj yL) =
      pt M₂.left.obj ((tB.app ⟨op L⟩).toFunctor.obj ⟨⟨bL⟩⟩) := by
    have h1 : pt M₂.left.obj ((φsrc.app ⟨op L⟩).toFunctor.obj yL) =
        M₂.left.obj.map aL.op βpt := by
      have hnat : pt M₂.left.obj ((φsrc.app ⟨op L⟩).toFunctor.obj yL) =
          pt M₂.left.obj
            (((StackOver.ofAlgSpace M₂).X.toSchPseudofunctor.map aL.op.toLoc).toFunctor.obj
              ((φsrc.app ⟨op Sη⟩).toFunctor.obj
                ((incl.app ⟨op Sη⟩).toFunctor.obj xη))) := by
        have hiso := (Cat.Hom.toNatIso (φsrc.naturality aL.op.toLoc)).hom.app
          ((incl.app ⟨op Sη⟩).toFunctor.obj xη)
        exact hom_eq _ hiso
      rw [hnat]
      exact Pseudofunctor.ofPresheaf.objEquiv_map_toFunctor_obj (P := M₂.left.obj) aL.op.toLoc _
    have h2 : pt M₂.left.obj ((tB.app ⟨op L⟩).toFunctor.obj ⟨⟨bL⟩⟩) =
        M₂.left.obj.map bL.op
          (jB.app (op (Spec (B.residueField (genericPoint B))))
            (B.fromSpecResidueField (genericPoint B))) := by
      have ht1 : pt M₂.left.obj ((tB.app ⟨op L⟩).toFunctor.obj ⟨⟨bL⟩⟩) =
          (yoneda.map (B.fromSpecResidueField (genericPoint B)) ≫ jB).app (op L) bL := by
        rw [htB]
        exact Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj _ _
      rw [ht1]
      show jB.app (op L) (bL ≫ B.fromSpecResidueField (genericPoint B)) = _
      exact jB.naturality_apply _ _
    rw [h1, h2]
    exact hcomm
  have hobjL : (φsrc.app ⟨op L⟩).toFunctor.obj yL =
      (tB.app ⟨op L⟩).toFunctor.obj ⟨⟨bL⟩⟩ :=
    (Pseudofunctor.ofPresheaf.objEquiv (P := M₂.left.obj) (op L)).apply_eq_iff_eq.mp hptL
  let cL : CategoryTheory.Limits.CategoricalPullback (φsrc.app ⟨op L⟩).toFunctor (tB.app ⟨op L⟩).toFunctor :=
    ⟨yL, ⟨⟨bL⟩⟩, eqToIso hobjL⟩
  let lamL : L ⟶ F := e.inv.app (op L) (R.pointOf cL)
  obtain ⟨tL⟩ := (isSpecOfField_subsingleton hL).2
  refine ⟨lamL tL, ?_⟩
  obtain ⟨KL, hKL, ⟨eL⟩⟩ := hL
  let _ : Field KL := hKL.toField
  have : IsIso (L.fromSpecResidueField tL) := by
    have hfact := AlgebraicGeometry.Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField
      (f := eL.hom) (x := tL)
    have heq : L.fromSpecResidueField tL =
        Spec.map (eL.hom.residueFieldMap tL) ≫
          (Spec KL).fromSpecResidueField (eL.hom tL) ≫ eL.inv := by
      calc L.fromSpecResidueField tL
          = (L.fromSpecResidueField tL ≫ eL.hom) ≫ eL.inv := by
            rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
        _ = Spec.map (eL.hom.residueFieldMap tL) ≫
            (Spec KL).fromSpecResidueField (eL.hom tL) ≫ eL.inv := by
            rw [← hfact, Category.assoc]
    have : IsOpenImmersion eL.hom :=
      (AlgebraicGeometry.isIso_iff_isOpenImmersion_and_surjective eL.hom).mp inferInstance |>.1
    have : IsIso (eL.hom.residueFieldMap tL) := inferInstance
    have : IsIso (Spec.map (eL.hom.residueFieldMap tL)) := inferInstance
    have : IsIso ((Spec KL).fromSpecResidueField (eL.hom tL)) :=
      AlgebraicGeometry.Spec.isIso_fromSpecResidueField (eL.hom tL)
    rw [heq]
    infer_instance
  let iL : L ⟶ Spec (F.residueField (lamL tL)) :=
    (asIso (L.fromSpecResidueField tL)).inv ≫ Spec.map (lamL.residueFieldMap tL)
  have hiL : iL ≫ F.fromSpecResidueField (lamL tL) = lamL := by
    have hfact := AlgebraicGeometry.Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField
      (f := lamL) (x := tL)
    show ((asIso (L.fromSpecResidueField tL)).inv ≫ Spec.map (lamL.residueFieldMap tL)) ≫ _ = _
    rw [Category.assoc, hfact, ← Category.assoc]
    simp
  have hpFL : (pF.app ⟨op L⟩).toFunctor.obj ⟨⟨lamL⟩⟩ ≅ yL := by
    have h1 : (pF.app ⟨op L⟩).toFunctor.obj ⟨⟨lamL⟩⟩ =
        ((R.equiv (op L)).obj ⟨⟨e.hom.app (op L) lamL⟩⟩).fst :=
      genericFibre_fieldIso_chartGenericFibreFieldIso_chartAppObj R e lamL
    have h2 : e.hom.app (op L) lamL = R.pointOf cL := by
      have h3 := congrFun (congrArg (fun α => α.app (op L)) e.inv_hom_id) (R.pointOf cL)
      simp only [NatTrans.comp_app, NatTrans.id_app] at h3
      exact h3
    rw [h1, h2]
    have := R.isEquivalence (op L)
    have h4 : (R.equiv (op L)).obj ⟨⟨R.pointOf cL⟩⟩ ≅ cL :=
      (R.equiv (op L)).asEquivalence.counitIso.app cL
    exact ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} φsrc tB).app ⟨op L⟩).toFunctor.mapIso h4
  rw [StackPoints.ofScheme_eq_ofObj, hξmk, StackPoints.ofObj_eq_quot_mk, StackPoints.mk]
  apply Quot.sound
  refine ⟨L, ⟨KL, hKL, ⟨eL⟩⟩, iL, aL, ⟨?_⟩⟩
  have hstep1 : ((νM₁.source.X.toSchPseudofunctor.map iL.op.toLoc).toFunctor.obj
      ((νM₁.source.X.toSchPseudofunctor.map
        (F.fromSpecResidueField (lamL tL)).op.toLoc).toFunctor.obj
        ((pF.app ⟨op F⟩).toFunctor.obj ⟨⟨𝟙 F⟩⟩))) ≅
      (pF.app ⟨op L⟩).toFunctor.obj ⟨⟨iL ≫ F.fromSpecResidueField (lamL tL)⟩⟩ := by
    have ha := (Cat.Hom.toNatIso
      (νM₁.source.X.toSchPseudofunctor.mapComp (F.fromSpecResidueField (lamL tL)).op.toLoc
        iL.op.toLoc)).app ((pF.app ⟨op F⟩).toFunctor.obj ⟨⟨𝟙 F⟩⟩)
    have hb := (Cat.Hom.toNatIso
      (pF.naturality (iL ≫ F.fromSpecResidueField (lamL tL)).op.toLoc)).hom.app ⟨⟨𝟙 F⟩⟩
    have hc : ((schemeStack F).toSchPseudofunctor.map
          (iL ≫ F.fromSpecResidueField (lamL tL)).op.toLoc).toFunctor.obj ⟨⟨𝟙 F⟩⟩ =
        ⟨⟨iL ≫ F.fromSpecResidueField (lamL tL)⟩⟩ := by
      rfl
    exact ha.symm.trans (hc ▸ (asIso hb).symm)
  have hstep2 : (pF.app ⟨op L⟩).toFunctor.obj ⟨⟨iL ≫ F.fromSpecResidueField (lamL tL)⟩⟩ =
      (pF.app ⟨op L⟩).toFunctor.obj ⟨⟨lamL⟩⟩ :=
    congrArg (fun m : L ⟶ F => (pF.app ⟨op L⟩).toFunctor.obj ⟨⟨m⟩⟩) hiL
  have hstep2iso : (pF.app ⟨op L⟩).toFunctor.obj
      ⟨⟨iL ≫ F.fromSpecResidueField (lamL tL)⟩⟩ ≅ yL :=
    (eqToIso hstep2).trans hpFL
  exact hstep1.trans hstep2iso

private theorem genericFibre_fieldIso_chartGenericFibreFieldIso_coarseSideIso {K : Type u}
    [Field K]
    (M₁ : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))))
    (MW₁ : IntegralClosedSubstack (StackOver.ofAlgSpace M₁))
    (νM₁ : normalizationDatum (StackOver.ofAlgSpace M₁) MW₁)
    (M : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))))
    (π_W : StackOver.Hom (νM₁.sourceWhole.W.toStackOver νM₁.source) (StackOver.ofAlgSpace M))
    (V : Scheme.{u}) [IsIntegral V] [IsAffine V] (jV : yoneda.obj V ⟶ M.left.obj)
    (hDM : IsDeligneMumford νM₁.sourceWhole.W.toStack)
    (hSep : dmFiniteTypeProperStacks.IsSeparatedStack
      (νM₁.sourceWhole.W.toStackOver νM₁.source))
    (hFT : dmFiniteTypeProperStacks.IsFiniteTypeStack
      (νM₁.sourceWhole.W.toStackOver νM₁.source))
    (hCoarse : coarseModuliSpaceDMStack (νM₁.sourceWhole.W.toStackOver νM₁.source)
      hDM hSep hFT M.left π_W.left)
    (hjV_open : (@IsOpenImmersion).presheaf jV)
    (hjV_dense : DenseRange (Points.map jV)) :
    ∃ (Sη : Scheme.{u}) (hSη : IsSpecOfField Sη)
      (xη : νM₁.sourceWhole.W.toStack.toSchPseudofunctor.obj (.mk (op Sη)))
      (ξ : StackPoints νM₁.source.X),
      closure ({ξ} : Set (StackPoints νM₁.source.X)) = Set.univ ∧
      ξ = StackPoints.mk ⟨Sη, hSη,
        (((ClosedSubstack.inclusionOver νM₁.source νM₁.sourceWhole.W).left).app
          ⟨op Sη⟩).toFunctor.obj xη⟩ ∧
      Nonempty (V.functionField ≃+* functionField νM₁.source.X ξ) := by
  classical
  let incl : StackInGroupoids.Hom νM₁.sourceWhole.W.toStack νM₁.source.X :=
    (ClosedSubstack.inclusionOver νM₁.source νM₁.sourceWhole.W).left
  obtain ⟨ηsrc, hηsrc⟩ := integral_points_generic νM₁.sourceWhole
  obtain ⟨⟨Sη, hSη, xη⟩, hrepη⟩ :=
    StackPoints.exists_rep (show StackPoints νM₁.sourceWhole.W.toStack from ηsrc)
  have hη : IsGenericPoint (StackPoints.mk ⟨Sη, hSη, xη⟩ :
      StackPoints νM₁.sourceWhole.W.toStack) Set.univ := by
    rw [hrepη]
    exact hηsrc
  obtain ⟨f0, hfcont0, hfmk0⟩ := stackPoints_map_continuous incl
  let f : StackPoints νM₁.sourceWhole.W.toStack → StackPoints νM₁.source.X := f0
  have hfcont' : Continuous f := hfcont0
  have hfmk : ∀ a : StackFieldPoint νM₁.sourceWhole.W.toStack.toSchPseudofunctor,
      f (StackPoints.mk a) = StackPoints.mk
        ⟨a.S, a.isSpecOfField, (incl.app ⟨op a.S⟩).toFunctor.obj a.x⟩ :=
    fun a => hfmk0 a
  have hf_eq : f = νM₁.sourceWhole.W.pointsMap := by
    funext p
    induction p using StackPoints.ind with
    | h a => exact hfmk a
  have hsurj : Function.Surjective f := by
    rw [hf_eq]
    exact ClosedSubstack.pointsMap_surjective_of_objects_top _ νM₁.source_is_whole
  set ξ : StackPoints νM₁.source.X :=
    f (StackPoints.mk ⟨Sη, hSη, xη⟩) with hξdef
  have hξgen : closure ({ξ} : Set (StackPoints νM₁.source.X)) = Set.univ := by
    have hsub : f '' closure ({StackPoints.mk ⟨Sη, hSη, xη⟩} :
        Set (StackPoints νM₁.sourceWhole.W.toStack)) ⊆
        closure (f '' {StackPoints.mk ⟨Sη, hSη, xη⟩}) :=
      image_closure_subset_closure_image hfcont'
    rw [hη, Set.image_univ, Set.range_eq_univ.mpr hsurj,
      Set.image_singleton] at hsub
    exact Set.Subset.antisymm (Set.subset_univ _) hsub
  obtain ⟨U', t', ht'Et, ht'Surj⟩ := hDM.exists_etale_atlas
  have hξatlas : ∃ (T' : Scheme.{u})
      (t'' : StackInGroupoids.Hom (schemeStack T') νM₁.sourceWhole.W.toStack),
      IsRepresentableWith (HoldsViaSome @Etale) t'' ∧
      IsRepresentableWith (HoldsViaSome @Surjective) t'' ∧
      closure ({ξ} : Set (StackPoints νM₁.source.X)) = Set.range
        (StackPoints.ofScheme (t''.vcomp
          (ClosedSubstack.inclusionOver νM₁.source νM₁.sourceWhole.W).left)) := by
    refine ⟨U', t', ht'Et, ht'Surj, ?_⟩
    rw [hξgen]
    have ht'SurjPts : Function.Surjective (StackPoints.ofScheme t') := by
      have hSm : IsRepresentableWith (HoldsViaSome @Smooth) t' := by
        refine ⟨ht'Et.1, ht'Et.2.1, fun T t => ?_⟩
        obtain ⟨R, π, hπ⟩ := ht'Et.2.2 T t
        exact ⟨R, π, inferInstance⟩
      let A : SmoothAtlas νM₁.sourceWhole.W.toStack.toSchPseudofunctor :=
        ⟨U', t', hSm, ht'Surj⟩
      have h := smoothAtlas_pointOfScheme_surjective νM₁.sourceWhole.W.toStack A
      intro p
      obtain ⟨s, hs⟩ := h p
      exact ⟨s, by rw [← hs]; exact dmFiniteTypeProperStacks_pointOfScheme t' s⟩
    apply Eq.symm
    apply Set.eq_univ_of_forall
    intro p
    obtain ⟨q, hq⟩ := hsurj p
    obtain ⟨s, hs⟩ := ht'SurjPts q
    refine ⟨s, ?_⟩
    have hpt : StackPoints.ofScheme (t'.vcomp incl) s =
        f (StackPoints.ofScheme t' s) := by
      rw [hf_eq]
      exact (ClosedSubstack.pointsMap_ofScheme νM₁.source νM₁.sourceWhole.W U' t' s).symm
    exact (hpt.trans (congrArg f hs)).trans hq
  obtain ⟨a, -, -⟩ := coarseGenericFunctionField νM₁.source νM₁.sourceWhole ξ hξatlas
  set c := selectedCoarseDenseAffineOpen νM₁.source νM₁.sourceWhole
  have : IsIntegral c.2.2.1 := (selectedCoarseDenseAffineOpen_properties _ _).2.2
  obtain ⟨-, -, -, -, ⟨φ, -⟩⟩ := coarsePairNativeComparison
    (νM₁.sourceWhole.W.toStackOver νM₁.source) hDM hSep hFT c.1.left M.left c.2.1.left
    π_W.left c.2.2.2.2.2.2.2.1 hCoarse c.2.2.1 V c.2.2.2.1 jV
    c.2.2.2.2.2.2.2.2.2.1 hjV_open c.2.2.2.2.2.2.2.2.2.2 hjV_dense
  have hdef : substackFunctionField νM₁.source νM₁.sourceWhole = c.2.2.1.functionField :=
    substackFunctionField_def νM₁.source νM₁.sourceWhole
  have hξmk : ξ = StackPoints.mk ⟨Sη, hSη, (incl.app ⟨op Sη⟩).toFunctor.obj xη⟩ := by
    rw [hξdef]
    exact hfmk _
  exact ⟨Sη, hSη, xη, ξ, hξgen, hξmk,
    ⟨φ.symm.trans ((eqToIso hdef).commRingCatIsoToRingEquiv.symm.trans a)⟩⟩

private theorem genericFibre_fieldIso_chartGenericFibreFieldIso_fibreSideIso {K : Type u}
    [Field K]
    (M₁ M₂ : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))))
    (hM₂_int : integralAlgebraicSpace M₂.left)
    (B : Scheme.{u}) (jB : yoneda.obj B ⟶ M₂.left.obj) [IsIntegral B]
    (hjB_open : (@IsOpenImmersion).presheaf jB)
    (hjB_dense : DenseRange (Points.map jB))
    (MW₁ : IntegralClosedSubstack (StackOver.ofAlgSpace M₁))
    (νM₁ : normalizationDatum (StackOver.ofAlgSpace M₁) MW₁)
    (φsrc : νM₁.source.X.toSchPseudofunctor.StrongTrans
      (StackOver.ofAlgSpace M₂).X.toSchPseudofunctor)
    (R : SpaceRep φsrc
      (HodgeAtoms.Stack.ofPresheafHom
        (yoneda.map (B.fromSpecResidueField (genericPoint B)) ≫ jB)))
    (F : Scheme.{u}) [IsIntegral F] (e : yoneda.obj F ≅ R.space)
    (V : Scheme.{u}) [IsIntegral V]
    {Sη : Scheme.{u}} {hSη : IsSpecOfField Sη}
    {xη : νM₁.sourceWhole.W.toStack.toSchPseudofunctor.obj (.mk (op Sη))}
    {ξ : StackPoints νM₁.source.X}
    (hξgen : closure ({ξ} : Set (StackPoints νM₁.source.X)) = Set.univ)
    (hξmk : ξ = StackPoints.mk ⟨Sη, hSη,
      (((ClosedSubstack.inclusionOver νM₁.source νM₁.sourceWhole.W).left).app
        ⟨op Sη⟩).toFunctor.obj xη⟩)
    (eV : V.functionField ≃+* functionField νM₁.source.X ξ) :
    Nonempty (functionField νM₁.source.X ξ ≃+* F.functionField) := by
  let tB : (schemeStack (Spec (B.residueField (genericPoint B)))).toSchPseudofunctor.StrongTrans
      (StackOver.ofAlgSpace M₂).X.toSchPseudofunctor :=
    HodgeAtoms.Stack.ofPresheafHom
      (yoneda.map (B.fromSpecResidueField (genericPoint B)) ≫ jB)
  let pF : StackInGroupoids.Hom (schemeStack F) νM₁.source.X :=
    (HodgeAtoms.Stack.ofPresheafHom e.hom).vcomp
      (R.bicategoricalEquivalence.hom.vcomp
        (TauCeti.Stack.twoFiberProduct.fst φsrc tB))
  have hβsrc_pt :=
    genericFibre_fieldIso_chartGenericFibreFieldIso_coarseGenericFibreBetaGeneric
      M₁ M₂ hM₂_int B jB hjB_dense MW₁ νM₁ φsrc tB rfl R F e hξgen
  have hFgen : StackPoints.ofScheme pF (genericPoint F) = ξ := by
    have hcontF : Continuous (StackPoints.ofScheme pF) := by
      rw [continuous_def]
      intro O hO
      rw [StackPoints.isOpen_iff_ofScheme] at hO
      exact hO F pF
    have hζgen : IsGenericPoint (StackPoints.ofScheme pF (genericPoint F)) Set.univ := by
      rw [isGenericPoint_def]
      have hsub : Set.range (StackPoints.ofScheme pF) ⊆
          closure ({StackPoints.ofScheme pF (genericPoint F)} :
            Set (StackPoints νM₁.source.X)) := by
        calc Set.range (StackPoints.ofScheme pF)
            = StackPoints.ofScheme pF '' closure ({genericPoint F} : Set F) := by
              rw [genericPoint_closure, Set.image_univ]
          _ ⊆ closure (StackPoints.ofScheme pF '' {genericPoint F}) :=
              image_closure_subset_closure_image hcontF
          _ = closure ({StackPoints.ofScheme pF (genericPoint F)} :
                Set (StackPoints νM₁.source.X)) := by
              rw [Set.image_singleton]
      have hhit : ξ ∈ Set.range (StackPoints.ofScheme pF) :=
        genericFibre_fieldIso_chartGenericFibreFieldIso_coarseGenericFibreRange
          M₁ M₂ MW₁ νM₁ B jB φsrc tB rfl R F e hξmk hβsrc_pt
      apply Set.eq_univ_of_univ_subset
      rw [← hξgen]
      exact isClosed_closure.closure_subset_iff.mpr
        (Set.singleton_subset_iff.mpr (hsub hhit))
    have hsrc : IsDeligneMumford νM₁.source.X ∧
        dmFiniteTypeProperStacks.IsSeparatedStack νM₁.source ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack νM₁.source :=
      ⟨νM₁.sourceWhole.isDeligneMumford, νM₁.sourceWhole.isSeparated,
        νM₁.sourceWhole.isFiniteType⟩
    exact stackPoints_generic_eq_qs_base νM₁.source hsrc _ _
      hζgen (isGenericPoint_def.mpr hξgen)
  have hξpts : ∀ t : Spec F.functionField,
      StackPoints.ofObj
        ((pF.app (.mk (op (Spec F.functionField)))).toFunctor.obj
          (show (schemeStack F).toSchPseudofunctor.obj (.mk (op (Spec F.functionField))) from
            ⟨⟨F.fromSpecStalk (genericPoint F)⟩⟩)) t = ξ := by
    intro t
    rw [StackPoints.ofObj_app_schemeMap pF (F.fromSpecStalk (genericPoint F)) t,
      eq_genericPoint_of_mem_range_fromSpecStalk ⟨t, rfl⟩]
    exact hFgen
  let ev : functionField νM₁.source.X ξ →+* F.functionField :=
    genericPointEvaluation νM₁.source.X ξ F pF hξpts
  have hinj : Function.Injective ev := by
    let ψ : V.functionField →+* F.functionField := ev.comp eV.toRingHom
    have hinjψ : Function.Injective ψ := RingHom.injective ψ
    intro x y hxy
    have hx : ψ (eV.symm x) = ev x := by
      simp [ψ, RingHom.comp_apply, RingEquiv.apply_symm_apply]
    have hy : ψ (eV.symm y) = ev y := by
      simp [ψ, RingHom.comp_apply, RingEquiv.apply_symm_apply]
    exact eV.symm.injective (hinjψ (hx.trans (hxy.trans hy.symm)))
  have hpF_obj : ∀ {S : Scheme.{u}} (u : S ⟶ F),
      (pF.app (.mk (op S))).toFunctor.obj
        (show (schemeStack F).toSchPseudofunctor.obj (.mk (op S)) from ⟨⟨u⟩⟩) =
        ((R.equiv (op S)).obj ⟨⟨e.hom.app (op S) u⟩⟩).fst :=
    fun u => genericFibre_fieldIso_chartGenericFibreFieldIso_chartAppObj R e u
  have hsurj : Function.Surjective ev :=
    genericFibreChart_evaluation_surjective hjB_open R e pF hpF_obj ξ hβsrc_pt hFgen hξpts
  exact ⟨RingEquiv.ofBijective ev ⟨hinj, hsurj⟩⟩

/-- The function field of a dense coarse-open chart agrees with that of an integral scheme
representing the generic fibre over the target. -/
@[blueprint "contracted_image.generic_fibre_field_iso.chart_generic_fibre_field_iso.coarse_generic_fibre_function_field"]
theorem genericFibre_fieldIso_chartGenericFibreFieldIso_coarseGenericFibreFunctionField {K : Type u}
    [Field K]
    (k : ℤ) (hk : 0 ≤ k)
    (M₁ M₂ : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))))
    (hM₁ : IsDeligneMumford (StackOver.ofAlgSpace M₁).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace M₁) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace M₁))
    (hM₂ : IsDeligneMumford (StackOver.ofAlgSpace M₂).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace M₂) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace M₂))
    (hM₂_int : integralAlgebraicSpace M₂.left)
    (B : Scheme.{u}) (jB : yoneda.obj B ⟶ M₂.left.obj)
    (hB_ne : Nonempty B) [IsIntegral B]
    (hjB_open : (@IsOpenImmersion).presheaf jB)
    (hjB_dense : DenseRange (Points.map jB))
    (hB_dim : topologicalKrullDim B = WithBot.some (Int.toNat k : ℕ∞))
    (MW₁ : IntegralClosedSubstack (StackOver.ofAlgSpace M₁))
    (hMW₁_top : MW₁.W.objects.prop = ⊤)
    (hMW₁_dim : MW₁.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (νM₁ : normalizationDatum (StackOver.ofAlgSpace M₁) MW₁)
    (g : M₁ ⟶ M₂)
    (gStack : StackOver.Hom (StackOver.ofAlgSpace M₁) (StackOver.ofAlgSpace M₂))
    (hg_eq : gStack.left = HodgeAtoms.Stack.ofPresheafHom g.left.hom)
    (hg_proper : IsProperMorphismDMStacks hM₁ hM₂ gStack)
    (R : (
      let iν : StackOver.Hom νM₁.source (StackOver.ofAlgSpace M₁) :=
        show νM₁.source.toOver ⟶ (StackOver.ofAlgSpace M₁).toOver from
          νM₁.nu ≫ ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M₁) MW₁.W
      let t : (schemeStack (Spec (B.residueField (genericPoint B)))).toSchPseudofunctor.StrongTrans
          (StackOver.ofAlgSpace M₂).X.toSchPseudofunctor :=
        HodgeAtoms.Stack.ofPresheafHom
          (yoneda.map (B.fromSpecResidueField (genericPoint B)) ≫ jB)
      SpaceRep (Pseudofunctor.StrongTrans.vcomp iν.left gStack.left) t))
    (F : Scheme.{u}) [IsIntegral F] (e : yoneda.obj F ≅ R.space)
    (hF_proper : IsProper (yoneda.preimage (e.hom ≫ R.toBase)))
    (M : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))))
    (π_W : StackOver.Hom (νM₁.sourceWhole.W.toStackOver νM₁.source) (StackOver.ofAlgSpace M))
    (V : Scheme.{u}) [IsIntegral V] [IsAffine V] (jV : yoneda.obj V ⟶ M.left.obj)
    (hDM : IsDeligneMumford νM₁.sourceWhole.W.toStack)
    (hSep : dmFiniteTypeProperStacks.IsSeparatedStack
      (νM₁.sourceWhole.W.toStackOver νM₁.source))
    (hFT : dmFiniteTypeProperStacks.IsFiniteTypeStack
      (νM₁.sourceWhole.W.toStackOver νM₁.source))
    (hCoarse : coarseModuliSpaceDMStack (νM₁.sourceWhole.W.toStackOver νM₁.source)
      hDM hSep hFT M.left π_W.left)
    (hjV_open : (@IsOpenImmersion).presheaf jV)
    (hjV_dense : DenseRange (Points.map jV))
    (ψ : M.left.obj ⟶ M₂.left.obj)
    (hψmod : Nonempty (Pseudofunctor.StrongTrans.Modification
      (π_W.left.vcomp (HodgeAtoms.Stack.ofPresheafHom ψ))
      (Pseudofunctor.StrongTrans.vcomp
        (Pseudofunctor.StrongTrans.vcomp
          (ClosedSubstack.inclusionOver νM₁.source νM₁.sourceWhole.W).left
          (show νM₁.source.toOver ⟶ (StackOver.ofAlgSpace M₁).toOver from
            νM₁.nu ≫ ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M₁) MW₁.W).left)
        gStack.left)))
    (hg_dense : DenseRange (Points.map g.left.hom)) :
    Nonempty (V.functionField ≃+* F.functionField) := by
  obtain ⟨Sη, hSη, xη, ξ, hξgen, hξmk, ⟨eV⟩⟩ :=
    genericFibre_fieldIso_chartGenericFibreFieldIso_coarseSideIso
      M₁ MW₁ νM₁ M π_W V jV hDM hSep hFT hCoarse hjV_open hjV_dense
  let iν : StackOver.Hom νM₁.source (StackOver.ofAlgSpace M₁) :=
    show νM₁.source.toOver ⟶ (StackOver.ofAlgSpace M₁).toOver from
      νM₁.nu ≫ ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M₁) MW₁.W
  obtain ⟨eF⟩ :=
    genericFibre_fieldIso_chartGenericFibreFieldIso_fibreSideIso
      M₁ M₂ hM₂_int B jB hjB_open hjB_dense MW₁ νM₁
      (Pseudofunctor.StrongTrans.vcomp iν.left gStack.left) R F e V hξgen hξmk eV
  exact ⟨eV.trans eF⟩

end HodgeAtoms.Stack
