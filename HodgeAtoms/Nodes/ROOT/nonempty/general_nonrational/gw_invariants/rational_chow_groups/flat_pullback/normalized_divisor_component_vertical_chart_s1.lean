module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.divisorial_order
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_rational_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_component
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.stack_function_field_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.IsContainedInInverseImage
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.stack_top_is_closed_substack.top
public import Mathlib.RingTheory.Localization.FractionRing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.normalized_divisor_component_vertical_dvr_scaling
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_fibre_product_is_dm
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_of_comp
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.precomp_equivalence
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.two_fibre_product_fst_is_representable_with
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition_public.mapNatTransHomOfStrongTransIso
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_rational_pullback_generic_map
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_rational_pullback_represented_value
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_local_dvr.closed_chart_atlas
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_atlas_generic_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.component_over_generic_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.integral_substack_atlas_generic_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_height_substack.etale_chart_fibre_specializes
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.dm_integral_substack_generic_point_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.closed_substack_mem_of_points_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.substack_function_field_pullback.api
public import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map.api
import TauCeti.AlgebraicGeometry.Morphisms.StalkMap
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.points_map_mk
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_embedding
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_isClosed_range
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.exists_integral_closed_substack
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.map_mem_of_field_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.IsContainedInInverseImage.api
import HodgeAtoms.Nodes.«def».stack_layer.object_property_inverse_image.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets.order
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_map_of_scheme_comp
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_object.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofObj_app_schemeMap
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofScheme_precomp
import HodgeAtoms.Nodes.«def».chow.stack_coarse_generic_point_eq_of_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Step S1 of flat_pullback_normalized_divisor_component_vertical_chart: minimality makes E dominate D, so the chart point over the generic point of E maps under g to the generic point of D. -/
@[blueprint "flat_pullback_normalized_divisor_component_vertical_chart_s1"]
theorem flat_pullback_normalized_divisor_component_vertical_chart_s1
    (K : Type u) [Field K] {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (f : StackOver.Hom X Y) (hf : IsFlatMorphismDMStacks f.left)
    (n : ℕ) (hn : IsPureRelativeDimensionDMStacks f.left n)
    (k : ℤ) (hk : 0 ≤ k) (W : IntegralClosedSubstack Y)
    (hW : W.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (ν : normalizationDatum Y W)
    (Z : IntegralClosedSubstack X)
    (hZ : IsInverseImageComponent f W Z)
    (N : normalizationDatum X Z)
    (hd : Z.dimension = if 0 ≤ k + (n : ℤ) + 1 then ((k + (n : ℤ) + 1).toNat : WithBot ℕ∞) else ⊥)
    (g : StackOver.Hom N.source (ν.sourceWhole.W.toStackOver ν.source))
    (hg : Nonempty
      ((g.left ≫ (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left ≫ ν.nu.left ≫ (ClosedSubstack.inclusionOver Y W.W).left :
          N.source.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor) ≅
        N.nu.left ≫ (ClosedSubstack.inclusionOver X Z.W).left ≫ f.left))
    (ψ : substackFunctionField ν.source ν.sourceWhole →+*
      substackFunctionField N.source N.sourceWhole)
    (hψ : StackFunctionFieldPullback ν.source N.source ν.sourceWhole N.sourceWhole g ψ)
    (E : IntegralClosedSubstack N.source)
    (hE : E.dimension = if 0 ≤ k + (n : ℤ) then ((k + (n : ℤ)).toNat : WithBot ℕ∞) else ⊥)
    (D : IntegralClosedSubstack ν.source)
    (hD : D.dimension = if 0 ≤ k then (k.toNat : WithBot ℕ∞) else ⊥)
    (hcont : IsContainedInInverseImage
      ((ClosedSubstack.inclusionOver N.source E.W).left ≫ g.left ≫
        (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left) D.W
      (ClosedSubstack.top (ClosedSubstack.toStackOver N.source E.W).X))
    (hmin : ∀ V : ClosedSubstack ν.source.X, V ≤ D.W → V ≠ D.W →
      ¬ IsContainedInInverseImage
        ((ClosedSubstack.inclusionOver N.source E.W).left ≫ g.left ≫
          (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left) V
        (ClosedSubstack.top (ClosedSubstack.toStackOver N.source E.W).X))
    (U : Scheme.{u}) (p : StackInGroupoids.Hom (schemeStack U) N.source.X)
    (hpEt : IsRepresentableWith (HoldsViaSome @Etale) p)
    (hpSurj : IsRepresentableWith (HoldsViaSome @Surjective) p)
    (V : Scheme.{u}) (q : StackInGroupoids.Hom (schemeStack V) ν.source.X)
    (hqEt : IsRepresentableWith (HoldsViaSome @Etale) q)
    (hqSurj : IsRepresentableWith (HoldsViaSome @Surjective) q)
    (θ : U ⟶ V)
    (r : StackInGroupoids.Hom (schemeStack U) (twoFibreProductStack (g.left ≫ (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left) q))
    (heθ : (r ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (g.left ≫ (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left) q) ≅
      schemeStackMap θ)
    (hcompatθ : (r ≫ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (g.left ≫ (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left) q ≫ (g.left ≫ (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left))) ≅
      (r ≫ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (g.left ≫ (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left) q ≫ q)))
    (hpr : p = r.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (g.left ≫ (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left) q))
    (ZU : Scheme.{u}) (jU : ZU ⟶ U)
    (eU : @Bicategory.Equivalence (LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1}) _
        (schemeStack ZU).toSchPseudofunctor
        (TauCeti.Stack.twoFiberProduct.{u + 1, u} (ClosedSubstack.inclusionOver N.source E.W).left p))
    (hCompatU : ∀ (S : LocallyDiscrete Scheme.{u}ᵒᵖ)
        (φ : (schemeStack ZU).toSchPseudofunctor.obj S),
        (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
            (ClosedSubstack.inclusionOver N.source E.W).left p).app S).toFunctor.obj
              ((eU.hom.app S).toFunctor.obj φ)).down.as = φ.down.as ≫ jU)
    (pZE : StackInGroupoids.Hom (schemeStack ZU) E.W.toStack)
    (hpZE : pZE = eU.hom ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (ClosedSubstack.inclusionOver N.source E.W).left p) (zU : ZU)
    (hzUimg : @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology E.W.toStack)
      (dmFiniteTypeProperStacks.pointOfScheme E.W.toStack ZU pZE zU) Set.univ)
    : ∃ ηD : dmFiniteTypeProperStacks.points D.W.toStack,
      (letI : TopologicalSpace (dmFiniteTypeProperStacks.points D.W.toStack) :=
        dmFiniteTypeProperStacks.pointsTopology D.W.toStack
      IsGenericPoint ηD Set.univ) ∧
      StackPoints.ofScheme q (θ (jU zU)) =
        stackPointsMap (ClosedSubstack.inclusionOver ν.source D.W).left ηD := by
  classical
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points E.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology E.W.toStack
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points D.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology D.W.toStack
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points ν.source.X) :=
    dmFiniteTypeProperStacks.pointsTopology ν.source.X
  let ιE : StackInGroupoids.Hom E.W.toStack N.source.X :=
    (ClosedSubstack.inclusionOver N.source E.W).left
  let ιW : StackInGroupoids.Hom ν.sourceWhole.W.toStack ν.source.X :=
    (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left
  let φ0 : StackInGroupoids.Hom N.source.X ν.source.X := g.left.vcomp ιW
  let φ : StackInGroupoids.Hom E.W.toStack ν.source.X := ιE.vcomp φ0
  let ηE : dmFiniteTypeProperStacks.points E.W.toStack :=
    dmFiniteTypeProperStacks.pointOfScheme E.W.toStack ZU pZE zU
  have hηEgen : IsGenericPoint ηE Set.univ := hzUimg
  have hcontφ : IsContainedInInverseImage φ D.W
      (ClosedSubstack.top (ClosedSubstack.toStackOver N.source E.W).X) := hcont
  obtain ⟨fφ, hfφcont, hfφmk⟩ := exists_continuous_points_map_mk φ
  have hfφeq : fφ = stackPointsMap φ := by
    funext p
    induction p using Quot.ind with
    | mk a =>
      obtain ⟨S, hS, x⟩ := a
      rw [hfφmk ⟨S, hS, x⟩, stackPointsMap_mk]
  have hψcont : Continuous (stackPointsMap φ) := by
    rw [← hfφeq]
    exact hfφcont
  have hOfIso : ∀ {T : Scheme.{u}} {Y : StackInGroupoids.{u}}
      {t t' : StackInGroupoids.Hom (schemeStack T) Y},
      (@Iso ((schemeStack T).toSchPseudofunctor ⟶ Y.toSchPseudofunctor)
        CategoryTheory.Pseudofunctor.StrongTrans.homCategory t t') → ∀ s : T,
      StackPoints.ofScheme t s = StackPoints.ofScheme t' s := by
    intro T Y t t' e s
    rw [StackPoints.ofScheme_eq_ofObj, StackPoints.ofScheme_eq_ofObj]
    exact coarseGenericPoint_eq_of_iso _ _
      ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e (.mk (op T)))).app _) s
  have hηEeq : ηE = StackPoints.ofScheme pZE zU :=
    dmFiniteTypeProperStacks_pointOfScheme pZE zU
  let fstE := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} ιE p
  let sndE := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} ιE p
  let fstγ := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} φ0 q
  let sndγ := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} φ0 q
  have hsndPt : StackPoints.ofScheme (eU.hom.vcomp sndE) zU
      = StackPoints.ofScheme (schemeStackMap jU) zU := by
    have hobj1 : ((eU.hom.vcomp sndE).app ⟨op ZU⟩).toFunctor.obj
          (show ULift.{u + 1} (Discrete (ZU ⟶ ZU)) from ⟨⟨𝟙 ZU⟩⟩)
        = (show ULift.{u + 1} (Discrete (ZU ⟶ U)) from ⟨⟨jU⟩⟩) := by
      have h := hCompatU ⟨op ZU⟩
        (show ULift.{u + 1} (Discrete (ZU ⟶ ZU)) from ⟨⟨𝟙 ZU⟩⟩)
      have h2 := h.trans (Category.comp_id jU)
      exact ULift.ext (Discrete.ext h2)
    have hobj2 : ((schemeStackMap jU).app ⟨op ZU⟩).toFunctor.obj
          (show ULift.{u + 1} (Discrete (ZU ⟶ ZU)) from ⟨⟨𝟙 ZU⟩⟩)
        = (show ULift.{u + 1} (Discrete (ZU ⟶ U)) from ⟨⟨jU⟩⟩) := by
      apply ULift.ext
      apply Discrete.ext
      show (𝟙 ZU ≫ jU) = jU
      exact Category.comp_id jU
    rw [StackPoints.ofScheme_eq_ofObj, StackPoints.ofScheme_eq_ofObj, hobj1, hobj2]
  have hchart : stackPointsMap φ ηE = StackPoints.ofScheme q (θ (jU zU)) := by
    have hηEeq2 : ηE =
        stackPointsMap fstE (@StackPoints.ofScheme ZU (twoFibreProductStack ιE p) eU.hom zU) := by
      rw [hηEeq, hpZE]
      exact (@stackPointsMap_ofScheme_comp (twoFibreProductStack ιE p) E.W.toStack ZU
        eU.hom fstE zU).symm
    have hfinal : stackPointsMap (fstγ.vcomp φ0)
        (StackPoints.ofScheme r (jU zU)) =
        StackPoints.ofScheme q (θ (jU zU)) := by
      refine (stackPointsMap_ofScheme_comp _ _ _).trans ?_
      refine (hOfIso hcompatθ _).trans ?_
      refine (stackPointsMap_ofScheme_comp _ _ _).symm.trans ?_
      refine (congrFun (@stackPointsMap_comp_of_iso (twoFibreProductStack φ0 q)
        (schemeStack V) ν.source.X sndγ q (sndγ.vcomp q) (Iso.refl _))
        (StackPoints.ofScheme r (jU zU))).symm.trans ?_
      refine (congrArg (stackPointsMap q)
        ((stackPointsMap_ofScheme_comp _ _ _).trans (hOfIso heθ _))).trans ?_
      refine (stackPointsMap_ofScheme_comp _ _ _).trans ?_
      rw [schemeStackMap_def]
      exact StackPoints.ofScheme_precomp _ _ _
    have hcalc : stackPointsMap φ ηE =
        stackPointsMap (fstγ.vcomp φ0) (StackPoints.ofScheme r (jU zU)) := by
      calc stackPointsMap φ ηE
          = stackPointsMap φ0 (stackPointsMap ιE ηE) :=
            (congrFun (stackPointsMap_comp_of_iso ιE φ0 φ (Iso.refl _)) ηE).symm
        _ = stackPointsMap φ0
              (stackPointsMap ιE
                (stackPointsMap fstE (@StackPoints.ofScheme ZU (twoFibreProductStack ιE p) eU.hom zU))) := by
            rw [hηEeq2]
        _ = stackPointsMap φ0
              (stackPointsMap (fstE.vcomp ιE) (@StackPoints.ofScheme ZU (twoFibreProductStack ιE p) eU.hom zU)) :=
            congrArg (stackPointsMap φ0)
              (congrFun (@stackPointsMap_comp_of_iso (twoFibreProductStack ιE p) E.W.toStack
                N.source.X fstE ιE (fstE.vcomp ιE) (Iso.refl _)) (@StackPoints.ofScheme ZU (twoFibreProductStack ιE p) eU.hom zU))
        _ = stackPointsMap φ0
              (stackPointsMap (sndE.vcomp p) (@StackPoints.ofScheme ZU (twoFibreProductStack ιE p) eU.hom zU)) :=
            congrArg (stackPointsMap φ0)
              ((congrFun (@stackPointsMap_comp_of_iso (twoFibreProductStack ιE p) E.W.toStack
                N.source.X fstE ιE (fstE.vcomp ιE) (Iso.refl _))
                (@StackPoints.ofScheme ZU (twoFibreProductStack ιE p) eU.hom zU)).symm.trans
              (congrFun (@stackPointsMap_comp_of_iso (twoFibreProductStack ιE p) E.W.toStack
                N.source.X fstE ιE (sndE.vcomp p)
                (TauCeti.Stack.twoFiberProduct.iso ιE p))
                (@StackPoints.ofScheme ZU (twoFibreProductStack ιE p) eU.hom zU)))
        _ = stackPointsMap φ0
              (stackPointsMap p
                (stackPointsMap sndE (@StackPoints.ofScheme ZU (twoFibreProductStack ιE p) eU.hom zU))) :=
            (congrArg (stackPointsMap φ0)
              (congrFun (@stackPointsMap_comp_of_iso (twoFibreProductStack ιE p) (schemeStack U)
                N.source.X sndE p (sndE.vcomp p) (Iso.refl _)) (@StackPoints.ofScheme ZU (twoFibreProductStack ιE p) eU.hom zU))).symm
        _ = stackPointsMap φ0
              (stackPointsMap p (StackPoints.ofScheme (schemeStackMap jU) zU)) :=
            congrArg (stackPointsMap φ0) (congrArg (stackPointsMap p)
              ((stackPointsMap_ofScheme_comp _ _ _).trans hsndPt))
        _ = stackPointsMap φ0 (StackPoints.ofScheme p (jU zU)) :=
            congrArg (stackPointsMap φ0)
              ((stackPointsMap_ofScheme_comp _ _ _).trans (by
                rw [schemeStackMap_def]
                exact StackPoints.ofScheme_precomp _ _ _))
        _ = stackPointsMap φ0
              (stackPointsMap fstγ (StackPoints.ofScheme r (jU zU))) :=
            congrArg (stackPointsMap φ0) (by
              rw [hpr]
              exact (stackPointsMap_ofScheme_comp _ _ _).symm)
        _ = stackPointsMap (fstγ.vcomp φ0) (StackPoints.ofScheme r (jU zU)) :=
            congrFun (@stackPointsMap_comp_of_iso (twoFibreProductStack φ0 q) N.source.X
              ν.source.X fstγ φ0 (fstγ.vcomp φ0) (Iso.refl _)) _
    exact hcalc.trans hfinal
  obtain ⟨aErep, haErep⟩ : ∃ a : StackFieldPoint E.W.toStack.toSchPseudofunctor,
      (Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩ :
        dmFiniteTypeProperStacks.points E.W.toStack) = ηE := by
    refine ⟨⟨Spec (ZU.residueField zU),
      ⟨ZU.residueField zU, Field.toIsField _, ⟨Iso.refl _⟩⟩,
      (E.W.toStack.toSchPseudofunctor.map (ZU.fromSpecResidueField zU).op.toLoc).toFunctor.obj
        ((pZE.app ⟨op ZU⟩).toFunctor.obj
          (show ULift.{u + 1} (Discrete (ZU ⟶ ZU)) from ⟨⟨𝟙 ZU⟩⟩))⟩, ?_⟩
    rw [hηEeq, StackPoints.ofScheme_eq_ofObj, StackPoints.ofObj_eq_quot_mk]
  have hηνD : D.W.objects.prop ⟨op aErep.S⟩
      ((φ.app ⟨op aErep.S⟩).toFunctor.obj aErep.x) :=
    isContainedInInverseImage_apply hcontφ ⟨op aErep.S⟩ aErep.x
      (by rw [ClosedSubstack.top_objects_prop]; trivial)
  obtain ⟨ηD0, hηD0⟩ : ∃ ηD : dmFiniteTypeProperStacks.points D.W.toStack,
      D.W.pointsMap ηD = stackPointsMap φ ηE := by
    refine ⟨Quot.mk _ ⟨aErep.S, aErep.isSpecOfField,
      ⟨(φ.app ⟨op aErep.S⟩).toFunctor.obj aErep.x, hηνD⟩⟩, ?_⟩
    rw [← haErep, stackPointsMap_mk]
    rfl
  let C : Set (dmFiniteTypeProperStacks.points ν.source.X) :=
    closure {stackPointsMap φ ηE}
  have hCpoints : ∀ x : dmFiniteTypeProperStacks.points E.W.toStack,
      stackPointsMap φ x ∈ C := by
    intro x
    have h := image_closure_subset_closure_image (s := {ηE}) hψcont
    rw [Set.image_singleton, hηEgen.def] at h
    exact h (Set.mem_image_of_mem (stackPointsMap φ) (Set.mem_univ x))
  have hCD : C ⊆ Set.range D.W.pointsMap :=
    closure_minimal (Set.singleton_subset_iff.mpr ⟨ηD0, hηD0⟩)
      D.W.pointsMap_isClosed_range
  obtain ⟨Wint, hWint⟩ := exists_integralClosedSubstack_of_isClosed_of_isIrreducible
    ν.source
    ⟨ν.sourceWhole.isDeligneMumford, ν.sourceWhole.isSeparated,
      ν.sourceWhole.isFiniteType⟩
    C isClosed_closure isIrreducible_singleton.closure
  have hWD : Wint.W ≤ D.W := by
    refine ClosedSubstack.le_iff.mpr fun T x hx =>
      IntegralClosedSubstack.map_mem_of_fieldPoints Wint
        (Wint.W.inclusionOver ν.source).left D.W (fun c => ?_) T ⟨x, hx⟩
    obtain ⟨q, hq⟩ := hCD ((hWint ⟨c.S, c.isSpecOfField, c.x.obj⟩).mp c.x.property)
    obtain ⟨⟨S, hS, d⟩, hd⟩ := Quot.exists_rep (show StackPoints D.W.toStack from q)
    exact D.W.mem_of_points_eq ⟨c.S, c.isSpecOfField, c.x.obj⟩ ⟨S, hS, d.obj⟩
      (hq.symm.trans ((congrArg D.W.pointsMap hd.symm).trans (show
        D.W.pointsMap (Quot.mk _ ⟨S, hS, d⟩ :
          dmFiniteTypeProperStacks.points D.W.toStack) =
          (Quot.mk _ ⟨S, hS, d.obj⟩ :
            dmFiniteTypeProperStacks.points ν.source.X) from rfl)))
      d.property
  have hcontW : IsContainedInInverseImage φ Wint.W
      (ClosedSubstack.top (ClosedSubstack.toStackOver N.source E.W).X) := by
    refine (isContainedInInverseImage_iff φ Wint.W _).mpr fun T x _hx =>
      (inverseImage_prop_iff φ Wint.W.objects T x).mpr ?_
    exact IntegralClosedSubstack.map_mem_of_fieldPoints E φ Wint.W (fun a =>
      (hWint ⟨a.S, a.isSpecOfField, (φ.app ⟨op a.S⟩).toFunctor.obj a.x⟩).mpr
        ((stackPointsMap_mk φ a.S a.isSpecOfField a.x) ▸
          hCpoints (Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩))) T x
  have hEq : Wint.W = D.W := by
    by_contra hne
    exact hmin Wint.W hWD hne hcontW
  have hvgen : @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology D.W.toStack)
      ηD0 Set.univ := by
    rw [IsGenericPoint, D.W.pointsMap_embedding.closure_eq_preimage_closure_image,
      Set.image_singleton, hηD0]
    refine Set.eq_univ_of_forall fun q => ?_
    obtain ⟨⟨S, hS, d⟩, hd⟩ := Quot.exists_rep (show StackPoints D.W.toStack from q)
    have hq : D.W.pointsMap q ∈ C := by
      rw [(congrArg D.W.pointsMap hd.symm).trans (show
        D.W.pointsMap (Quot.mk _ ⟨S, hS, d⟩ :
          dmFiniteTypeProperStacks.points D.W.toStack) =
          (Quot.mk _ ⟨S, hS, d.obj⟩ :
            dmFiniteTypeProperStacks.points ν.source.X) from rfl)]
      exact (hWint ⟨S, hS, d.obj⟩).mp
        (ClosedSubstack.le_iff.mp hEq.ge ⟨op S⟩ d.obj d.property)
    exact hq
  refine ⟨ηD0, hvgen, ?_⟩
  rw [ClosedSubstack.stackPointsMap_inclusionOver, hηD0]
  exact hchart.symm

end HodgeAtoms.Stack
