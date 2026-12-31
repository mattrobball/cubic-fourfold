module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.stack_function_field_pullback
public import HodgeAtoms.Nodes.def.stack_layer.users.chow_quotient.normalization_pushforward_proper
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.dm_stack_principal_divisor
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.cycle_pushforward_single_spec
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.substack_function_field_public.selectedCoarseDenseAffineOpen
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.divisorial_order_eq_scheme_ord_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.normalized_divisor_component_vertical

import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.intrinsic_valuation_chart_exists
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datum.normal_etale_chart
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.divisorial_order_finite_support_child2_separates.divisor_chart_generic_point_support
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.cycle_basis_t0
import HodgeAtoms.Nodes.«def».chow.pointed_etale_chart_refinement
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.points_map_of_scheme
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_isClosed_range
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_embedding
import StacksFrontier.AlgebraicGeometry.Descent.Germs.EtaleStalkDimension

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.open_order.open_ordhom_pullback_order_dvr_flat_local
import HodgeAtoms.Nodes.«def».chow.pointed_etale_chart_refinement_common_field_point
import HodgeAtoms.Nodes.«def».chow.pointed_etale_chart_refinement_modification
import HodgeAtoms.Nodes.«def».chow.pointed_etale_chart_refinement_swap_naturality
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_local_dvr.chart_locally_of_finite_type
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import Hironaka.Scheme.Smooth.Origin
import TauCeti.AlgebraicGeometry.Morphisms.StalkMap
import TauCeti.RingTheory.OrderOfVanishing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_principal_divisor.coarse_local_identity.coarse_normalization_chart_field_naturality
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_rational_pullback.api
import StacksFrontier.AlgebraicGeometry.Morphisms.Flat.FaithfullyFlatSections
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.GenericFibre.GenericResidueFieldOfSpec
import StacksFrontier.AlgebraicGeometry.Morphisms.FiniteType.DimensionFormula
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofScheme_precomp
import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_of_scheme_eq_of_modification
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_map_of_scheme_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_injective.coarse_map_point_homeomorphism.points_injective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_height_substack.etale_chart_closure_dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.normalized_divisor_component_vertical_dvr_scaling

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

private theorem ordFrac_eq_choose_aux {K : Type u} [Field K]
    {X : StackOver (Spec (CommRingCat.of K))} {W : IntegralClosedSubstack X} {k : ℤ}
    (hW : W.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (ν : normalizationDatum X W) (D : IntegralClosedSubstack ν.source)
    (hD : D.dimension = if 0 ≤ k then (k.toNat : WithBot ℕ∞) else ⊥)
    (U : Scheme.{u}) [IsIntegral U] [IsLocallyNoetherian U]
    (ρ : substackFunctionField X W →+* U.functionField) (w : U)
    (hcoh : Order.coheight w = 1)
    [IsDomain (U.presheaf.stalk w)] [IsDiscreteValuationRing (U.presheaf.stalk w)]
    [Ring.KrullDimLE 1 (U.presheaf.stalk w)]
    (hρ : ∀ f : (substackFunctionField X W)ˣ,
      divisorialOrder K X W k hW ν D hD (Additive.ofMul f) =
        Scheme.ord (ρ (f : substackFunctionField X W)) w)
    (x : substackFunctionField X W) :
    (intrinsicValuation_existsUnique K X W k hW ν D hD).choose x =
      Ring.ordFrac (U.presheaf.stalk w) (ρ x) := by
  by_cases hx : x = 0
  · subst hx
    rw [map_zero, map_zero, map_zero]
  · haveI : IsIntegral (selectedCoarseDenseAffineOpen X W).2.2.1 :=
      (selectedCoarseDenseAffineOpen_properties X W).2.2
    obtain ⟨u, hu⟩ : ∃ u : (substackFunctionField X W)ˣ,
        (u : substackFunctionField X W) = x := by
      have hunit : IsUnit x := by
        change IsUnit (show (selectedCoarseDenseAffineOpen X W).2.2.1.functionField from x)
        exact isUnit_iff_ne_zero.mpr hx
      obtain ⟨u, hu⟩ := hunit
      exact ⟨u, hu⟩
    subst hu
    have hf : ρ (u : substackFunctionField X W) ≠ 0 :=
      Units.ne_zero (Units.map ρ.toMonoidHom u)
    have hDiv : divisorialOrder K X W k hW ν D hD (Additive.ofMul u) =
        (WithZero.unitsWithZeroEquiv (Units.map
          (intrinsicValuation_existsUnique K X W k hW ν D hD).choose.toMonoidHom u)).toAdd :=
      rfl
    have h3 : Scheme.ord (ρ (u : substackFunctionField X W)) w =
        (WithZero.unitsWithZeroEquiv (Units.map
          (intrinsicValuation_existsUnique K X W k hW ν D hD).choose.toMonoidHom u)).toAdd := by
      rw [← hρ u]
      exact hDiv
    have h4 := (Scheme.ord_eq_iff hcoh hf).mp h3
    rw [ofAdd_toAdd] at h4
    have h5 : ((WithZero.unitsWithZeroEquiv (Units.map
          (intrinsicValuation_existsUnique K X W k hW ν D hD).choose.toMonoidHom u) :
          Multiplicative ℤ) : WithZero (Multiplicative ℤ)) =
        (intrinsicValuation_existsUnique K X W k hW ν D hD).choose
          (u : substackFunctionField X W) := by
      rw [WithZero.coe_unitsWithZeroEquiv_eq_units_val]
      rfl
    have hordDef : ∀ y : U.functionField,
        AlgebraicGeometry.Scheme.ordHom w hcoh y =
          Ring.ordFrac (U.presheaf.stalk w) y :=
      fun y => rfl
    exact h5.symm.trans (h4.symm.trans (hordDef _))

private theorem ordFrac_cast_aux {S : Scheme.{u}} {t1 t2 : S}
    [IsDomain (S.presheaf.stalk t1)] [IsDiscreteValuationRing (S.presheaf.stalk t1)]
    [Ring.KrullDimLE 1 (S.presheaf.stalk t1)]
    [IsDomain (S.presheaf.stalk t2)] [IsDiscreteValuationRing (S.presheaf.stalk t2)]
    [Ring.KrullDimLE 1 (S.presheaf.stalk t2)]
    {A : Type u} [CommRing A]
    (f : A →+* FractionRing (S.presheaf.stalk t1)) (h : t1 = t2) (y : A) :
    Ring.ordFrac (S.presheaf.stalk t2) ((h ▸ f) y) =
      Ring.ordFrac (S.presheaf.stalk t1) (f y) := by
  cases h
  rfl

private theorem wcStalkDVR_aux {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (W : IntegralClosedSubstack Y)
    (m : ℤ) (_hm : 1 ≤ m)
    (hW : W.dimension = if 0 ≤ (m - 1) + 1 then (((m - 1) + 1).toNat : WithBot ℕ∞) else ⊥)
    (a : normalizationDatum Y W)
    (D : IntegralClosedSubstack a.source)
    (hD : D.dimension = if 0 ≤ m - 1 then ((m - 1).toNat : WithBot ℕ∞) else ⊥)
    (U : Scheme.{u}) [IsIntegral U] [IsLocallyNoetherian U]
    (p : StackInGroupoids.Hom (schemeStack U) a.source.X)
    (hp : IsRepresentableWith (HoldsViaSome @Etale) p)
    (u : U)
    (hu : ∃ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) D.W.toStack) (x : T),
      @IsGenericPoint (dmFiniteTypeProperStacks.points D.W.toStack)
        (dmFiniteTypeProperStacks.pointsTopology D.W.toStack)
        (dmFiniteTypeProperStacks.pointOfScheme D.W.toStack T t x) Set.univ ∧
      dmFiniteTypeProperStacks.pointOfScheme a.source.X U p u =
        dmFiniteTypeProperStacks.pointOfScheme a.source.X T
          (Pseudofunctor.StrongTrans.vcomp t
            (show StackInGroupoids.Hom D.W.toStack a.source.X from
              (ClosedSubstack.inclusionOver a.source D.W).left)) x) :
    IsDomain (U.presheaf.stalk u) ∧ IsDiscreteValuationRing (U.presheaf.stalk u) ∧
      Order.coheight u = 1 := by
  classical
  obtain ⟨_v0, T, pT, hpT_et, hpT_surj, Z, j, hClosed, e, hCompat, w, hGenericW, _hv0⟩ :=
    intrinsicValuation_chart_exists K Y W (m - 1) hW a D hD
  have hIndex := integerDimensionIndex Y a.source W D (m - 1) hW hD
  obtain ⟨hDomT, hDVRT⟩ := chart_local_dvr K Y (m - 1).toNat W hIndex.2.1 a D hIndex.2.2
    T pT hpT_et hpT_surj Z j hClosed e hCompat w hGenericW
  haveI : IsDomain (T.presheaf.stalk (j w)) := hDomT
  haveI : IsDiscreteValuationRing (T.presheaf.stalk (j w)) := hDVRT
  have hgenT : IsGenericPoint (StackPoints.ofScheme pT (j w)) (Set.range D.W.pointsMap) :=
    divisorChartGenericPoint_isGenericPoint a.source D T pT hpT_et hpT_surj Z j hClosed e hCompat
      w hGenericW
  obtain ⟨T₁, t, x, hxgen, hpt⟩ := hu
  have hgenU : IsGenericPoint (StackPoints.ofScheme p u) (Set.range D.W.pointsMap) := by
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points D.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology D.W.toStack
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points a.source.X) :=
      dmFiniteTypeProperStacks.pointsTopology a.source.X
    have hpm : D.W.pointsMap (StackPoints.ofScheme t x) = StackPoints.ofScheme p u := by
      rw [ClosedSubstack.pointsMap_ofScheme]
      exact hpt.symm
    have hcont : Continuous D.W.pointsMap :=
      (ClosedSubstack.pointsMap_embedding D.W).continuous
    have hclosed : IsClosed (Set.range D.W.pointsMap) :=
      ClosedSubstack.pointsMap_isClosed_range D.W
    have hξ : closure ({StackPoints.ofScheme t x} : Set (StackPoints D.W.toStack)) = Set.univ :=
      hxgen
    show closure ({StackPoints.ofScheme p u} : Set (StackPoints a.source.X)) =
      Set.range D.W.pointsMap
    rw [← hpm]
    apply le_antisymm
    · exact closure_minimal (Set.singleton_subset_iff.mpr ⟨StackPoints.ofScheme t x, rfl⟩) hclosed
    · rintro _ ⟨z, rfl⟩
      have hpre : IsClosed (D.W.pointsMap ⁻¹'
          closure ({D.W.pointsMap (StackPoints.ofScheme t x)} :
            Set (StackPoints a.source.X))) :=
        isClosed_closure.preimage hcont
      have hsub : closure ({StackPoints.ofScheme t x} : Set (StackPoints D.W.toStack)) ⊆
          D.W.pointsMap ⁻¹' closure ({D.W.pointsMap (StackPoints.ofScheme t x)} :
            Set (StackPoints a.source.X)) :=
        closure_minimal (Set.singleton_subset_iff.mpr
          (Set.mem_preimage.mpr (subset_closure (Set.mem_singleton _)))) hpre
      have hmem : z ∈ closure ({StackPoints.ofScheme t x} : Set (StackPoints D.W.toStack)) := by
        rw [hξ]
        exact Set.mem_univ z
      exact hsub hmem
  have hptTS : StackPoints.ofScheme pT (j w) = StackPoints.ofScheme p u := by
    have hcl : closure ({StackPoints.ofScheme pT (j w)} : Set (StackPoints a.source.X)) =
        closure ({StackPoints.ofScheme p u} : Set (StackPoints a.source.X)) :=
      inseparable_iff_closure_eq.mp (hgenT.inseparable hgenU)
    exact rationalCycleBasisT0 a.source
      ⟨a.sourceWhole.isDeligneMumford, a.sourceWhole.isSeparated,
        a.sourceWhole.isFiniteType⟩ _ _ hcl
  obtain ⟨V, aU, aT, v, r, haU, haT, hvU, hvT, hrU, hrT⟩ :=
    pointedEtaleChartRefinement p pT hp hpT_et u (j w) hptTS.symm
  haveI : Etale aU := haU
  haveI : Etale aT := haT
  subst hvU
  have hdimT : ringKrullDim (T.presheaf.stalk (j w)) = 1 :=
    IsDiscreteValuationRing.ringKrullDim_eq_one _
  have hdimV : ringKrullDim (V.presheaf.stalk v) = 1 := by
    rw [Stacks.AlgebraicGeometry.ringKrullDim_stalk_eq_of_etale aT v, hvT]
    exact hdimT
  have hdimU : ringKrullDim (U.presheaf.stalk (aU v)) = 1 := by
    rw [← Stacks.AlgebraicGeometry.ringKrullDim_stalk_eq_of_etale aU v]
    exact hdimV
  have hcohu : Order.coheight (aU v) = 1 := by
    have h2 : ringKrullDim (U.presheaf.stalk (aU v)) =
        ((Order.coheight (aU v) : ℕ∞) : WithBot ℕ∞) :=
      AlgebraicGeometry.ringKrullDim_stalk_eq_coheight (X := U) (aU v)
    rw [hdimU] at h2
    have h3 : ((Order.coheight (aU v) : ℕ∞) : WithBot ℕ∞) = (((1 : ℕ∞)) : WithBot ℕ∞) := by
      rw [← h2]
      rfl
    exact WithBot.coe_eq_coe.mp h3
  have hNormalU : IsNormalScheme U := a.normal_etale_chart U p hp
  haveI : IsNormalScheme U := hNormalU
  haveI : IsDomain (U.presheaf.stalk (aU v)) := hNormalU.isDomain_stalk (aU v)
  haveI : IsIntegrallyClosed (U.presheaf.stalk (aU v)) :=
    hNormalU.isIntegrallyClosed_stalk (aU v)
  haveI : IsNoetherianRing (U.presheaf.stalk (aU v)) := inferInstance
  haveI : Ring.KrullDimLE 1 (U.presheaf.stalk (aU v)) := ⟨hdimU.le⟩
  exact ⟨hNormalU.isDomain_stalk _, IsDiscreteValuationRing.of_ringKrullDim_eq_one hdimU,
    hcohu⟩

private theorem chartPoints_eq_aux {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (W : IntegralClosedSubstack Y)
    (m : ℤ) (_hm : 1 ≤ m)
    (hW : W.dimension = if 0 ≤ (m - 1) + 1 then (((m - 1) + 1).toNat : WithBot ℕ∞) else ⊥)
    (a : normalizationDatum Y W)
    (D : IntegralClosedSubstack a.source)
    (hD : D.dimension = if 0 ≤ m - 1 then ((m - 1).toNat : WithBot ℕ∞) else ⊥)
    (U : Scheme.{u}) [IsIntegral U] [IsLocallyNoetherian U]
    (p : StackInGroupoids.Hom (schemeStack U) a.source.X)
    (u : U)
    (hu : ∃ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) D.W.toStack) (x : T),
      @IsGenericPoint (dmFiniteTypeProperStacks.points D.W.toStack)
        (dmFiniteTypeProperStacks.pointsTopology D.W.toStack)
        (dmFiniteTypeProperStacks.pointOfScheme D.W.toStack T t x) Set.univ ∧
      dmFiniteTypeProperStacks.pointOfScheme a.source.X U p u =
        dmFiniteTypeProperStacks.pointOfScheme a.source.X T
          (Pseudofunctor.StrongTrans.vcomp t
            (show StackInGroupoids.Hom D.W.toStack a.source.X from
              (ClosedSubstack.inclusionOver a.source D.W).left)) x)
    (T' : Scheme.{u})
    (p' : StackInGroupoids.Hom (schemeStack T') a.source.X)
    (hp'Et : IsRepresentableWith (HoldsViaSome @Etale) p')
    (hp'Surj : IsRepresentableWith (HoldsViaSome @Surjective) p')
    (Z' : Scheme.{u}) (j' : Z' ⟶ T') (hc' : AlgebraicGeometry.IsClosedImmersion j')
    (e' : @Bicategory.Equivalence (LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1}) _
      (schemeStack Z').toSchPseudofunctor
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} (ClosedSubstack.inclusionOver a.source D.W).left p'))
    (hcomp' : ∀ (S : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (φ : (schemeStack Z').toSchPseudofunctor.obj S),
      (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
          (ClosedSubstack.inclusionOver a.source D.W).left p').app S).toFunctor.obj
            ((e'.hom.app S).toFunctor.obj φ)).down.as = φ.down.as ≫ j')
    (z' : Z') (hgen' : ∃ C ∈ irreducibleComponents Z', IsGenericPoint z' C) :
    StackPoints.ofScheme p' (j' z') = StackPoints.ofScheme p u := by
  classical
  have hgenT : IsGenericPoint (StackPoints.ofScheme p' (j' z')) (Set.range D.W.pointsMap) :=
    divisorChartGenericPoint_isGenericPoint a.source D T' p' hp'Et hp'Surj Z' j' hc' e' hcomp'
      z' hgen'
  obtain ⟨T₁, t, x, hxgen, hpt⟩ := hu
  have hgenU : IsGenericPoint (StackPoints.ofScheme p u) (Set.range D.W.pointsMap) := by
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points D.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology D.W.toStack
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points a.source.X) :=
      dmFiniteTypeProperStacks.pointsTopology a.source.X
    have hpm : D.W.pointsMap (StackPoints.ofScheme t x) = StackPoints.ofScheme p u := by
      rw [ClosedSubstack.pointsMap_ofScheme]
      exact hpt.symm
    have hcont : Continuous D.W.pointsMap :=
      (ClosedSubstack.pointsMap_embedding D.W).continuous
    have hclosed : IsClosed (Set.range D.W.pointsMap) :=
      ClosedSubstack.pointsMap_isClosed_range D.W
    have hξ : closure ({StackPoints.ofScheme t x} : Set (StackPoints D.W.toStack)) = Set.univ :=
      hxgen
    show closure ({StackPoints.ofScheme p u} : Set (StackPoints a.source.X)) =
      Set.range D.W.pointsMap
    rw [← hpm]
    apply le_antisymm
    · exact closure_minimal (Set.singleton_subset_iff.mpr ⟨StackPoints.ofScheme t x, rfl⟩) hclosed
    · rintro _ ⟨z, rfl⟩
      have hpre : IsClosed (D.W.pointsMap ⁻¹'
          closure ({D.W.pointsMap (StackPoints.ofScheme t x)} :
            Set (StackPoints a.source.X))) :=
        isClosed_closure.preimage hcont
      have hsub : closure ({StackPoints.ofScheme t x} : Set (StackPoints D.W.toStack)) ⊆
          D.W.pointsMap ⁻¹' closure ({D.W.pointsMap (StackPoints.ofScheme t x)} :
            Set (StackPoints a.source.X)) :=
        closure_minimal (Set.singleton_subset_iff.mpr
          (Set.mem_preimage.mpr (subset_closure (Set.mem_singleton _)))) hpre
      have hmem : z ∈ closure ({StackPoints.ofScheme t x} : Set (StackPoints D.W.toStack)) := by
        rw [hξ]
        exact Set.mem_univ z
      exact hsub hmem
  have hcl : closure ({StackPoints.ofScheme p' (j' z')} : Set (StackPoints a.source.X)) =
      closure ({StackPoints.ofScheme p u} : Set (StackPoints a.source.X)) :=
    inseparable_iff_closure_eq.mp (hgenT.inseparable hgenU)
  exact rationalCycleBasisT0 a.source
    ⟨a.sourceWhole.isDeligneMumford, a.sourceWhole.isSeparated,
      a.sourceWhole.isFiniteType⟩ _ _ hcl

private theorem commonRefinement_aux {K : Type u} [Field K]
    {S : StackOver (Spec (CommRingCat.of K))}
    {T' Wc : Scheme.{u}} [IsLocallyNoetherian Wc]
    (p' : StackInGroupoids.Hom (schemeStack T') S.X)
    (hp' : IsRepresentableWith (HoldsViaSome @Etale) p')
    (q' : StackInGroupoids.Hom (schemeStack Wc) S.X)
    (w : Wc) (t' : T')
    (hpt : StackPoints.ofScheme p' t' = StackPoints.ofScheme q' w) :
    ∃ (V : Scheme.{u}) (aW : V ⟶ Wc) (aT : V ⟶ T') (v : V),
      Etale aW ∧ aW v = w ∧ aT v = t' ∧ IsLocallyNoetherian V ∧
      Nonempty (Pseudofunctor.StrongTrans.Modification
        ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map aT)).vcomp p')
        ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map aW)).vcomp q')) := by
  classical
  obtain ⟨O, π, hb₁⟩ := hp'.2.2 Wc q'
  let b₁ : π.U ⟶ Wc := yoneda.preimage (π.a ≫ O.toBase)
  have hb₁_eq : yoneda.map b₁ = π.a ≫ O.toBase := yoneda.map_preimage _
  have hb₁et : Etale b₁ := hb₁
  let swapFunctor : ∀ (b₀ : Scheme.{u}ᵒᵖ),
      CategoryTheory.Limits.CategoricalPullback (p'.app ⟨b₀⟩).toFunctor (q'.app ⟨b₀⟩).toFunctor ⥤
        CategoryTheory.Limits.CategoricalPullback (q'.app ⟨b₀⟩).toFunctor (p'.app ⟨b₀⟩).toFunctor := fun b₀ =>
    ((TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} p' q').app ⟨b₀⟩).toFunctor
  have swapIsEquiv : ∀ (b₀ : Scheme.{u}ᵒᵖ), (swapFunctor b₀).IsEquivalence := fun b₀ =>
    TauCeti.Stack.twoFiberProduct.isEquivalence_swap_app.{u + 1, u} p' q' ⟨b₀⟩
  have swapNat : ∀ {b₀ b₁' : Scheme.{u}ᵒᵖ} (u : b₀ ⟶ b₁'),
      TauCeti.Stack.twoFiberProduct.map.{u + 1, u} p' q' u ⋙ swapFunctor b₁' ≅
        swapFunctor b₀ ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} q' p' u := fun {b₀ b₁'} u =>
    (pointedEtaleChartRefinementSwapNaturality p' q' u).choose
  let O' : SpaceRep q' p' :=
    { space := O.space
      isAlgebraicSpace := O.isAlgebraicSpace
      equiv := fun b₀ => O.equiv b₀ ⋙ swapFunctor b₀
      isEquivalence := fun b₀ =>
        @Functor.isEquivalence_trans _ _ _ _ _ _ (O.equiv b₀) (swapFunctor b₀)
          (O.isEquivalence b₀) (swapIsEquiv b₀)
      naturality := fun {b₀ b₁'} u =>
        (Functor.associator _ _ _).symm ≪≫
          Functor.isoWhiskerRight (O.naturality u) (swapFunctor b₁') ≪≫
          Functor.associator _ _ _ ≪≫
          Functor.isoWhiskerLeft (O.equiv b₀) (swapNat u) ≪≫
          (Functor.associator _ _ _).symm }
  let a₁ : π.U ⟶ T' := yoneda.preimage (π.a ≫ O'.toBase)
  have ha₁_eq : yoneda.map a₁ = π.a ≫ O'.toBase := yoneda.map_preimage _
  obtain ⟨L, hL, iT, iW, hiT, hiW, ⟨eL⟩⟩ :=
    pointedEtaleChartRefinementCommonFieldPoint p' q' t' w hpt
  let cL : CategoryTheory.Limits.CategoricalPullback (p'.app ⟨op L⟩).toFunctor (q'.app ⟨op L⟩).toFunctor :=
    ⟨ULift.up (Discrete.mk iT), ULift.up (Discrete.mk iW), eL⟩
  have : (O.equiv (op L)).IsEquivalence := O.isEquivalence (op L)
  obtain ⟨z_obj, ⟨hz_iso⟩⟩ := Functor.EssSurj.mem_essImage (F := O.equiv (op L)) cL
  let z : O.space.obj (op L) := pt O.space z_obj
  have hz_iso' : (O.equiv (op L)).obj (ULift.up (Discrete.mk z)) ≅ cL := hz_iso
  have hz_W : O.toBase.app (op L) z = iW := hom_eq (yoneda.obj Wc) hz_iso'.hom.snd
  have hz_T : O'.toBase.app (op L) z = iT := hom_eq (yoneda.obj T') hz_iso'.hom.fst
  let g : yoneda.obj L ⟶ O.space := yonedaEquiv.symm z
  have hg_W : g ≫ O.toBase = yoneda.map iW := by
    apply yonedaEquiv.injective
    change O.toBase.app (op L) (g.app (op L) (𝟙 L)) = 𝟙 L ≫ iW
    have hg0 : g.app (op L) (𝟙 L) = z := by simp [g, yonedaEquiv]
    rw [hg0, hz_W, Category.id_comp]
  have hg_T : g ≫ O'.toBase = yoneda.map iT := by
    apply yonedaEquiv.injective
    change O'.toBase.app (op L) (g.app (op L) (𝟙 L)) = 𝟙 L ≫ iT
    have hg0 : g.app (op L) (𝟙 L) = z := by simp [g, yonedaEquiv]
    rw [hg0, hz_T, Category.id_comp]
  let hrep := π.isEtaleAtlas.relativelyRepresentable
  let P₁ : Scheme.{u} := hrep.pullback g
  let t₁ : P₁ ⟶ π.U := hrep.fst' g
  let s₁ : P₁ ⟶ L := hrep.snd g
  have hs₁ : Surjective s₁ := π.isEtaleAtlas.surjective_snd g
  have hsq₁ : IsPullback (yoneda.map t₁) (yoneda.map s₁) π.a g := hrep.isPullback' g
  have ht₁_W : t₁ ≫ b₁ = s₁ ≫ iW := by
    apply yoneda.map_injective
    rw [Functor.map_comp, hb₁_eq, ← Category.assoc, hsq₁.w, Category.assoc, hg_W,
      ← Functor.map_comp]
  have ht₁_T : t₁ ≫ a₁ = s₁ ≫ iT := by
    apply yoneda.map_injective
    rw [Functor.map_comp, ha₁_eq, ← Category.assoc, hsq₁.w, Category.assoc, hg_T,
      ← Functor.map_comp]
  have fieldPoints : ∀ {S' : Scheme.{u}}, IsSpecOfField S' → Subsingleton S' ∧ Nonempty S' := by
    intro S' hS'
    obtain ⟨K', hK', ⟨e'⟩⟩ := hS'
    let _ := hK'.toField
    let e' : S' ≅ Spec (CommRingCat.of K') := e'
    refine ⟨⟨fun s₁ s₂ => ?_⟩, ⟨e'.inv default⟩⟩
    rw [← Scheme.hom_inv_apply e' s₁, ← Scheme.hom_inv_apply e' s₂,
      Subsingleton.elim (e'.hom s₁) (e'.hom s₂)]
  obtain ⟨l₀⟩ := (fieldPoints hL).2
  obtain ⟨p₁, hp₁⟩ := hs₁.surj l₀
  haveI : Etale b₁ := hb₁et
  refine ⟨π.U, b₁, a₁, t₁ p₁, hb₁et, ?_, ?_,
    LocallyOfFiniteType.isLocallyNoetherian b₁, ?_⟩
  · rw [← Scheme.Hom.comp_apply, ht₁_W, Scheme.Hom.comp_apply, hp₁]
    exact hiW l₀
  · rw [← Scheme.Hom.comp_apply, ht₁_T, Scheme.Hom.comp_apply, hp₁]
    exact hiT l₀
  · exact pointedEtaleChartRefinementModification p' q' a₁ b₁ O O' rfl (fun _ _ => rfl) π.a
      hb₁_eq.symm ha₁_eq.symm

/-- Orders on a common chart for order proportionality at a divisor `V₁` of the coarse
space `M`: in the coarse package for `S = W~` with coarse moduli space `(M, π)`, given a
comparison isomorphism `e` of function fields (`π` factors through the whole substack of
`M` by `π₀` with `ν* ∘ e⁻¹` the pullback along `π₀`), `k`-dimensional divisors `D` of
`S` and `D'` of the normalization source `M~` of the whole substack of `M` with the same
reduced image `V₁` in `M`, and a common chart `Wc` as in
`order_proportionality_common_chart` (morphisms `q, q'` over the generic points of
`D, D'` at a common point `w`, with agreement of the composites to `M` up to
modification and the pullback chart `U₀`) in which `q` is representable étale, there
are ring homomorphisms `ρ : K(W) ⟶ K(Wc)` and `ρ' : K(M_whole) ⟶ K(Wc)` and a positive
natural number `ε'` (the ramification index at `w` over `D'`) such that `ρ` computes
the order along `D` as the scheme order at `w`, `ε'` times the order along `D'` after
`e` is the scheme order at `w` of `ρ'` after `e`, and `ρ'` after `e` equals `ρ` on
every unit. No étale property is assumed for `q'`, so the factor `ε'` cannot in
general be taken to be 1. -/
@[blueprint "generically_finite_image.coarse_moduli_pushforward_principal_divisor.coarse_divisor_formula.divisor_formula_of_comparison.coarse_local_identity.order_proportionality_common_chart_orders"]
theorem coarseLocalIdentity_order_proportionality_common_chart_orders {K : Type u} [Field K]
    {X : StackOver (Spec (CommRingCat.of K))} (k : ℤ) (hk : 0 ≤ k)
    (W : IntegralClosedSubstack X)
    (hW : W.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (ν : normalizationDatum X W)
    (M : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))))
    (π : StackOver.Hom ν.source (StackOver.ofAlgSpace M))
    (hM : IsDeligneMumford (StackOver.ofAlgSpace M).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace M) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace M))
    (hCoarse : coarseModuliSpaceDMStack ν.source
      ν.sourceWhole.isDeligneMumford ν.sourceWhole.isSeparated
      ν.sourceWhole.isFiniteType M.left π.left)
    (hπ : IsProperMorphismDMStacks
      ⟨ν.sourceWhole.isDeligneMumford, ν.sourceWhole.isSeparated,
        ν.sourceWhole.isFiniteType⟩ hM π)
    (MWhole : IntegralClosedSubstack (StackOver.ofAlgSpace M))
    (hMtop : MWhole.W.objects.prop = ⊤)
    (hMdim : MWhole.dimension =
      if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (νM : normalizationDatum (StackOver.ofAlgSpace M) MWhole)
    (hstab : genericStabilizerOrder X W =
      genericStabilizerOrder ν.source ν.sourceWhole)
    (e : substackFunctionField X W ≃+*
      substackFunctionField (StackOver.ofAlgSpace M) MWhole)
    (he : ∃ π₀ : StackOver.Hom ν.source (MWhole.W.toStackOver (StackOver.ofAlgSpace M)),
      Nonempty (Pseudofunctor.StrongTrans.Modification
        (π₀.left.vcomp (ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M) MWhole.W).left)
        π.left) ∧
      StackFunctionFieldPullback (StackOver.ofAlgSpace M) ν.source MWhole ν.sourceWhole π₀
        (ν.fieldIso.toRingHom.comp e.symm.toRingHom)) :
    ∀ (i : {D : IntegralClosedSubstack ν.source //
        D.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k})
      (j : {D : IntegralClosedSubstack νM.source //
        D.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k})
      (V₁ V₂ : IntegralClosedSubstack (StackOver.ofAlgSpace M))
      (r : StackOver.Hom (i.1.W.toStackOver ν.source)
        (V₁.W.toStackOver (StackOver.ofAlgSpace M))) (d : ℕ)
      (r' : StackOver.Hom (j.1.W.toStackOver νM.source)
        (V₂.W.toStackOver (StackOver.ofAlgSpace M))) (d' : ℕ),
      (IsProperMorphismDMStacks (closedSubstack_inherits_stack_properties ν.source i.1)
          (closedSubstack_inherits_stack_properties (StackOver.ofAlgSpace M) V₁) r ∧
        Nonempty (((show i.1.W.toStack.toSchPseudofunctor ⟶
            V₁.W.toStack.toSchPseudofunctor from r.left) ≫
            (show V₁.W.toStack.toSchPseudofunctor ⟶
              (StackOver.ofAlgSpace M).X.toSchPseudofunctor from
              (V₁.W.inclusionOver (StackOver.ofAlgSpace M)).left)) ≅
          (show i.1.W.toStack.toSchPseudofunctor ⟶ ν.source.X.toSchPseudofunctor from
            (i.1.W.inclusionOver ν.source).left) ≫
            (show ν.source.X.toSchPseudofunctor ⟶
              (StackOver.ofAlgSpace M).X.toSchPseudofunctor from π.left)) ∧
        @Dense (dmFiniteTypeProperStacks.points V₁.W.toStack)
          (dmFiniteTypeProperStacks.pointsTopology V₁.W.toStack)
          {y | ∃ a : StackFieldPoint i.1.W.toStack.toSchPseudofunctor,
            y = (show dmFiniteTypeProperStacks.points V₁.W.toStack from
              Quot.mk _ ⟨a.S, a.isSpecOfField, (r.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)} ∧
        HasCoarseDegree i.1 V₁ r d) →
      (IsProperMorphismDMStacks (closedSubstack_inherits_stack_properties νM.source j.1)
          (closedSubstack_inherits_stack_properties (StackOver.ofAlgSpace M) V₂) r' ∧
        Nonempty (((show j.1.W.toStack.toSchPseudofunctor ⟶
            V₂.W.toStack.toSchPseudofunctor from r'.left) ≫
            (show V₂.W.toStack.toSchPseudofunctor ⟶
              (StackOver.ofAlgSpace M).X.toSchPseudofunctor from
              (V₂.W.inclusionOver (StackOver.ofAlgSpace M)).left)) ≅
          (show j.1.W.toStack.toSchPseudofunctor ⟶ νM.source.X.toSchPseudofunctor from
            (j.1.W.inclusionOver νM.source).left) ≫
            (show νM.source.X.toSchPseudofunctor ⟶
              (StackOver.ofAlgSpace M).X.toSchPseudofunctor from
              (show νM.source.toOver ⟶ (StackOver.ofAlgSpace M).toOver from νM.nu ≫ ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M) MWhole.W).left)) ∧
        @Dense (dmFiniteTypeProperStacks.points V₂.W.toStack)
          (dmFiniteTypeProperStacks.pointsTopology V₂.W.toStack)
          {y | ∃ a : StackFieldPoint j.1.W.toStack.toSchPseudofunctor,
            y = (show dmFiniteTypeProperStacks.points V₂.W.toStack from
              Quot.mk _ ⟨a.S, a.isSpecOfField, (r'.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)} ∧
        HasCoarseDegree j.1 V₂ r' d') →
      V₁ = V₂ →
      ∀ (π₀ : StackOver.Hom ν.source (MWhole.W.toStackOver (StackOver.ofAlgSpace M)))
        (U₀ : Scheme.{u})
        (i₀ : U₀ ⟶ (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.1)
        (j₀ : U₀ ⟶ (selectedCoarseDenseAffineOpen (StackOver.ofAlgSpace M) MWhole).2.2.1)
        (Wc : Scheme.{u}) [AlgebraicGeometry.IsIntegral Wc] [IsLocallyNoetherian Wc]
        (q : StackInGroupoids.Hom (schemeStack Wc) ν.source.X)
        (q' : StackInGroupoids.Hom (schemeStack Wc) νM.source.X)
        (w : Wc),
        IsRepresentableWith (HoldsViaSome @Etale) q →
        Nonempty (Pseudofunctor.StrongTrans.Modification
          (π₀.left.vcomp (ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M) MWhole.W).left)
          π.left) →
        IsOpenImmersion i₀ → DenseRange i₀ → AlgebraicGeometry.IsIntegral U₀ →
        IsDominant i₀ → IsDominant j₀ →
        (∀ [AlgebraicGeometry.IsIntegral (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.1]
          [AlgebraicGeometry.IsIntegral (selectedCoarseDenseAffineOpen (StackOver.ofAlgSpace M) MWhole).2.2.1]
          [AlgebraicGeometry.IsIntegral U₀] [IsDominant i₀] [IsDominant j₀]
          (x : substackFunctionField (StackOver.ofAlgSpace M) MWhole),
          (AlgebraicGeometry.Scheme.Hom.functionFieldMap i₀)
            ((ν.fieldIso.toRingHom.comp e.symm.toRingHom) x) =
          (AlgebraicGeometry.Scheme.Hom.functionFieldMap j₀) x) →
        (∃ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) i.1.W.toStack) (x : T),
          @IsGenericPoint (dmFiniteTypeProperStacks.points i.1.W.toStack)
            (dmFiniteTypeProperStacks.pointsTopology i.1.W.toStack)
            (dmFiniteTypeProperStacks.pointOfScheme i.1.W.toStack T t x) Set.univ ∧
          dmFiniteTypeProperStacks.pointOfScheme ν.source.X Wc q w =
            dmFiniteTypeProperStacks.pointOfScheme ν.source.X T
              (Pseudofunctor.StrongTrans.vcomp t
                (show StackInGroupoids.Hom i.1.W.toStack ν.source.X from
                  (ClosedSubstack.inclusionOver ν.source i.1.W).left)) x) →
        (∃ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) j.1.W.toStack) (x : T),
          @IsGenericPoint (dmFiniteTypeProperStacks.points j.1.W.toStack)
            (dmFiniteTypeProperStacks.pointsTopology j.1.W.toStack)
            (dmFiniteTypeProperStacks.pointOfScheme j.1.W.toStack T t x) Set.univ ∧
          dmFiniteTypeProperStacks.pointOfScheme νM.source.X Wc q' w =
            dmFiniteTypeProperStacks.pointOfScheme νM.source.X T
              (Pseudofunctor.StrongTrans.vcomp t
                (show StackInGroupoids.Hom j.1.W.toStack νM.source.X from
                  (ClosedSubstack.inclusionOver νM.source j.1.W).left)) x) →
        Nonempty (((show (schemeStack Wc).toSchPseudofunctor ⟶
            MWhole.W.toStack.toSchPseudofunctor from (q.vcomp π₀.left)) ≫
            (show MWhole.W.toStack.toSchPseudofunctor ⟶
              (StackOver.ofAlgSpace M).X.toSchPseudofunctor from
              (ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M) MWhole.W).left)) ≅
          ((show (schemeStack Wc).toSchPseudofunctor ⟶
            MWhole.W.toStack.toSchPseudofunctor from (q'.vcomp νM.nu.left)) ≫
            (show MWhole.W.toStack.toSchPseudofunctor ⟶
              (StackOver.ofAlgSpace M).X.toSchPseudofunctor from
              (ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M) MWhole.W).left))) →
        ∃ (ρ : substackFunctionField X W →+* Wc.functionField)
          (ρ' : substackFunctionField (StackOver.ofAlgSpace M) MWhole →+* Wc.functionField)
          (ε' : ℕ), 0 < ε' ∧
          (∀ f : (substackFunctionField X W)ˣ,
            divisorialOrder K X W k hW ν i.1 (by simpa [i.2.2] using i.2.1)
                (Additive.ofMul f) =
              Scheme.ord (ρ (f : substackFunctionField X W)) w) ∧
          (∀ f : (substackFunctionField X W)ˣ,
            (ε' : ℤ) * divisorialOrder K (StackOver.ofAlgSpace M) MWhole k hMdim νM j.1
                (by simpa [j.2.2] using j.2.1)
                (Additive.ofMul (Units.map e.toMonoidHom f)) =
              Scheme.ord (ρ' (e (f : substackFunctionField X W))) w) ∧
          (∀ g : (substackFunctionField X W)ˣ,
            ρ' (e (g : substackFunctionField X W)) = ρ (g : substackFunctionField X W)) := by
  intro i j V₁ V₂ r d r' d' h1 h2 hV π₀ U₀ i₀ j₀ Wc _ _ q q' w
    hEtq _hπ₀mod _hi₀open _hi₀dense _hU₀int _hi₀dom _hj₀dom
    _hψeq huD huD' _hoverM
  have hk1 : (k + 1) - 1 = k := by ring
  obtain ⟨ρ, -, hρ, hρchart⟩ := divisorialOrder_eq_schemeOrd_chart_compatible X W (k + 1) (by omega)
    (by rw [hk1]; exact hW) ν i.1
    (by rw [hk1, if_pos i.2.2]; exact i.2.1) Wc q hEtq w huD
  have hiD : i.1.dimension = if 0 ≤ k then (k.toNat : WithBot ℕ∞) else ⊥ := by
    rw [if_pos i.2.2]; exact i.2.1
  have hjD : j.1.dimension = if 0 ≤ k then (k.toNat : WithBot ℕ∞) else ⊥ := by
    rw [if_pos j.2.2]; exact j.2.1
  obtain ⟨ε', hε'pos, hkey⟩ : ∃ ε' : ℕ, 0 < ε' ∧
      ∀ x : substackFunctionField X W,
        (intrinsicValuation_existsUnique K X W k hW ν i.1 hiD).choose x =
          ((intrinsicValuation_existsUnique K (StackOver.ofAlgSpace M) MWhole k
            hMdim νM j.1 hjD).choose (e x)) ^ ε' := by
    classical
    have hWcDVR : IsDomain (Wc.presheaf.stalk w) ∧
        IsDiscreteValuationRing (Wc.presheaf.stalk w) ∧ Order.coheight w = 1 :=
      wcStalkDVR_aux X W (k + 1) (by omega) (by simpa [hk1] using hW) ν i.1
        (by simpa [hk1] using hiD) Wc q hEtq w huD
    obtain ⟨hWcDom, hWcDvr, hcohW⟩ := hWcDVR
    letI : IsDomain (Wc.presheaf.stalk w) := hWcDom
    letI : IsDiscreteValuationRing (Wc.presheaf.stalk w) := hWcDvr
    letI : Ring.KrullDimLE 1 (Wc.presheaf.stalk w) :=
      ⟨(IsDiscreteValuationRing.ringKrullDim_eq_one _).le⟩
    -- The intrinsic chart for `D'` on `M~`, with its DVR stalk at `t' = j' z'`.
    obtain ⟨v', T', p', hp'Et, hp'Surj, Z', j', hc', e', hcomp', z', hgen', -⟩ :=
        intrinsicValuation_chart_exists K (StackOver.ofAlgSpace M) MWhole k hMdim νM j.1 hjD
    have hIndex' := integerDimensionIndex (StackOver.ofAlgSpace M) νM.source MWhole j.1 k
        hMdim hjD
    have hLocal' := chart_local_dvr K (StackOver.ofAlgSpace M) k.toNat MWhole hIndex'.2.1
        νM j.1 hIndex'.2.2 T' p' hp'Et hp'Surj Z' j' hc' e' hcomp' z' hgen'
    haveI : IsDomain (T'.presheaf.stalk (j' z')) := hLocal'.choose
    haveI : IsDiscreteValuationRing (T'.presheaf.stalk (j' z')) := hLocal'.choose_spec
    haveI : Ring.KrullDimLE 1 (T'.presheaf.stalk (j' z')) :=
        ⟨IsDiscreteValuationRing.ringKrullDim_eq_one _ |>.le⟩
    -- A common refinement scheme `V` of `Wc` and `T'` over `M~`, étale over `Wc`.
    have hpt' : StackPoints.ofScheme p' (j' z') = StackPoints.ofScheme q' w :=
        chartPoints_eq_aux (StackOver.ofAlgSpace M) MWhole (k + 1) (by omega)
            (by rw [hk1]; exact hMdim) νM j.1
            (by rw [hk1, if_pos j.2.2]; exact j.2.1) Wc q' w huD' T' p' hp'Et hp'Surj Z' j' hc' e'
            hcomp' z' hgen'
    obtain ⟨V, aW, aT, v, haWet, haWv, haTv, hVnoeth, hmodV⟩ :=
        commonRefinement_aux p' hp'Et q' w (j' z') hpt'
    haveI : IsLocallyNoetherian V := hVnoeth
    haveI : Etale aW := haWet
    subst haWv
    have hT'noeth : IsLocallyNoetherian T' := by
        let fT' := νM.source.str ((p'.app (.mk (op T'))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T' ⟶ T')) from ⟨⟨𝟙 T'⟩⟩))
        have hfT' : LocallyOfFiniteType fT' :=
            chart_locallyOfFiniteType νM.source νM.sourceWhole.isFiniteType T' p' hp'Et
        exact LocallyOfFiniteType.isLocallyNoetherian fT'
    haveI : IsLocallyNoetherian T' := hT'noeth
    have hNormalT' : IsNormalScheme T' := νM.normal_etale_chart T' p' hp'Et
    haveI : IsDomain (T'.presheaf.stalk (aT v)) := hNormalT'.isDomain_stalk _
    haveI : IsIntegrallyClosed (T'.presheaf.stalk (aT v)) :=
        hNormalT'.isIntegrallyClosed_stalk _
    haveI : IsDiscreteValuationRing (T'.presheaf.stalk (aT v)) :=
        IsDiscreteValuationRing.of_ringKrullDim_eq_one (by
            rw [haTv]
            exact IsDiscreteValuationRing.ringKrullDim_eq_one _)
    haveI : Ring.KrullDimLE 1 (T'.presheaf.stalk (aT v)) :=
        ⟨IsDiscreteValuationRing.ringKrullDim_eq_one _ |>.le⟩
    -- Fraction-field compatibility of the étale stalk map `aW`.
    haveI : IsLocalHom (aW.stalkMap v).hom :=
        AlgebraicGeometry.Scheme.Hom.isLocalHom_stalkMap_toAlgebra aW v
    obtain ⟨hVDom, hVDVR, Fa, hFaExt, hFaOrd⟩ :=
        ordFrac_eq_of_flat_local_dvr (aW.stalkMap v).hom (Flat.stalkMap aW v)
            (AlgebraicGeometry.map_maximalIdeal_stalkMap_of_etale aW v)
    haveI : IsDomain (V.presheaf.stalk v) := hVDom
    haveI : IsDiscreteValuationRing (V.presheaf.stalk v) := hVDVR
    haveI : Ring.KrullDimLE 1 (V.presheaf.stalk v) :=
        ⟨IsDiscreteValuationRing.ringKrullDim_eq_one _ |>.le⟩
    -- Ramification scaling for the stalk map `aT`.
    haveI : IsLocalHom (aT.stalkMap v).hom :=
      AlgebraicGeometry.Scheme.Hom.isLocalHom_stalkMap_toAlgebra aT v
    obtain ⟨ϖ', hϖ'irr⟩ := IsDiscreteValuationRing.exists_irreducible
      (T'.presheaf.stalk (aT v))
    have hϖ'0 : (aT.stalkMap v).hom ϖ' ≠ 0 := by
      have hgenmax : IsMax (genericPoint Wc) := by
        intro y _
        apply specializes_iff_mem_closure.mpr
        rw [genericPoint_spec Wc]
        exact Set.mem_univ y
      have hgen0 : Order.coheight (genericPoint Wc) = 0 := Order.IsMax.coheight_eq_zero hgenmax
      have hqneq : StackPoints.ofScheme q (genericPoint Wc) ≠
          StackPoints.ofScheme q (aW v) := by
        intro heq
        have hη := etaleChart_coheight ν.source
          ⟨ν.sourceWhole.isDeligneMumford, ν.sourceWhole.isSeparated,
            ν.sourceWhole.isFiniteType⟩ q hEtq (genericPoint Wc)
        have hw := etaleChart_coheight ν.source
          ⟨ν.sourceWhole.isDeligneMumford, ν.sourceWhole.isSeparated,
            ν.sourceWhole.isFiniteType⟩ q hEtq (aW v)
        rw [heq, ← hw, hcohW] at hη
        rw [hgen0] at hη
        norm_num at hη
      intro hzero
      have hker : IsLocalRing.maximalIdeal (T'.presheaf.stalk (aT v)) ≤
          RingHom.ker (aT.stalkMap v).hom := by
        rw [hϖ'irr.maximalIdeal_eq, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
        exact hzero
      have hspec : ∀ z : Spec (V.presheaf.stalk v),
          (Spec.map (aT.stalkMap v)) z =
            IsLocalRing.closedPoint (T'.presheaf.stalk (aT v)) := by
        intro z
        rw [Spec.map_apply]
        apply PrimeSpectrum.ext
        exact ((IsLocalRing.maximalIdeal.isMaximal _).eq_of_le
          ((PrimeSpectrum.comap (aT.stalkMap v).hom z).isPrime.ne_top)
          (hker.trans (Ideal.ker_le_comap _))).symm
      have htarget : ∀ z : Spec (V.presheaf.stalk v),
          aT (V.fromSpecStalk v z) = aT v := by
        intro z
        have h := congrArg (fun f : Spec (V.presheaf.stalk v) ⟶ T' => f z)
          (Scheme.SpecMap_stalkMap_fromSpecStalk (f := aT) (x := v))
        simpa only [Scheme.Hom.comp_apply, hspec, Scheme.fromSpecStalk_closedPoint] using h.symm
      let Z := Spec (V.presheaf.stalk v)
      let zη : Z := genericPoint Z
      let z₀ : Z := IsLocalRing.closedPoint (V.presheaf.stalk v)
      have hWη : aW (V.fromSpecStalk v zη) = genericPoint Wc := by
        have hi := Stacks.AlgebraicGeometry.Scheme.Hom.stalkMap_injective_of_flat aW v
        have hg := Stacks.AlgebraicGeometry.map_genericPoint_Spec_map (aW.stalkMap v) hi
        have h := congrArg (fun f : Z ⟶ Wc => f zη)
          (Scheme.SpecMap_stalkMap_fromSpecStalk (f := aW) (x := v))
        simpa only [zη, Z, Scheme.Hom.comp_apply, hg,
          Stacks.AlgebraicGeometry.fromSpecStalk_genericPoint] using h.symm
      have hW₀ : aW (V.fromSpecStalk v z₀) = aW v := by
        simp only [z₀, Scheme.fromSpecStalk_closedPoint]
      have hchart : ∀ z : V, StackPoints.ofScheme q' (aW z) =
          StackPoints.ofScheme p' (aT z) := by
        intro z
        obtain ⟨m⟩ := hmodV
        have hm := StackPoints.ofScheme_eq_of_modification m z
        simpa only [StackPoints.ofScheme_precomp] using hm.symm
      have hq'eq : StackPoints.ofScheme q' (genericPoint Wc) =
          StackPoints.ofScheme q' (aW v) := by
        have hη := hchart (V.fromSpecStalk v zη)
        have h₀ := hchart (V.fromSpecStalk v z₀)
        rw [hWη, htarget zη] at hη
        rw [hW₀, htarget z₀] at h₀
        exact hη.trans h₀.symm
      have hπeq : stackPointsMap π.left (StackPoints.ofScheme q (genericPoint Wc)) =
          stackPointsMap π.left (StackPoints.ofScheme q (aW v)) := by
        let ι := (ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M) MWhole.W).left
        obtain ⟨mπ⟩ := _hπ₀mod
        obtain ⟨mover⟩ := _hoverM
        have hπcomp : stackPointsMap ι ∘ stackPointsMap π₀.left = stackPointsMap π.left :=
          stackPointsMap_comp_of_iso π₀.left ι π.left (asIso (Pseudofunctor.StrongTrans.Hom.of mπ))
        have hpoint : ∀ t : Wc,
            stackPointsMap π.left (StackPoints.ofScheme q t) =
              stackPointsMap ι (stackPointsMap νM.nu.left (StackPoints.ofScheme q' t)) := by
          intro t
          have hm := StackPoints.ofScheme_eq_of_modification mover.hom.as t
          change StackPoints.ofScheme ((q.vcomp π₀.left).vcomp ι) t =
            StackPoints.ofScheme ((q'.vcomp νM.nu.left).vcomp ι) t at hm
          have hL := stackPointsMap_ofScheme_comp (q.vcomp π₀.left) ι t
          have hR := stackPointsMap_ofScheme_comp (q'.vcomp νM.nu.left) ι t
          have hL' := stackPointsMap_ofScheme_comp q π₀.left t
          have hR' := stackPointsMap_ofScheme_comp q' νM.nu.left t
          exact (congrFun hπcomp _).symm.trans
            ((congrArg (stackPointsMap ι) hL').trans
              (hL.trans (hm.trans (hR.symm.trans (congrArg (stackPointsMap ι) hR'.symm)))))
        rw [hpoint, hpoint]
        exact congrArg (fun ξ => stackPointsMap ι (stackPointsMap νM.nu.left ξ)) hq'eq
      have hchosen : ∀ ξ : StackPoints ν.source.X,
          stackPointsMap π.left ξ = Classical.choose (stackPoints_map_continuous π.left) ξ := by
        intro ξ
        refine Quot.inductionOn ξ ?_
        rintro ⟨S, hS, x⟩
        exact (stackPointsMap_mk (X := ν.source.X) (Y := (StackOver.ofAlgSpace M).X)
          π.left S hS x).trans
          (((Classical.choose_spec (stackPoints_map_continuous π.left)).2 ⟨S, hS, x⟩).symm)
      apply hqneq
      apply coarseMap_pointsBijective_injective
        ⟨ν.sourceWhole.isDeligneMumford, ν.sourceWhole.isSeparated,
          ν.sourceWhole.isFiniteType⟩ M π hCoarse
      exact (hchosen _).symm.trans (hπeq.trans (hchosen _))
    obtain ⟨Fb, ε', hε'ne, hFbExt, hFbScale⟩ :=
      dvrOrdFrac_scaling_of_localHom (aT.stalkMap v).hom hϖ'irr hϖ'0
    have hε'pos : 0 < ε' := Nat.pos_of_ne_zero hε'ne
    -- The two fraction-field pullbacks to `V` agree.
    haveI : IsFractionRing (Wc.presheaf.stalk (aW v)) Wc.functionField := inferInstance
    let φWc : FractionRing (Wc.presheaf.stalk (aW v)) ≃ₐ[Wc.presheaf.stalk (aW v)]
        Wc.functionField :=
      FractionRing.algEquiv (Wc.presheaf.stalk (aW v)) Wc.functionField
    let σ' : substackFunctionField (StackOver.ofAlgSpace M) MWhole →+*
        FractionRing (T'.presheaf.stalk (aT v)) :=
      haTv ▸ ((chartRationalPullback (StackOver.ofAlgSpace M) MWhole νM T' p' hp'Et hp'Surj
        (j' z')).comp νM.fieldIso.toRingHom)
    let Fa' : Wc.functionField →+* FractionRing (V.presheaf.stalk v) :=
      Fa.comp φWc.symm.toRingHom
    have hcompat : ∀ x : substackFunctionField (StackOver.ofAlgSpace M) MWhole,
        Fa' (ρ (e.symm x)) = Fb (σ' x) := by
      obtain ⟨ρU, pWU, eU, hUdom, hUlift, hUcoarse, hUeval, hρdef⟩ := hρchart
      have hpull := coarseNormalization_chartField_naturality ν.source (StackOver.ofAlgSpace M)
        ν.sourceWhole MWhole νM π (ν.fieldIso.toRingHom.comp e.symm.toRingHom) he
        π₀ _hπ₀mod Wc q q' _hoverM T' p' hp'Et hp'Surj V aW aT v hmodV ρU
        ⟨pWU, eU, hUdom, hUlift, hUcoarse, hUeval⟩ Fa Fb hFaExt hFbExt
      have hσ (x : substackFunctionField (StackOver.ofAlgSpace M) MWhole) :
          σ' x = chartRationalPullback (StackOver.ofAlgSpace M) MWhole νM T' p' hp'Et
            hp'Surj (aT v) (νM.fieldIso x) := by
        have hcast : ∀ (a b : T') (h : a = b),
            (h ▸ ((chartRationalPullback (StackOver.ofAlgSpace M) MWhole νM T' p' hp'Et
              hp'Surj b).comp νM.fieldIso.toRingHom)) =
            (chartRationalPullback (StackOver.ofAlgSpace M) MWhole νM T' p' hp'Et
              hp'Surj a).comp νM.fieldIso.toRingHom := by
          intro a b h
          cases h
          rfl
        exact DFunLike.congr_fun (hcast (aT v) (j' z') haTv) x
      intro x
      calc
        Fa' (ρ (e.symm x)) = Fa (ρU (ν.fieldIso (e.symm x))) := by
          rw [hρdef]
          simp [Fa', φWc, RingHom.comp_apply]
          exact congrArg Fa (RingHom.comp_apply ρU ν.fieldIso.toRingHom (e.symm x))
        _ = Fb (chartRationalPullback (StackOver.ofAlgSpace M) MWhole νM T' p' hp'Et
              hp'Surj (aT v) (νM.fieldIso x)) := hpull x
        _ = Fb (σ' x) := congrArg Fb (hσ x).symm
    -- Multiplicative key identity.
    have hform' := (intrinsicValuation_existsUnique K (StackOver.ofAlgSpace M) MWhole k
      hMdim νM j.1 hjD).choose_spec.1
      T' p' hp'Et hp'Surj Z' j' hc' e' hcomp' z' hgen'
    refine ⟨ε', hε'pos, ?_⟩
    intro x
    by_cases hx : x = 0
    · subst hx
      rw [map_zero, map_zero, map_zero, zero_pow hε'ne]
    · -- ordFrac at `w` of `ρ x` is the intrinsic valuation at `D`.
      have hordφ : ∀ z : FractionRing (Wc.presheaf.stalk (aW v)),
          Ring.ordFrac (Wc.presheaf.stalk (aW v)) (φWc z) =
            Ring.ordFrac (Wc.presheaf.stalk (aW v)) z :=
        fun z => TauCeti.Ring.ordFrac_map_of_ringEquiv (RingEquiv.refl _) φWc.toRingHom (fun a0 => φWc.commutes a0) z
      have hA : (intrinsicValuation_existsUnique K X W k hW ν i.1
            (by simpa [i.2.2] using i.2.1)).choose x =
          Ring.ordFrac (Wc.presheaf.stalk (aW v)) (ρ x) :=
        ordFrac_eq_choose_aux hW ν i.1 (by simpa [i.2.2] using i.2.1) Wc ρ (aW v) hcohW
          (fun f => by simpa only [hk1] using hρ f) x
      have hc := hcompat (e x)
      rw [RingEquiv.symm_apply_apply] at hc
      have hσ'ord : Ring.ordFrac (T'.presheaf.stalk (aT v)) (σ' (e x)) =
          (intrinsicValuation_existsUnique K (StackOver.ofAlgSpace M) MWhole k hMdim νM
            j.1 hjD).choose (e x) := by
        have h1 := DFunLike.congr_fun hform' (e x)
        simp only [MonoidWithZeroHom.comp_apply, RingHom.coe_toMonoidWithZeroHom] at h1
        rw [h1]
        exact ordFrac_cast_aux
          ((chartRationalPullback (StackOver.ofAlgSpace M) MWhole νM T' p' hp'Et
            hp'Surj (j' z')).comp νM.fieldIso.toRingHom) haTv.symm (e x)
      calc (intrinsicValuation_existsUnique K X W (k + ((0 : ℕ) : ℤ)) (by
              rw [show k + ((0 : ℕ) : ℤ) + 1 = k + 1 from by ring]; exact hW) ν i.1
              (by simpa using hiD)).choose x
          = Ring.ordFrac (Wc.presheaf.stalk (aW v)) (ρ x) := by
            simpa only [Nat.cast_zero, add_zero] using hA
        _ = Ring.ordFrac (Wc.presheaf.stalk (aW v))
              (φWc (φWc.symm (ρ x))) := by
            rw [AlgEquiv.apply_symm_apply]
        _ = Ring.ordFrac (Wc.presheaf.stalk (aW v)) (φWc.symm (ρ x)) := hordφ _
        _ = Ring.ordFrac (V.presheaf.stalk v) (Fa' (ρ x)) := (hFaOrd _).symm
        _ = Ring.ordFrac (V.presheaf.stalk v) (Fb (σ' (e x))) := by rw [hc]
        _ = (Ring.ordFrac (T'.presheaf.stalk (aT v)) (σ' (e x))) ^ ε' :=
            hFbScale _
        _ = ((intrinsicValuation_existsUnique K (StackOver.ofAlgSpace M) MWhole k hMdim νM
              j.1 hjD).choose (e x)) ^ ε' := by rw [hσ'ord]
  let ψ : substackFunctionField νM.source νM.sourceWhole →+*
      substackFunctionField ν.source ν.sourceWhole :=
    ν.fieldIso.toRingHom.comp (e.symm.toRingHom.comp νM.fieldIso.symm.toRingHom)
  have hφtot : ∀ x : substackFunctionField (StackOver.ofAlgSpace M) MWhole,
      ((ν.fieldIso.symm.toRingHom.comp ψ).comp νM.fieldIso.toRingHom) x = e.symm x := by
    intro x
    simp [ψ]
  have hkeylemma : ∀ x : substackFunctionField (StackOver.ofAlgSpace M) MWhole,
      (intrinsicValuation_existsUnique K X W (k + (0 : ℕ)) (by
        simpa using hW) ν i.1 (by simpa using hiD)).choose
        (((ν.fieldIso.symm.toRingHom.comp ψ).comp νM.fieldIso.toRingHom) x) =
      ((intrinsicValuation_existsUnique K (StackOver.ofAlgSpace M) MWhole k hMdim νM
        j.1 hjD).choose x) ^ ε' := by
    intro x
    rw [hφtot]
    have hx := hkey (e.symm x)
    simpa only [Nat.cast_zero, add_zero, RingEquiv.apply_symm_apply] using hx
  refine ⟨ρ, ρ.comp e.symm.toRingHom, ε', hε'pos, ?_, ?_, ?_⟩
  · intro f
    have h := hρ f
    simpa only [hk1] using h
  · intro f
    have h2 := divisorialOrder_eq_of_valuation_pow (n := 0) K MWhole hMdim νM W
      (by simpa using hW) ν ψ i.1 (by simpa using hiD) j.1 hjD hkeylemma
      (Units.map e.toMonoidHom f)
    have hmap : Units.map
        (((ν.fieldIso.symm.toRingHom.comp ψ).comp νM.fieldIso.toRingHom).toMonoidHom)
        (Units.map e.toMonoidHom f) = f := by
      apply Units.ext
      show ((ν.fieldIso.symm.toRingHom.comp ψ).comp νM.fieldIso.toRingHom)
          (e (f : substackFunctionField X W)) = (f : substackFunctionField X W)
      rw [hφtot]
      exact RingEquiv.symm_apply_apply e _
    rw [hmap] at h2
    have h2' : divisorialOrder K X W k hW ν i.1 (by simpa [i.2.2] using i.2.1)
        (Additive.ofMul f) =
      (ε' : ℤ) * divisorialOrder K (StackOver.ofAlgSpace M) MWhole k hMdim νM j.1
        (by simpa [j.2.2] using j.2.1) (Additive.ofMul (Units.map e.toMonoidHom f)) := by
      simpa only [Nat.cast_zero, add_zero] using h2
    have h3 : (ρ.comp e.symm.toRingHom) (e (f : substackFunctionField X W)) =
        ρ (f : substackFunctionField X W) :=
      congrArg ρ (RingEquiv.symm_apply_apply e _)
    rw [h3, ← h2']
    have h := hρ f
    simpa only [hk1] using h
  · intro g
    exact congrArg ρ (RingEquiv.symm_apply_apply e _)

end HodgeAtoms.Stack
