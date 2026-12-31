module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.divisorial_order
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.selectedCoarseDenseAffineOpen
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.selectedCoarseDenseAffineOpen_properties
public import Mathlib.AlgebraicGeometry.OrderOfVanishing.Basic
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.instSubsingletonHom_CategoryObjLocallyDiscreteOppositeCatPre
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.intrinsic_valuation_chart_exists
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.intrinsic_valuation_exists_unique
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_local_dvr
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.child1
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.divisorial_order_finite_support_child2_separates.divisor_chart_generic_point_support
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.points_map_of_scheme
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_isClosed_range
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_embedding
import HodgeAtoms.Nodes.«def».chow.pointed_etale_chart_refinement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.cycle_basis_t0
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.chart_generic_map_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_rational_pullback
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_rational_pullback_generic_map
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_rational_pullback_represented_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.open_order.open_ordhom_pullback_order_dvr_flat_local
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datum.normal_etale_chart
import StacksFrontier.AlgebraicGeometry.Descent.Germs.EtaleStalkDimension
import Mathlib.RingTheory.OrderOfVanishing.Noetherian
import TauCeti.AlgebraicGeometry.Morphisms.StalkMap
import Hironaka.Scheme.Smooth.Origin
import StacksFrontier.AlgebraicGeometry.Artin.ContractionLimitEqualizerTorsion
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_local_dvr.chart_locally_of_finite_type

public section

open CategoryTheory Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans WithZero

namespace HodgeAtoms.Stack

universe u

/-- On an integral étale chart `U` of the normalization source with a point `u` over the
generic point of a divisor `D` (of dimension `m - 1`, where `W` has dimension `m`), the
divisorial order of a unit of the function field of `W` along `D` is Mathlib's scheme order
at `u` of its pullback to the function field of `U` along the generic-point pullback: the
ring homomorphism from the function field of `W` to that of `U` induced, through the
normalization `fieldIso` and the dominant morphism `Spec κ(U) ⟶ V` to the selected coarse
dense affine open `V` of the source, by pullback of regular germs. -/
theorem divisorialOrder_eq_schemeOrd_chart_compatible
    {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (W : IntegralClosedSubstack Y)
    (m : ℤ) (hm : 1 ≤ m)
    (hW : W.dimension = if 0 ≤ (m - 1) + 1 then (((m - 1) + 1).toNat : WithBot ℕ∞) else ⊥)
    (a : normalizationDatum Y W)
    (D : IntegralClosedSubstack a.source)
    (hD : D.dimension = if 0 ≤ m - 1 then ((m - 1).toNat : WithBot ℕ∞) else ⊥)
    (U : Scheme.{u}) [AlgebraicGeometry.IsIntegral U] [IsLocallyNoetherian U]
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
    ∃ ρ : substackFunctionField Y W →+* U.functionField,
      (letI : AlgebraicGeometry.IsIntegral (selectedCoarseDenseAffineOpen a.source a.sourceWhole).2.2.1 :=
        (selectedCoarseDenseAffineOpen_properties a.source a.sourceWhole).2.2
      ∃ e : Spec (.of U.functionField) ⟶
          (selectedCoarseDenseAffineOpen a.source a.sourceWhole).2.2.1,
        IsDominant e ∧
        ∀ s : Γ((selectedCoarseDenseAffineOpen a.source a.sourceWhole).2.2.1, ⊤),
          ρ (a.fieldIso.symm
              ((selectedCoarseDenseAffineOpen a.source a.sourceWhole).2.2.1.germToFunctionField ⊤ s)) =
            (Scheme.ΓSpecIso (.of U.functionField)).hom (e.appTop s)) ∧
      (∀ f : (substackFunctionField Y W)ˣ,
        divisorialOrder K Y W (m - 1) hW a D hD (Additive.ofMul f) =
          Scheme.ord (ρ (f : substackFunctionField Y W)) u) ∧
      (let AS := selectedCoarseDenseAffineOpen a.source a.sourceWhole
       letI : AlgebraicGeometry.IsIntegral AS.2.2.1 :=
         (selectedCoarseDenseAffineOpen_properties a.source a.sourceWhole).2.2
       let A := U.presheaf.stalk u
       ∃ (ρU : AS.2.2.1.functionField →+* FractionRing A)
         (pWU : StackInGroupoids.Hom (schemeStack U) a.sourceWhole.W.toStack)
         (eU : Spec (.of (FractionRing A)) ⟶ AS.2.2.1),
         IsDominant eU ∧
         Nonempty (Pseudofunctor.StrongTrans.Modification
           (pWU.vcomp (ClosedSubstack.inclusionOver a.source a.sourceWhole.W).left) p) ∧
         Nonempty (Pseudofunctor.StrongTrans.Modification
           ((HodgeAtoms.Stack.ofPresheafHom
             (yoneda.map (Spec.map (CommRingCat.ofHom
               (algebraMap A (FractionRing A))) ≫ U.fromSpecStalk u))).vcomp
                 (pWU.vcomp AS.2.1.left))
           (HodgeAtoms.Stack.ofPresheafHom (yoneda.map eU ≫ AS.2.2.2.1))) ∧
         (∀ r : Γ(AS.2.2.1, ⊤), ρU (AS.2.2.1.germToFunctionField ⊤ r) =
           (Scheme.ΓSpecIso (.of (FractionRing A))).hom (eU.appTop r)) ∧
         ρ = (FractionRing.algEquiv A U.functionField).toRingHom.comp
           (ρU.comp a.fieldIso.toRingHom)) := by
  classical
  -- Step A: a surjective étale chart instance for the intrinsic valuation, at a divisor point.
  obtain ⟨_v0, T, pT, hpT_et, hpT_surj, Z, j, hClosed, e, hCompat, w, hGenericW, _hv0⟩ :=
    intrinsicValuation_chart_exists K Y W (m - 1) hW a D hD
  have hformula := (intrinsicValuation_existsUnique K Y W (m - 1) hW a D hD).choose_spec.1
    T pT hpT_et hpT_surj Z j hClosed e hCompat w hGenericW
  have hIndex := integerDimensionIndex Y a.source W D (m - 1) hW hD
  obtain ⟨hDomT, hDVRT⟩ := chart_local_dvr K Y (m - 1).toNat W hIndex.2.1 a D hIndex.2.2
    T pT hpT_et hpT_surj Z j hClosed e hCompat w hGenericW
  haveI : IsDomain (T.presheaf.stalk (j w)) := hDomT
  haveI : IsDiscreteValuationRing (T.presheaf.stalk (j w)) := hDVRT
  -- Step B: `u` and `j w` have the same point in `|S|` (both generic in `D`).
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
  -- Step C: a common pointed étale refinement of the two charts.
  obtain ⟨V, aU, aT, v, r, haU, haT, hvU, hvT, hrU, hrT⟩ :=
    pointedEtaleChartRefinement p pT hp hpT_et u (j w) hptTS.symm
  haveI : Etale aU := haU
  haveI : Etale aT := haT
  subst hvU
  -- Step D: the stalk at `aU v` is a discrete valuation ring and `aU v` has coheight one.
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
  haveI : IsDiscreteValuationRing (U.presheaf.stalk (aU v)) :=
    IsDiscreteValuationRing.of_ringKrullDim_eq_one hdimU
  haveI : IsDomain (T.presheaf.stalk (aT v)) :=
    (congrArg (fun z : T => IsDomain (T.presheaf.stalk z)) hvT.symm).mp hDomT
  have hLocT : IsLocallyNoetherian T := by
    let fT : T ⟶ Spec (CommRingCat.of K) := a.source.str
      ((pT.app (.mk (op T))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩))
    have hfT : LocallyOfFiniteType fT :=
      chart_locallyOfFiniteType a.source a.sourceWhole.isFiniteType T pT hpT_et
    exact LocallyOfFiniteType.isLocallyNoetherian fT
  haveI : IsLocallyNoetherian T := hLocT
  have hNormalT : IsNormalScheme T := a.normal_etale_chart T pT hpT_et
  haveI : IsNormalScheme T := hNormalT
  haveI : IsIntegrallyClosed (T.presheaf.stalk (aT v)) :=
    hNormalT.isIntegrallyClosed_stalk (aT v)
  have hdimTv : ringKrullDim (T.presheaf.stalk (aT v)) = 1 :=
    (Stacks.AlgebraicGeometry.ringKrullDim_stalk_eq_of_etale aT v).symm.trans hdimV
  haveI : IsDiscreteValuationRing (T.presheaf.stalk (aT v)) :=
    IsDiscreteValuationRing.of_ringKrullDim_eq_one hdimTv
  haveI : IsLocallyNoetherian V := LocallyOfFiniteType.isLocallyNoetherian aU
  -- Step E: the generic-point pullback for the chart `U` at `aU v`.
  obtain ⟨ρU, pWU, eU, hDom_eU, hLiftU, hCoarseU, hρU⟩ :=
    chartPullback_genericMap_of_etaleChart Y W a U p hp (aU v)
  -- Step F: compare the two chart orders in the fraction field of the refinement stalk.
  haveI : IsLocalHom (aT.stalkMap v).hom :=
    AlgebraicGeometry.Scheme.Hom.isLocalHom_stalkMap_toAlgebra aT v
  haveI : IsLocalHom (aU.stalkMap v).hom :=
    AlgebraicGeometry.Scheme.Hom.isLocalHom_stalkMap_toAlgebra aU v
  have hEtTFlat : (aT.stalkMap v).hom.Flat := Flat.stalkMap aT v
  have hEtUFlat : (aU.stalkMap v).hom.Flat := Flat.stalkMap aU v
  have hEtTMax : (IsLocalRing.maximalIdeal (T.presheaf.stalk (aT v))).map (aT.stalkMap v).hom =
      IsLocalRing.maximalIdeal (V.presheaf.stalk v) :=
    AlgebraicGeometry.map_maximalIdeal_stalkMap_of_etale aT v
  have hEtUMax : (IsLocalRing.maximalIdeal (U.presheaf.stalk (aU v))).map (aU.stalkMap v).hom =
      IsLocalRing.maximalIdeal (V.presheaf.stalk v) :=
    AlgebraicGeometry.map_maximalIdeal_stalkMap_of_etale aU v
  obtain ⟨hAV_dom, hAV_dvr, FφT, hFT, hOrdT⟩ :=
    ordFrac_eq_of_flat_local_dvr (aT.stalkMap v).hom hEtTFlat hEtTMax
  obtain ⟨_, _, FφU, hFU, hOrdU⟩ :=
    ordFrac_eq_of_flat_local_dvr (aU.stalkMap v).hom hEtUFlat hEtUMax
  haveI : IsDomain (V.presheaf.stalk v) := hAV_dom
  haveI : IsDiscreteValuationRing (V.presheaf.stalk v) := hAV_dvr
  have hPullEq : FφT.comp (chartRationalPullback Y W a T pT hpT_et hpT_surj (aT v)) =
      FφU.comp ρU := by
    obtain ⟨ρ₁, pW₁, e₁, hDom₁, hLift₁, hCoarse₁, hρ₁⟩ :=
      chartRationalPullback_genericMap Y W a T pT hpT_et hpT_surj (aT v)
    have hEq₁ : chartRationalPullback Y W a T pT hpT_et hpT_surj (aT v) = ρ₁ :=
      (chartRationalPullback_existsUnique Y W a T pT hpT_et hpT_surj (aT v)).unique
        (chartRationalPullback_existsUnique Y W a T pT hpT_et hpT_surj (aT v)).choose_spec.1
        (chartRationalPullback_representedValue Y W a T pT hpT_et hpT_surj (aT v)
          ρ₁ pW₁ e₁ hDom₁ hLift₁ hCoarse₁ hρ₁)
    rw [hEq₁]
    let AS := selectedCoarseDenseAffineOpen a.source a.sourceWhole
    let : AlgebraicGeometry.IsIntegral AS.2.2.1 :=
      (selectedCoarseDenseAffineOpen_properties a.source a.sourceWhole).2.2
    let : Nonempty AS.2.2.1 :=
      (selectedCoarseDenseAffineOpen_properties a.source a.sourceWhole).2.1
    let : IsAffine AS.2.2.1 :=
      (selectedCoarseDenseAffineOpen_properties a.source a.sourceWhole).1
    let M : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.{u} := AS.1.left
    let π_S : StackInGroupoids.Hom a.sourceWhole.W.toStack (ofAlgSpace M) := AS.2.1.left
    let V_S : Scheme.{u} := AS.2.2.1
    let j_S : CategoryTheory.yoneda.obj V_S ⟶ M.obj := AS.2.2.2.1
    have hj_S : (@IsOpenImmersion).presheaf j_S := AS.2.2.2.2.2.2.2.2.2.1
    have : Mono j_S := by
      apply MorphismProperty.presheaf_mono_of_le (P := @IsOpenImmersion) _ hj_S
      intro _ _ g _
      exact inferInstance
    let algV : V.presheaf.stalk v ⟶ CommRingCat.of (FractionRing (V.presheaf.stalk v)) :=
      CommRingCat.ofHom (algebraMap (V.presheaf.stalk v) (FractionRing (V.presheaf.stalk v)))
    let alg₁ : T.presheaf.stalk (aT v) ⟶ CommRingCat.of (FractionRing (T.presheaf.stalk (aT v))) :=
      CommRingCat.ofHom (algebraMap (T.presheaf.stalk (aT v))
        (FractionRing (T.presheaf.stalk (aT v))))
    let alg₂ : U.presheaf.stalk (aU v) ⟶ CommRingCat.of (FractionRing (U.presheaf.stalk (aU v))) :=
      CommRingCat.ofHom (algebraMap (U.presheaf.stalk (aU v))
        (FractionRing (U.presheaf.stalk (aU v))))
    let fF₁ : CommRingCat.of (FractionRing (T.presheaf.stalk (aT v))) ⟶
        CommRingCat.of (FractionRing (V.presheaf.stalk v)) :=
      CommRingCat.ofHom FφT
    let fF₂ : CommRingCat.of (FractionRing (U.presheaf.stalk (aU v))) ⟶
        CommRingCat.of (FractionRing (V.presheaf.stalk v)) :=
      CommRingCat.ofHom FφU
    let T_V : Scheme.{u} := Spec (.of (FractionRing (V.presheaf.stalk v)))
    let η_V : T_V ⟶ V := Spec.map algV ≫ V.fromSpecStalk v
    let η₁ : Spec (.of (FractionRing (T.presheaf.stalk (aT v)))) ⟶ T :=
      Spec.map alg₁ ≫ T.fromSpecStalk (aT v)
    let η₂ : Spec (.of (FractionRing (U.presheaf.stalk (aU v)))) ⟶ U :=
      Spec.map alg₂ ≫ U.fromSpecStalk (aU v)
    have hη_compat₁ : Spec.map fF₁ ≫ η₁ = η_V ≫ aT := by
      have hcomm : alg₁ ≫ fF₁ = aT.stalkMap v ≫ algV :=
        CommRingCat.hom_ext (RingHom.ext hFT)
      calc Spec.map fF₁ ≫ η₁
          = (Spec.map fF₁ ≫ Spec.map alg₁) ≫ T.fromSpecStalk (aT v) := by
              simp [η₁, Category.assoc]
        _ = Spec.map (alg₁ ≫ fF₁) ≫ T.fromSpecStalk (aT v) := by
              rw [Spec.map_comp alg₁ fF₁]
        _ = Spec.map (aT.stalkMap v ≫ algV) ≫ T.fromSpecStalk (aT v) := by
              rw [hcomm]
        _ = Spec.map algV ≫ (Spec.map (aT.stalkMap v) ≫ T.fromSpecStalk (aT v)) := by
              rw [Spec.map_comp (aT.stalkMap v) algV, Category.assoc]
        _ = η_V ≫ aT := by
              have h := Scheme.SpecMap_stalkMap_fromSpecStalk (f := aT) (x := v)
              simp only [η_V, ← Category.assoc, h]
    have hη_compat₂ : Spec.map fF₂ ≫ η₂ = η_V ≫ aU := by
      have hcomm : alg₂ ≫ fF₂ = aU.stalkMap v ≫ algV :=
        CommRingCat.hom_ext (RingHom.ext hFU)
      calc Spec.map fF₂ ≫ η₂
          = (Spec.map fF₂ ≫ Spec.map alg₂) ≫ U.fromSpecStalk (aU v) := by
              simp [η₂, Category.assoc]
        _ = Spec.map (alg₂ ≫ fF₂) ≫ U.fromSpecStalk (aU v) := by
              rw [Spec.map_comp alg₂ fF₂]
        _ = Spec.map (aU.stalkMap v ≫ algV) ≫ U.fromSpecStalk (aU v) := by
              rw [hcomm]
        _ = Spec.map algV ≫ (Spec.map (aU.stalkMap v) ≫ U.fromSpecStalk (aU v)) := by
              rw [Spec.map_comp (aU.stalkMap v) algV, Category.assoc]
        _ = η_V ≫ aU := by
              have h := Scheme.SpecMap_stalkMap_fromSpecStalk (f := aU) (x := v)
              simp only [η_V, ← Category.assoc, h]
    have he_eq : Spec.map fF₁ ≫ e₁ = Spec.map fF₂ ≫ eU := by
      apply yoneda.map_injective
      apply (cancel_mono j_S).mp
      apply yonedaEquiv.injective
      rw [yonedaEquiv_comp, yonedaEquiv_comp, yonedaEquiv_yoneda_map, yonedaEquiv_yoneda_map]
      obtain ⟨μC₁⟩ := hCoarse₁
      obtain ⟨μC₂⟩ := hCoarseU
      obtain ⟨μL₁⟩ := hLift₁
      obtain ⟨μL₂⟩ := hLiftU
      obtain ⟨μr₁⟩ := hrT
      obtain ⟨μr₂⟩ := hrU
      let w₁ : (schemeStack (Spec (.of (FractionRing (T.presheaf.stalk (aT v)))))).toSchPseudofunctor.obj ⟨op T_V⟩ :=
        ⟨⟨Spec.map fF₁⟩⟩
      let w₂ : (schemeStack (Spec (.of (FractionRing (U.presheaf.stalk (aU v)))))).toSchPseudofunctor.obj ⟨op T_V⟩ :=
        ⟨⟨Spec.map fF₂⟩⟩
      have hC1 : pt M.obj ((π_S.app ⟨op T_V⟩).toFunctor.obj
            ((pW₁.app ⟨op T_V⟩).toFunctor.obj ⟨⟨Spec.map fF₁ ≫ η₁⟩⟩)) =
          j_S.app (op T_V) (Spec.map fF₁ ≫ e₁) :=
        hom_eq M.obj ((μC₁.app ⟨op T_V⟩).toNatTrans.app w₁)
      have hC2 : pt M.obj ((π_S.app ⟨op T_V⟩).toFunctor.obj
            ((pWU.app ⟨op T_V⟩).toFunctor.obj ⟨⟨Spec.map fF₂ ≫ η₂⟩⟩)) =
          j_S.app (op T_V) (Spec.map fF₂ ≫ eU) :=
        hom_eq M.obj ((μC₂.app ⟨op T_V⟩).toNatTrans.app w₂)
      rw [← hC1, ← hC2]
      have hpt1 : (pW₁.app ⟨op T_V⟩).toFunctor.obj ⟨⟨Spec.map fF₁ ≫ η₁⟩⟩ =
          (pW₁.app ⟨op T_V⟩).toFunctor.obj ⟨⟨η_V ≫ aT⟩⟩ := by rw [hη_compat₁]
      have hpt2 : (pWU.app ⟨op T_V⟩).toFunctor.obj ⟨⟨Spec.map fF₂ ≫ η₂⟩⟩ =
          (pWU.app ⟨op T_V⟩).toFunctor.obj ⟨⟨η_V ≫ aU⟩⟩ := by rw [hη_compat₂]
      rw [hpt1, hpt2]
      let obj₁ := (pW₁.app ⟨op T_V⟩).toFunctor.obj ⟨⟨η_V ≫ aT⟩⟩
      let obj₂ := (pWU.app ⟨op T_V⟩).toFunctor.obj ⟨⟨η_V ≫ aU⟩⟩
      let ιS := (ClosedSubstack.inclusionOver a.source a.sourceWhole.W).left
      let fL1 : (ιS.app ⟨op T_V⟩).toFunctor.obj obj₁ ⟶
          (pT.app ⟨op T_V⟩).toFunctor.obj ⟨⟨η_V ≫ aT⟩⟩ :=
        (μL₁.app ⟨op T_V⟩).toNatTrans.app ⟨⟨η_V ≫ aT⟩⟩
      let fL2 : (ιS.app ⟨op T_V⟩).toFunctor.obj obj₂ ⟶
          (p.app ⟨op T_V⟩).toFunctor.obj ⟨⟨η_V ≫ aU⟩⟩ :=
        (μL₂.app ⟨op T_V⟩).toNatTrans.app ⟨⟨η_V ≫ aU⟩⟩
      let fr1 : (r.app ⟨op T_V⟩).toFunctor.obj ⟨⟨η_V⟩⟩ ⟶
          (pT.app ⟨op T_V⟩).toFunctor.obj ⟨⟨η_V ≫ aT⟩⟩ :=
        (μr₁.app ⟨op T_V⟩).toNatTrans.app ⟨⟨η_V⟩⟩
      let fr2 : (r.app ⟨op T_V⟩).toFunctor.obj ⟨⟨η_V⟩⟩ ⟶
          (p.app ⟨op T_V⟩).toFunctor.obj ⟨⟨η_V ≫ aU⟩⟩ :=
        (μr₂.app ⟨op T_V⟩).toNatTrans.app ⟨⟨η_V⟩⟩
      have hIso_fr1 : IsIso fr1 := (a.source.X.isGroupoid T_V).all_isIso fr1
      have hIso_fL2 : IsIso fL2 := (a.source.X.isGroupoid T_V).all_isIso fL2
      let fS : (ιS.app ⟨op T_V⟩).toFunctor.obj obj₁ ⟶ (ιS.app ⟨op T_V⟩).toFunctor.obj obj₂ :=
        fL1 ≫ @inv _ _ _ _ fr1 hIso_fr1 ≫ fr2 ≫ @inv _ _ _ _ fL2 hIso_fL2
      let fW : obj₁ ⟶ obj₂ := ObjectProperty.homMk fS
      exact hom_eq M.obj ((π_S.app ⟨op T_V⟩).toFunctor.map fW)
    have : IsFractionRing Γ(V_S, ⊤) V_S.functionField :=
      functionField_isFractionRing_of_isAffineOpen V_S ⊤ (isAffineOpen_top V_S)
    refine IsLocalization.ringHom_ext (nonZeroDivisors Γ(V_S, ⊤)) (RingHom.ext fun r => ?_)
    change FφT (ρ₁ (V_S.germToFunctionField ⊤ r)) = FφU (ρU (V_S.germToFunctionField ⊤ r))
    rw [hρ₁ r, hρU r]
    have hΓ : ∀ {R S : Type u} [CommRing R] [CommRing S] (g : R →+* S)
        (e : Spec (.of R) ⟶ V_S),
        g ((Scheme.ΓSpecIso (.of R)).hom (e.appTop r)) =
          (Scheme.ΓSpecIso (.of S)).hom ((Spec.map (CommRingCat.ofHom g) ≫ e).appTop r) := by
      intro R S _ _ g e
      have hnat := congrArg (fun m => m (e.appTop r))
        (congrArg CommRingCat.Hom.hom (Scheme.ΓSpecIso_naturality (CommRingCat.ofHom g)))
      rw [Scheme.Hom.comp_appTop]
      exact hnat.symm
    rw [hΓ FφT e₁, hΓ FφU eU]
    exact congrArg (fun m : T_V ⟶ V_S => (Scheme.ΓSpecIso _).hom (m.appTop r)) he_eq
  have hcmp : ∀ g : substackFunctionField a.source a.sourceWhole,
      Ring.ordFrac (T.presheaf.stalk (j w))
          (chartRationalPullback Y W a T pT hpT_et hpT_surj (j w) g) =
        Ring.ordFrac (U.presheaf.stalk (aU v)) (ρU g) := by
    intro g
    calc Ring.ordFrac (T.presheaf.stalk (j w))
            (chartRationalPullback Y W a T pT hpT_et hpT_surj (j w) g)
        = Ring.ordFrac (T.presheaf.stalk (aT v))
            (chartRationalPullback Y W a T pT hpT_et hpT_surj (aT v) g) := by
          have hbridge : ∀ (y : T), y = j w →
              ∀ (hn : IsNoetherianRing (T.presheaf.stalk y))
                (hk : Ring.KrullDimLE 1 (T.presheaf.stalk y)),
                @Ring.ordFrac (T.presheaf.stalk y) _ hn hk _ _ _ _ _
                    (chartRationalPullback Y W a T pT hpT_et hpT_surj y g) =
                  Ring.ordFrac (T.presheaf.stalk (j w))
                    (chartRationalPullback Y W a T pT hpT_et hpT_surj (j w) g) := by
            intro y hy hn hk
            subst hy
            rfl
          exact (hbridge (aT v) hvT _ _).symm
      _ = Ring.ordFrac (V.presheaf.stalk v)
            (FφT (chartRationalPullback Y W a T pT hpT_et hpT_surj (aT v) g)) :=
          (hOrdT _).symm
      _ = Ring.ordFrac (V.presheaf.stalk v) (FφU (ρU g)) :=
          congrArg (Ring.ordFrac (V.presheaf.stalk v)) (RingHom.congr_fun hPullEq g)
      _ = Ring.ordFrac (U.presheaf.stalk (aU v)) (ρU g) := hOrdU _
  -- Step G: assemble `ρ` and `e`, and prove the order identity.
  letI : AlgebraicGeometry.IsIntegral (selectedCoarseDenseAffineOpen a.source a.sourceWhole).2.2.1 :=
    (selectedCoarseDenseAffineOpen_properties a.source a.sourceWhole).2.2
  haveI : IsFractionRing (U.presheaf.stalk (aU v)) U.functionField := inferInstance
  let φ : FractionRing (U.presheaf.stalk (aU v)) ≃ₐ[U.presheaf.stalk (aU v)] U.functionField :=
    FractionRing.algEquiv (U.presheaf.stalk (aU v)) U.functionField
  have hφ : ∀ a0 : U.presheaf.stalk (aU v),
      φ (algebraMap (U.presheaf.stalk (aU v)) (FractionRing (U.presheaf.stalk (aU v))) a0) =
        algebraMap (U.presheaf.stalk (aU v)) U.functionField a0 :=
    fun a0 => φ.commutes a0
  have hordφ : ∀ x : FractionRing (U.presheaf.stalk (aU v)),
      Ring.ordFrac (U.presheaf.stalk (aU v)) (φ x) =
        Ring.ordFrac (U.presheaf.stalk (aU v)) x := by
    intro x
    obtain ⟨a0, b, hb, rfl⟩ := IsFractionRing.div_surjective (U.presheaf.stalk (aU v)) x
    simp only [map_div₀, hφ, Ring.ordFrac_eq_ord]
  let ρS : (selectedCoarseDenseAffineOpen a.source a.sourceWhole).2.2.1.functionField →+*
      U.functionField :=
    φ.toRingHom.comp ρU
  let eκ : Spec (.of U.functionField) ⟶
      (selectedCoarseDenseAffineOpen a.source a.sourceWhole).2.2.1 :=
    Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ eU
  have heκ : ∀ r : Γ((selectedCoarseDenseAffineOpen a.source a.sourceWhole).2.2.1, ⊤),
      (Scheme.ΓSpecIso (.of U.functionField)).hom (eκ.appTop r) =
        φ (ρU ((selectedCoarseDenseAffineOpen a.source a.sourceWhole).2.2.1.germToFunctionField
          ⊤ r)) := by
    intro r
    have hs : eU.appTop r =
        (Scheme.ΓSpecIso (.of (FractionRing (U.presheaf.stalk (aU v))))).inv
          (ρU ((selectedCoarseDenseAffineOpen a.source a.sourceWhole).2.2.1.germToFunctionField
            ⊤ r)) := by
      have h := congrArg (⇑(Scheme.ΓSpecIso (.of (FractionRing (U.presheaf.stalk (aU v))))).inv)
        (hρU r)
      simpa using h.symm
    calc (Scheme.ΓSpecIso (.of U.functionField)).hom (eκ.appTop r)
        = (Scheme.ΓSpecIso (.of U.functionField)).hom
            ((Spec.map (CommRingCat.ofHom φ.toRingHom)).appTop (eU.appTop r)) := rfl
      _ = φ (ρU ((selectedCoarseDenseAffineOpen a.source a.sourceWhole).2.2.1.germToFunctionField
            ⊤ r)) := by
          have h2 := Stacks.AlgebraicGeometry.Scheme.appTop_specMap_ΓSpecIso_inv_apply
            (CommRingCat.ofHom φ.toRingHom)
            (ρU ((selectedCoarseDenseAffineOpen a.source a.sourceWhole).2.2.1.germToFunctionField
              ⊤ r))
          rw [hs, h2]
          exact CategoryTheory.Iso.hom_inv_id_apply _ _
  have hDomκ : IsDominant eκ := by
    haveI : IsIso (CommRingCat.ofHom φ.toRingHom) := by
      rw [CategoryTheory.ConcreteCategory.isIso_iff_bijective]
      exact φ.bijective
    haveI : IsDominant eU := hDom_eU
    infer_instance
  refine ⟨ρS.comp a.fieldIso.toRingHom, ⟨eκ, hDomκ, ?_⟩, ?_, ?_⟩
  · intro s
    have h1 : (ρS.comp a.fieldIso.toRingHom)
        (a.fieldIso.symm
          ((selectedCoarseDenseAffineOpen a.source a.sourceWhole).2.2.1.germToFunctionField
            ⊤ s)) =
        φ (ρU ((selectedCoarseDenseAffineOpen a.source a.sourceWhole).2.2.1.germToFunctionField
          ⊤ s)) := by
      change φ (ρU (a.fieldIso (a.fieldIso.symm
        ((selectedCoarseDenseAffineOpen a.source a.sourceWhole).2.2.1.germToFunctionField
          ⊤ s)))) = _
      exact congrArg (fun y => φ (ρU y)) (RingEquiv.apply_symm_apply a.fieldIso _)
    rw [h1]
    exact (heκ s).symm
  · intro f
    have hfκ : (ρS.comp a.fieldIso.toRingHom) (f : substackFunctionField Y W) ≠ 0 := by
      have h := Units.ne_zero
        (Units.map (ρS.comp a.fieldIso.toRingHom).toMonoidHom f)
      simpa using h
    have hUnitsEq : Units.map
          (intrinsicValuation_existsUnique K Y W (m - 1) hW a D hD).choose.toMonoidHom f =
        Units.map (U.ordHom (aU v) hcohu).toMonoidHom
          (Units.map (ρS.comp a.fieldIso.toRingHom).toMonoidHom f) := by
      apply Units.ext
      show (intrinsicValuation_existsUnique K Y W (m - 1) hW a D hD).choose
            (f : substackFunctionField Y W) =
          U.ordHom (aU v) hcohu ((ρS.comp a.fieldIso.toRingHom) (f : substackFunctionField Y W))
      have hL : (intrinsicValuation_existsUnique K Y W (m - 1) hW a D hD).choose
            (f : substackFunctionField Y W) =
          Ring.ordFrac (T.presheaf.stalk (j w))
            (chartRationalPullback Y W a T pT hpT_et hpT_surj (j w)
              (a.fieldIso (f : substackFunctionField Y W))) := by
        have h := DFunLike.congr_fun hformula (f : substackFunctionField Y W)
        exact h
      rw [hL, hcmp (a.fieldIso (f : substackFunctionField Y W))]
      have hordDef : ∀ x : U.functionField,
          AlgebraicGeometry.Scheme.ordHom (aU v) hcohu x =
            Ring.ordFrac (U.presheaf.stalk (aU v)) x :=
        fun x => rfl
      rw [hordDef]
      show Ring.ordFrac (U.presheaf.stalk (aU v))
          (ρU (a.fieldIso (f : substackFunctionField Y W))) =
        Ring.ordFrac (U.presheaf.stalk (aU v))
          (φ (ρU (a.fieldIso (f : substackFunctionField Y W))))
      exact (hordφ _).symm
    have hDiv : divisorialOrder K Y W (m - 1) hW a D hD (Additive.ofMul f) =
        (WithZero.unitsWithZeroEquiv
          (Units.map
            (intrinsicValuation_existsUnique K Y W (m - 1) hW a D hD).choose.toMonoidHom
            f)).toAdd :=
      rfl
    rw [hDiv, Scheme.ord_eq_unzero_ordHom hcohu hfκ]
    exact congrArg
      (fun a0 : (WithZero (Multiplicative ℤ))ˣ => (WithZero.unitsWithZeroEquiv a0).toAdd)
      hUnitsEq

  · exact ⟨ρU, pWU, eU, hDom_eU, hLiftU, hCoarseU, hρU, rfl⟩

private lemma coarse_mod_precomp
    {M_c : AlgSpace.{u}} {W_st : StackInGroupoids.{u}}
    {S₁ S₂ U V : Scheme.{u}}
    (π_c : StackInGroupoids.Hom W_st (ofAlgSpace M_c))
    (j_c : CategoryTheory.yoneda.obj V ⟶ M_c.obj)
    (pW : StackInGroupoids.Hom (schemeStack U) W_st)
    (α : S₁ ⟶ S₂) (β : S₂ ⟶ U) (γ : S₁ ⟶ U) (e : S₂ ⟶ V)
    (hγ : α ≫ β = γ)
    (hMod : Nonempty (Pseudofunctor.StrongTrans.Modification
      ((HodgeAtoms.Stack.ofPresheafHom (CategoryTheory.yoneda.map β)).vcomp (pW.vcomp π_c))
      (HodgeAtoms.Stack.ofPresheafHom (CategoryTheory.yoneda.map e ≫ j_c)))) :
    Nonempty (Pseudofunctor.StrongTrans.Modification
      ((HodgeAtoms.Stack.ofPresheafHom (CategoryTheory.yoneda.map γ)).vcomp (pW.vcomp π_c))
      (HodgeAtoms.Stack.ofPresheafHom (CategoryTheory.yoneda.map (α ≫ e) ≫ j_c))) := by
  obtain ⟨μ⟩ := hMod
  have discSub : ∀ (S : Scheme.{u})
      (x y : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} M_c.obj).obj ⟨op S⟩)
      (f₁ f₂ : x ⟶ y), f₁ = f₂ := fun _ x y f₁ f₂ =>
    (HodgeAtoms.Stack.instSubsingletonHomαCategoryObjLocallyDiscreteOppositeCatPresheafPseudofunctorMkOp
      M_c.obj x y).elim f₁ f₂
  refine ⟨{
    app := fun ⟨op T⟩ =>
      NatTrans.toCatHom₂
        { app := fun w => homOfEq M_c.obj (T := T) (by
            rcases w with ⟨⟨g⟩⟩
            have hEq := hom_eq M_c.obj ((μ.app ⟨op T⟩).toNatTrans.app ⟨⟨g ≫ α⟩⟩)
            have hg : (g ≫ α) ≫ β = g ≫ γ := by rw [Category.assoc, hγ]
            have he : (g ≫ α) ≫ e = g ≫ (α ≫ e) := Category.assoc g α e
            change pt M_c.obj ((π_c.app ⟨op T⟩).toFunctor.obj
                ((pW.app ⟨op T⟩).toFunctor.obj ⟨⟨g ≫ γ⟩⟩)) =
              j_c.app (op T) (g ≫ (α ≫ e))
            rw [← hg, ← he]
            exact hEq)
          naturality := fun {_ _} _ => discSub _ _ _ _ _ }
    naturality := fun {x y} _ => by
      rcases x with ⟨⟨T₁⟩⟩; rcases y with ⟨⟨T₂⟩⟩
      ext w
      exact discSub _ _ _ _ _ }⟩

/-- The divisorial order is the scheme order on a suitable étale chart, along a chart-compatible
generic-point pullback `ρ : κ(W) →+* κ(U)` witnessed by a lift of `p` to `a.sourceWhole.W` and
a dominant morphism `Spec κ(U) ⟶ V_S` compatible with the coarse moduli map at the generic point
of `U`. -/
@[blueprint "divisorial_order_eq_scheme_ord_chart"]
theorem divisorialOrder_eq_schemeOrd_chart
    {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K)))
    (W : IntegralClosedSubstack Y)
    (m : ℤ) (hm : 1 ≤ m)
    (hW : W.dimension = if 0 ≤ (m - 1) + 1 then (((m - 1) + 1).toNat : WithBot ℕ∞) else ⊥)
    (a : normalizationDatum Y W)
    (D : IntegralClosedSubstack a.source)
    (hD : D.dimension = if 0 ≤ m - 1 then ((m - 1).toNat : WithBot ℕ∞) else ⊥)
    (U : Scheme.{u}) [AlgebraicGeometry.IsIntegral U] [IsLocallyNoetherian U]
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
    ∃ ρ : substackFunctionField Y W →+* U.functionField,
      (letI : AlgebraicGeometry.IsIntegral (selectedCoarseDenseAffineOpen a.source a.sourceWhole).2.2.1 :=
        (selectedCoarseDenseAffineOpen_properties a.source a.sourceWhole).2.2
      ∃ (pW : StackInGroupoids.Hom (schemeStack U) a.sourceWhole.W.toStack)
        (e : Spec U.functionField ⟶
          (selectedCoarseDenseAffineOpen a.source a.sourceWhole).2.2.1),
        IsDominant e ∧
        Nonempty (Pseudofunctor.StrongTrans.Modification
          (pW.vcomp (ClosedSubstack.inclusionOver a.source a.sourceWhole.W).left) p) ∧
        Nonempty (Pseudofunctor.StrongTrans.Modification
          ((HodgeAtoms.Stack.ofPresheafHom
            (yoneda.map (U.fromSpecStalk (genericPoint U)))).vcomp
            (pW.vcomp (selectedCoarseDenseAffineOpen a.source a.sourceWhole).2.1.left))
          (HodgeAtoms.Stack.ofPresheafHom
            (yoneda.map e ≫ (selectedCoarseDenseAffineOpen a.source a.sourceWhole).2.2.2.1))) ∧
        ∀ s : Γ((selectedCoarseDenseAffineOpen a.source a.sourceWhole).2.2.1, ⊤),
          ρ (a.fieldIso.symm
              ((selectedCoarseDenseAffineOpen a.source a.sourceWhole).2.2.1.germToFunctionField ⊤ s)) =
            (Scheme.ΓSpecIso U.functionField).hom (e.appTop s)) ∧
      ∀ f : (substackFunctionField Y W)ˣ,
        divisorialOrder K Y W (m - 1) hW a D hD (Additive.ofMul f) =
          Scheme.ord (ρ (f : substackFunctionField Y W)) u := by
  obtain ⟨ρ, _, hord, ⟨ρU, pWU, eU, hDom_eU, hLiftU, hCoarseU, hρU, hρ_eq⟩⟩ :=
    divisorialOrder_eq_schemeOrd_chart_compatible Y W m hm hW a D hD U p hp u hu
  have : AlgebraicGeometry.IsIntegral (selectedCoarseDenseAffineOpen a.source a.sourceWhole).2.2.1 :=
    (selectedCoarseDenseAffineOpen_properties a.source a.sourceWhole).2.2
  have : IsFractionRing (U.presheaf.stalk u) U.functionField := inferInstance
  let φ : FractionRing (U.presheaf.stalk u) ≃ₐ[U.presheaf.stalk u] U.functionField :=
    FractionRing.algEquiv (U.presheaf.stalk u) U.functionField
  let φHom : CommRingCat.of (FractionRing (U.presheaf.stalk u)) ⟶ U.functionField :=
    CommRingCat.ofHom φ.toRingHom
  let eκ : Spec U.functionField ⟶
      (selectedCoarseDenseAffineOpen a.source a.sourceWhole).2.2.1 :=
    Spec.map φHom ≫ eU
  have hDomκ : IsDominant eκ := by
    have : IsIso φHom := by
      rw [CategoryTheory.ConcreteCategory.isIso_iff_bijective]
      exact φ.bijective
    have : IsDominant eU := hDom_eU
    infer_instance
  have hGenEq : Spec.map φHom ≫
      (Spec.map (CommRingCat.ofHom (algebraMap (U.presheaf.stalk u)
          (FractionRing (U.presheaf.stalk u)))) ≫ U.fromSpecStalk u) =
      U.fromSpecStalk (genericPoint U) := by
    rw [← Category.assoc, ← Spec.map_comp]
    have hspec : CommRingCat.ofHom (algebraMap (U.presheaf.stalk u)
          (FractionRing (U.presheaf.stalk u))) ≫ φHom =
        U.presheaf.stalkSpecializes ((genericPoint_spec U).specializes (Set.mem_univ u)) := by
      ext a0
      exact φ.commutes a0
    rw [hspec]
    exact Scheme.SpecMap_stalkSpecializes_fromSpecStalk
      ((genericPoint_spec U).specializes (Set.mem_univ u))
  have hCoarseκ := coarse_mod_precomp
    (selectedCoarseDenseAffineOpen a.source a.sourceWhole).2.1.left
    (selectedCoarseDenseAffineOpen a.source a.sourceWhole).2.2.2.1
    pWU (Spec.map φHom)
    (Spec.map (CommRingCat.ofHom (algebraMap (U.presheaf.stalk u)
      (FractionRing (U.presheaf.stalk u)))) ≫ U.fromSpecStalk u)
    (U.fromSpecStalk (genericPoint U)) eU hGenEq hCoarseU
  refine ⟨ρ, ⟨pWU, eκ, hDomκ, hLiftU, hCoarseκ, ?_⟩, hord⟩
  intro s
  have hs : eU.appTop s =
      (Scheme.ΓSpecIso (.of (FractionRing (U.presheaf.stalk u)))).inv
        (ρU ((selectedCoarseDenseAffineOpen a.source a.sourceWhole).2.2.1.germToFunctionField
          ⊤ s)) := by
    have h := congrArg (⇑(Scheme.ΓSpecIso (.of (FractionRing (U.presheaf.stalk u)))).inv) (hρU s)
    simpa using h.symm
  have h1 : ρ (a.fieldIso.symm
      ((selectedCoarseDenseAffineOpen a.source a.sourceWhole).2.2.1.germToFunctionField ⊤ s)) =
      φ (ρU ((selectedCoarseDenseAffineOpen a.source a.sourceWhole).2.2.1.germToFunctionField
        ⊤ s)) := by
    rw [hρ_eq]
    change φ (ρU (a.fieldIso (a.fieldIso.symm
      ((selectedCoarseDenseAffineOpen a.source a.sourceWhole).2.2.1.germToFunctionField
        ⊤ s)))) = _
    exact congrArg (fun y => φ (ρU y)) (RingEquiv.apply_symm_apply a.fieldIso _)
  rw [h1]
  have h2 := Stacks.AlgebraicGeometry.Scheme.appTop_specMap_ΓSpecIso_inv_apply
    φHom
    (ρU ((selectedCoarseDenseAffineOpen a.source a.sourceWhole).2.2.1.germToFunctionField ⊤ s))
  change _ = (Scheme.ΓSpecIso U.functionField).hom ((Spec.map φHom).appTop (eU.appTop s))
  rw [hs, h2]
  exact (CategoryTheory.Iso.inv_hom_id_apply (Scheme.ΓSpecIso U.functionField) _).symm

end HodgeAtoms.Stack
