module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.stack_function_field_pullback
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.dm_stack_principal_divisor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.RingTheory.DiscreteValuationRing.Basic

import Hironaka.Scheme.Smooth.Origin
import HodgeAtoms.Nodes.«def».chow.pointed_etale_chart_refinement
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofScheme_precomp
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.divisorial_order_eq_scheme_ord_chart
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.etale_quotient_chart.representable_of_fiberwise_equiv
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_embedding
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map_isClosed_range
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.points_map_of_scheme
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_local_dvr.chart_locally_of_finite_type
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_rational_pullback.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.divisorial_order_finite_support_child2_separates.divisor_chart_generic_point_support
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.intrinsic_valuation_chart_exists
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datum.normal_etale_chart
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_section_cancellation_public.isRepresentableEtale_of_presheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.cycle_basis_t0
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.fiber_cycle_nonzero_order
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.normalized_divisor_component_vertical_dvr_scaling
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.open_order.open_ordhom_pullback_order_dvr_flat_local
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_principal_divisor.coarse_correspondence_equiv_coarse_normal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_principal_divisor.coarse_correspondence_equiv_whole_normal_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_principal_divisor.coarse_local_identity.coarse_normalization_chart_field_naturality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_map_of_scheme_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_of_scheme_eq_of_modification
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import Mathlib.AlgebraicGeometry.PullbackCarrier
import StacksFrontier.AlgebraicGeometry.Descent.Germs.EtaleStalkDimension
import TauCeti.AlgebraicGeometry.Morphisms.StalkMap
import TauCeti.AlgebraicGeometry.Stack.Yoneda
import TauCeti.RingTheory.OrderOfVanishing

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- At any DVR point `x` of an étale chart `πAU` of `ν.source` over a DVR point `u0` of an étale
chart `U0` of the coarse space `M` (mapping to the generic point of `D`), the stalk map of
`cA : πAU ⟶ U0` has ramification index `eRam`, so the image of a uniformizer `ϖ` of `𝒪_{U0, u0}`
generates `(t ^ eRam)` for any uniformizer `t` of `𝒪_{πAU, x}`. -/
@[blueprint "HodgeAtoms.Stack.chart_stalk_ramification_index"]
theorem chart_stalk_ramification_index {K : Type u} [Field K]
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
    (MWhole : IntegralClosedSubstack (StackOver.ofAlgSpace M))
    (hMtop : MWhole.W.objects.prop = ⊤)
    (hMdim : MWhole.dimension =
      if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (νM : normalizationDatum (StackOver.ofAlgSpace M) MWhole)
    (e : substackFunctionField X W ≃+*
      substackFunctionField (StackOver.ofAlgSpace M) MWhole)
    (he : ∃ π₀ : StackOver.Hom ν.source (MWhole.W.toStackOver (StackOver.ofAlgSpace M)),
      Nonempty (Pseudofunctor.StrongTrans.Modification
        (π₀.left.vcomp (ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M) MWhole.W).left)
        π.left) ∧
      StackFunctionFieldPullback (StackOver.ofAlgSpace M) ν.source MWhole ν.sourceWhole π₀
        (ν.fieldIso.toRingHom.comp e.symm.toRingHom))
    (i : {D : IntegralClosedSubstack ν.source //
      D.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k})
    (j : {D : IntegralClosedSubstack νM.source //
      D.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k})
    (eRam : ℕ) (heRamPos : 0 < eRam)
    (hOrdEq : ∀ g : (substackFunctionField X W)ˣ,
      divisorialOrder K X W k hW ν i.1 (by simpa [i.2.2] using i.2.1) (Additive.ofMul g) =
        (eRam : ℤ) * divisorialOrder K (StackOver.ofAlgSpace M) MWhole k hMdim νM j.1
          (by simpa [j.2.2] using j.2.1) (Additive.ofMul (Units.map e.toMonoidHom g)))
    (π₀ : StackOver.Hom ν.source (MWhole.W.toStackOver (StackOver.ofAlgSpace M)))
    (Wc : Scheme.{u}) [IsIntegral Wc] [IsLocallyNoetherian Wc]
    (q : StackInGroupoids.Hom (schemeStack Wc) ν.source.X)
    (q' : StackInGroupoids.Hom (schemeStack Wc) νM.source.X)
    (w : Wc) (hEtq : IsRepresentableWith (HoldsViaSome @Etale) q)
    (hπ₀mod : Nonempty (Pseudofunctor.StrongTrans.Modification
      (π₀.left.vcomp (ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M) MWhole.W).left)
      π.left))
    (huD : ∃ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) i.1.W.toStack) (x : T),
      @IsGenericPoint (dmFiniteTypeProperStacks.points i.1.W.toStack)
        (dmFiniteTypeProperStacks.pointsTopology i.1.W.toStack)
        (dmFiniteTypeProperStacks.pointOfScheme i.1.W.toStack T t x) Set.univ ∧
      dmFiniteTypeProperStacks.pointOfScheme ν.source.X Wc q w =
        dmFiniteTypeProperStacks.pointOfScheme ν.source.X T
          (Pseudofunctor.StrongTrans.vcomp t
            (show StackInGroupoids.Hom i.1.W.toStack ν.source.X from
              (ClosedSubstack.inclusionOver ν.source i.1.W).left)) x)
    (huD' : ∃ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) j.1.W.toStack) (x : T),
      @IsGenericPoint (dmFiniteTypeProperStacks.points j.1.W.toStack)
        (dmFiniteTypeProperStacks.pointsTopology j.1.W.toStack)
        (dmFiniteTypeProperStacks.pointOfScheme j.1.W.toStack T t x) Set.univ ∧
      dmFiniteTypeProperStacks.pointOfScheme νM.source.X Wc q' w =
        dmFiniteTypeProperStacks.pointOfScheme νM.source.X T
          (Pseudofunctor.StrongTrans.vcomp t
            (show StackInGroupoids.Hom j.1.W.toStack νM.source.X from
              (ClosedSubstack.inclusionOver νM.source j.1.W).left)) x)
    (hoverM : Nonempty (((show (schemeStack Wc).toSchPseudofunctor ⟶
        MWhole.W.toStack.toSchPseudofunctor from (q.vcomp π₀.left)) ≫
        (show MWhole.W.toStack.toSchPseudofunctor ⟶
          (StackOver.ofAlgSpace M).X.toSchPseudofunctor from
          (ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M) MWhole.W).left)) ≅
      ((show (schemeStack Wc).toSchPseudofunctor ⟶
        MWhole.W.toStack.toSchPseudofunctor from (q'.vcomp νM.nu.left)) ≫
        (show MWhole.W.toStack.toSchPseudofunctor ⟶
          (StackOver.ofAlgSpace M).X.toSchPseudofunctor from
          (ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M) MWhole.W).left))))
    (U0 : Scheme.{u}) [IsLocallyNoetherian U0]
    (m0 : AlgSpace.ofScheme.obj U0 ⟶ M.left)
    (hm0et : MorphismProperty.presheaf @Etale m0.hom)
    (u0 : U0) [IsDomain (U0.presheaf.stalk u0)] [IsDiscreteValuationRing (U0.presheaf.stalk u0)]
    (hm0u0 : StackPoints.ofScheme
      (show StackInGroupoids.Hom (schemeStack U0) (StackOver.ofAlgSpace M).X from
        ofPresheafHom m0.hom) u0 =
      stackPointsMap π.left (StackPoints.ofScheme q w))
    (πAU : Scheme.{u}) [IsLocallyNoetherian πAU]
    (bAgC : StackInGroupoids.Hom (schemeStack πAU) ν.source.X)
    (hbAgC_et : IsRepresentableWith (HoldsViaSome @Etale) bAgC)
    (cA : πAU ⟶ U0)
    (hcA_compat : bAgC.vcomp π.left = (HodgeAtoms.schemeStackMap cA).vcomp (ofPresheafHom m0.hom))
    (x : πAU) (hx : cA x = u0)
    (hx_ηD : StackPoints.ofScheme bAgC x = StackPoints.ofScheme q w)
    [IsDomain (πAU.presheaf.stalk x)] [IsDiscreteValuationRing (πAU.presheaf.stalk x)]
    (hcA_inj : Function.Injective (cA.stalkMap x).hom)
    (ϖ : U0.presheaf.stalk u0) (hϖ : Irreducible ϖ)
    (t : πAU.presheaf.stalk x) (ht : Irreducible t) :
    Ideal.span {((U0.presheaf.stalkCongr (Inseparable.of_eq hx.symm)).hom ≫
      cA.stalkMap x).hom ϖ} = Ideal.span {t ^ eRam} := by
  classical
  have hk1 : (k + 1) - 1 = k := by ring
  have hiD : i.1.dimension = if 0 ≤ k then (k.toNat : WithBot ℕ∞) else ⊥ := by
    rw [ite_eq_left i.2.2]; exact i.2.1
  have hjD : j.1.dimension = if 0 ≤ k then (k.toNat : WithBot ℕ∞) else ⊥ := by
    rw [ite_eq_left j.2.2]; exact j.2.1
  -- Step 1: Intrinsic chart `T'` of `D'` on `νM.source`.
  obtain ⟨_, T', p', hp'Et, hp'Surj, Z', j', hc', e', hcomp', z', hgen', -⟩ :=
    intrinsicValuation_chart_exists K (StackOver.ofAlgSpace M) MWhole k hMdim νM j.1 hjD
  have hIndex' := integerDimensionIndex (StackOver.ofAlgSpace M) νM.source MWhole j.1 k hMdim hjD
  have hLocal' := chart_local_dvr K (StackOver.ofAlgSpace M) k.toNat MWhole hIndex'.2.1
    νM j.1 hIndex'.2.2 T' p' hp'Et hp'Surj Z' j' hc' e' hcomp' z' hgen'
  have : IsDomain (T'.presheaf.stalk (j' z')) := hLocal'.choose
  have : IsDiscreteValuationRing (T'.presheaf.stalk (j' z')) := hLocal'.choose_spec
  have : Ring.KrullDimLE 1 (T'.presheaf.stalk (j' z')) :=
    ⟨(IsDiscreteValuationRing.ringKrullDim_eq_one _).le⟩
  have hT'noeth : IsLocallyNoetherian T' := by
    let fT' := νM.source.str ((p'.app (.mk (op T'))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (T' ⟶ T')) from ⟨⟨𝟙 T'⟩⟩))
    have hfT' : LocallyOfFiniteType fT' :=
      chart_locallyOfFiniteType νM.source νM.sourceWhole.isFiniteType T' p' hp'Et
    exact LocallyOfFiniteType.isLocallyNoetherian fT'
  have : IsLocallyNoetherian T' := hT'noeth
  -- `pM : νM.source ⟶ M` is a fiberwise equivalence, so `pMT' = p' ≫ pM` is étale.
  let pM : StackOver.Hom νM.source (StackOver.ofAlgSpace M) :=
    show νM.source.toOver ⟶ (StackOver.ofAlgSpace M).toOver from
      νM.nu ≫ ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M) MWhole.W
  have hNormalM : IsNormalDMStack (StackOver.ofAlgSpace M).X.toSchPseudofunctor :=
    coarseDivisor_coarse_normal ν.source
      ⟨ν.sourceWhole.isDeligneMumford, ν.sourceWhole.isSeparated,
        ν.sourceWhole.isFiniteType⟩ ν.normal M π hM hCoarse
  obtain ⟨_, _, hνequiv, _, _⟩ := coarseDivisor_whole_normal_equiv hM MWhole hMtop νM hNormalM
  have hpM_et : IsRepresentableWith (HoldsViaSome @Etale) pM.left :=
    IsRepresentableWith.of_fiberwiseEquiv pM.left hνequiv (HoldsViaSome @Etale) fun S =>
      ⟨⟨S, 𝟙 (yoneda.obj S), EtaleAtlas.of_isIso _⟩, by
        have h1 : yoneda.preimage (𝟙 (yoneda.obj S) ≫ 𝟙 (yoneda.obj S)) = 𝟙 S := by
          apply yoneda.map_injective; simp
        rw [h1]; infer_instance⟩
  let m0St : StackInGroupoids.Hom (schemeStack U0) (StackOver.ofAlgSpace M).X :=
    ofPresheafHom m0.hom
  let pMT' : StackInGroupoids.Hom (schemeStack T') (StackOver.ofAlgSpace M).X :=
    p'.vcomp pM.left
  have hm0_et : IsRepresentableWith (HoldsViaSome @Etale) m0St :=
    isRepresentableEtale_of_presheaf m0.hom hm0et
  have hpMT'_et : IsRepresentableWith (HoldsViaSome @Etale) pMT' :=
    compositionRepresentableEtale p' pM.left hp'Et hpM_et
  -- Show `StackPoints.ofScheme p' (j' z') = StackPoints.ofScheme q' w`, hence `m0St u0 = pMT' (j' z')`.
  have hptT'q' : StackPoints.ofScheme p' (j' z') = StackPoints.ofScheme q' w := by
    have hgenT' : IsGenericPoint (StackPoints.ofScheme p' (j' z'))
        (Set.range j.1.W.pointsMap) :=
      divisorChartGenericPoint_isGenericPoint νM.source j.1 T' p' hp'Et hp'Surj
        Z' j' hc' e' hcomp' z' hgen'
    obtain ⟨Tj, tj, xj, hgj, hptj⟩ := huD'
    have hgenQ' : IsGenericPoint (StackPoints.ofScheme q' w) (Set.range j.1.W.pointsMap) := by
      let : TopologicalSpace (dmFiniteTypeProperStacks.points j.1.W.toStack) :=
        dmFiniteTypeProperStacks.pointsTopology _
      let : TopologicalSpace (dmFiniteTypeProperStacks.points νM.source.X) :=
        dmFiniteTypeProperStacks.pointsTopology _
      have hpm : j.1.W.pointsMap (StackPoints.ofScheme tj xj) = StackPoints.ofScheme q' w := by
        rw [ClosedSubstack.pointsMap_ofScheme]; exact hptj.symm
      have hcont : Continuous j.1.W.pointsMap :=
        (ClosedSubstack.pointsMap_embedding j.1.W).continuous
      have hclosed : IsClosed (Set.range j.1.W.pointsMap) :=
        ClosedSubstack.pointsMap_isClosed_range j.1.W
      show closure ({StackPoints.ofScheme q' w} : Set (StackPoints νM.source.X)) =
        Set.range j.1.W.pointsMap
      rw [← hpm]
      apply le_antisymm
      · exact closure_minimal (Set.singleton_subset_iff.mpr ⟨_, rfl⟩) hclosed
      · rintro _ ⟨z, rfl⟩
        have hpre : IsClosed (j.1.W.pointsMap ⁻¹'
            closure ({j.1.W.pointsMap (StackPoints.ofScheme tj xj)} :
              Set (StackPoints νM.source.X))) := isClosed_closure.preimage hcont
        have hsub : closure ({StackPoints.ofScheme tj xj} : Set (StackPoints j.1.W.toStack)) ⊆
            j.1.W.pointsMap ⁻¹' closure ({j.1.W.pointsMap (StackPoints.ofScheme tj xj)} :
              Set (StackPoints νM.source.X)) :=
          closure_minimal (Set.singleton_subset_iff.mpr
            (Set.mem_preimage.mpr (subset_closure (Set.mem_singleton _)))) hpre
        have hξ : closure ({StackPoints.ofScheme tj xj} : Set (StackPoints j.1.W.toStack)) =
            Set.univ := hgj
        exact hsub (by rw [hξ]; exact Set.mem_univ z)
    exact rationalCycleBasisT0 νM.source
      ⟨νM.sourceWhole.isDeligneMumford, νM.sourceWhole.isSeparated,
        νM.sourceWhole.isFiniteType⟩ _ _
      (inseparable_iff_closure_eq.mp (hgenT'.inseparable hgenQ'))
  have hptM : StackPoints.ofScheme m0St u0 = StackPoints.ofScheme pMT' (j' z') := by
    let ιM := (ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M) MWhole.W).left
    obtain ⟨mπ⟩ := hπ₀mod
    obtain ⟨mover⟩ := hoverM
    have hπcomp : stackPointsMap ιM ∘ stackPointsMap π₀.left = stackPointsMap π.left :=
      stackPointsMap_comp_of_iso π₀.left ιM π.left
        (asIso (Pseudofunctor.StrongTrans.Hom.of mπ))
    have hm := StackPoints.ofScheme_eq_of_modification mover.hom.as w
    change StackPoints.ofScheme ((q.vcomp π₀.left).vcomp ιM) w =
      StackPoints.ofScheme ((q'.vcomp νM.nu.left).vcomp ιM) w at hm
    have hL1 := stackPointsMap_ofScheme_comp (q.vcomp π₀.left) ιM w
    have hR1 := stackPointsMap_ofScheme_comp (q'.vcomp νM.nu.left) ιM w
    have hL2 := stackPointsMap_ofScheme_comp q π₀.left w
    have hR2 := stackPointsMap_ofScheme_comp q' νM.nu.left w
    have hpm_eq : stackPointsMap pM.left (StackPoints.ofScheme q' w) =
        stackPointsMap ιM (stackPointsMap νM.nu.left (StackPoints.ofScheme q' w)) :=
      (congrFun (stackPointsMap_comp_of_iso νM.nu.left ιM pM.left (Iso.refl _))
        (StackPoints.ofScheme q' w)).symm
    have hR : StackPoints.ofScheme pMT' (j' z') = stackPointsMap π.left (StackPoints.ofScheme q w) := by
      have hs1 : StackPoints.ofScheme pMT' (j' z') =
          stackPointsMap pM.left (StackPoints.ofScheme p' (j' z')) :=
        (stackPointsMap_ofScheme_comp p' pM.left (j' z')).symm
      have hs2 : stackPointsMap pM.left (StackPoints.ofScheme p' (j' z')) =
          stackPointsMap pM.left (StackPoints.ofScheme q' w) :=
        congrArg (stackPointsMap pM.left) hptT'q'
      have hs4 : stackPointsMap ιM (stackPointsMap νM.nu.left (StackPoints.ofScheme q' w)) =
          stackPointsMap ιM (stackPointsMap π₀.left (StackPoints.ofScheme q w)) :=
        (congrArg (stackPointsMap ιM) hR2).trans
          (hR1.trans (hm.symm.trans (hL1.symm.trans
            (congrArg (stackPointsMap ιM) hL2.symm))))
      have hs5 : stackPointsMap ιM (stackPointsMap π₀.left (StackPoints.ofScheme q w)) =
          stackPointsMap π.left (StackPoints.ofScheme q w) :=
        congrFun hπcomp (StackPoints.ofScheme q w)
      exact hs1.trans (hs2.trans (hpm_eq.trans (hs4.trans hs5)))
    exact hm0u0.trans hR.symm
  -- Step 2: Build the common refinement `V = P ×_{U0} Q_M` of `(Wc, q)` / `(πAU, bAgC)` and `(U0, m0)` / `(T', pMT')`.
  obtain ⟨P, aW, aA, p, rP, haW, haA, hpW, hpA, ⟨mrPW⟩, ⟨mrPA⟩⟩ :=
    pointedEtaleChartRefinement q bAgC hEtq hbAgC_et w x hx_ηD.symm
  obtain ⟨Q_M, bU, bT, qm, rQ, hbU, hbT, hqmU, hqmT, ⟨mrQU⟩, ⟨mrQT⟩⟩ :=
    pointedEtaleChartRefinement m0St pMT' hm0_et hpMT'_et u0 (j' z') hptM
  have : Etale aW := haW
  have : Etale aA := haA
  have : Etale bU := hbU
  have : Etale bT := hbT
  have hPnoeth : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian aW
  have hQnoeth : IsLocallyNoetherian Q_M := LocallyOfFiniteType.isLocallyNoetherian bU
  have : IsLocallyNoetherian P := hPnoeth
  have : IsLocallyNoetherian Q_M := hQnoeth
  let V : Scheme.{u} := Limits.pullback (aA ≫ cA) bU
  let vP : V ⟶ P := Limits.pullback.fst (aA ≫ cA) bU
  let vQ : V ⟶ Q_M := Limits.pullback.snd (aA ≫ cA) bU
  have : Etale vP := inferInstance
  have hVnoeth : IsLocallyNoetherian V := LocallyOfFiniteType.isLocallyNoetherian vP
  have : IsLocallyNoetherian V := hVnoeth
  obtain ⟨v, hvP, hvQ⟩ := Scheme.Pullback.exists_preimage_pullback (f := aA ≫ cA) (g := bU) p qm (by
    show cA (aA p) = bU qm; rw [hpA, hx, hqmU])
  let vW : V ⟶ Wc := vP ≫ aW
  let vA : V ⟶ πAU := vP ≫ aA
  let vT : V ⟶ T' := vQ ≫ bT
  have : Etale vW := inferInstance
  have : Etale vA := inferInstance
  have hvW : vW v = w := by show aW (vP v) = w; rw [hvP, hpW]
  have hvA : vA v = x := by show aA (vP v) = x; rw [hvP, hpA]
  have hvT : vT v = j' z' := by show bT (vQ v) = j' z'; rw [hvQ, hqmT]
  -- `Wc.presheaf.stalk w` is a DVR (via `vW` and `vA` both étale to `V` at `v`!).
  have hWcNormal : IsNormalScheme Wc := ν.normal_etale_chart Wc q hEtq
  have : IsDomain (Wc.presheaf.stalk w) := hWcNormal.isDomain_stalk w
  have : IsIntegrallyClosed (Wc.presheaf.stalk w) := hWcNormal.isIntegrallyClosed_stalk w
  have hdimWc : ringKrullDim (Wc.presheaf.stalk w) = 1 := by
    rw [← hvW, ← Stacks.AlgebraicGeometry.ringKrullDim_stalk_eq_of_etale vW v,
      Stacks.AlgebraicGeometry.ringKrullDim_stalk_eq_of_etale vA v, hvA]
    exact IsDiscreteValuationRing.ringKrullDim_eq_one _
  have : IsDiscreteValuationRing (Wc.presheaf.stalk w) :=
    IsDiscreteValuationRing.of_ringKrullDim_eq_one hdimWc
  have : Ring.KrullDimLE 1 (Wc.presheaf.stalk w) := ⟨hdimWc.le⟩
  have hcohW : Order.coheight w = 1 := by
    have h2 := AlgebraicGeometry.ringKrullDim_stalk_eq_coheight (X := Wc) w
    rw [hdimWc] at h2
    exact WithBot.coe_eq_coe.mp (show ((Order.coheight w : ℕ∞) : WithBot ℕ∞) =
      ((1 : ℕ∞) : WithBot ℕ∞) by rw [← h2]; rfl)
  -- Transport `DVR` and `ordFrac` along étale maps `vW`, `vA`, `bU`, `bT`.
  have : IsLocalHom (vW.stalkMap v).hom := Scheme.Hom.isLocalHom_stalkMap_toAlgebra vW v
  have : IsLocalHom (vA.stalkMap v).hom := Scheme.Hom.isLocalHom_stalkMap_toAlgebra vA v
  have : IsLocalHom (bU.stalkMap qm).hom := Scheme.Hom.isLocalHom_stalkMap_toAlgebra bU qm
  have : IsLocalHom (bT.stalkMap qm).hom := Scheme.Hom.isLocalHom_stalkMap_toAlgebra bT qm
  have dvr_of_eq : ∀ {S : Scheme.{u}} {a b : S} (_ : a = b)
      [IsDomain (S.presheaf.stalk b)] [IsDiscreteValuationRing (S.presheaf.stalk b)],
      ∃ (_ : IsDomain (S.presheaf.stalk a)), IsDiscreteValuationRing (S.presheaf.stalk a) := by
    rintro S a _ rfl _ _; exact ⟨inferInstance, inferInstance⟩
  have : IsDomain (Wc.presheaf.stalk (vW v)) := (dvr_of_eq hvW).choose
  have : IsDiscreteValuationRing (Wc.presheaf.stalk (vW v)) := (dvr_of_eq hvW).choose_spec
  have : Ring.KrullDimLE 1 (Wc.presheaf.stalk (vW v)) :=
    ⟨(IsDiscreteValuationRing.ringKrullDim_eq_one _).le⟩
  have : IsDomain (πAU.presheaf.stalk (vA v)) := (dvr_of_eq hvA).choose
  have : IsDiscreteValuationRing (πAU.presheaf.stalk (vA v)) := (dvr_of_eq hvA).choose_spec
  have : Ring.KrullDimLE 1 (πAU.presheaf.stalk (vA v)) :=
    ⟨(IsDiscreteValuationRing.ringKrullDim_eq_one _).le⟩
  have : IsDomain (U0.presheaf.stalk (bU qm)) := (dvr_of_eq hqmU).choose
  have : IsDiscreteValuationRing (U0.presheaf.stalk (bU qm)) := (dvr_of_eq hqmU).choose_spec
  have : IsDomain (T'.presheaf.stalk (bT qm)) := (dvr_of_eq hqmT).choose
  have : IsDiscreteValuationRing (T'.presheaf.stalk (bT qm)) := (dvr_of_eq hqmT).choose_spec
  have : Ring.KrullDimLE 1 (T'.presheaf.stalk (bT qm)) :=
    ⟨(IsDiscreteValuationRing.ringKrullDim_eq_one _).le⟩
  have : IsDomain (T'.presheaf.stalk (vT v)) := (dvr_of_eq hvT).choose
  have : IsDiscreteValuationRing (T'.presheaf.stalk (vT v)) := (dvr_of_eq hvT).choose_spec
  have : Ring.KrullDimLE 1 (T'.presheaf.stalk (vT v)) :=
    ⟨(IsDiscreteValuationRing.ringKrullDim_eq_one _).le⟩
  obtain ⟨hVDom, hVDVR, Fa, hFaExt, hFaOrd⟩ :=
    ordFrac_eq_of_flat_local_dvr (vW.stalkMap v).hom (Flat.stalkMap vW v)
      (AlgebraicGeometry.map_maximalIdeal_stalkMap_of_etale vW v)
  have : IsDomain (V.presheaf.stalk v) := hVDom
  have : IsDiscreteValuationRing (V.presheaf.stalk v) := hVDVR
  have : Ring.KrullDimLE 1 (V.presheaf.stalk v) :=
    ⟨(IsDiscreteValuationRing.ringKrullDim_eq_one _).le⟩
  obtain ⟨_, _, FA, hFAExt, hFAOrd⟩ :=
    ordFrac_eq_of_flat_local_dvr (vA.stalkMap v).hom (Flat.stalkMap vA v)
      (AlgebraicGeometry.map_maximalIdeal_stalkMap_of_etale vA v)
  obtain ⟨hQDom, hQDVR, _, _, _⟩ :=
    ordFrac_eq_of_flat_local_dvr (bU.stalkMap qm).hom (Flat.stalkMap bU qm)
      (AlgebraicGeometry.map_maximalIdeal_stalkMap_of_etale bU qm)
  have : IsDomain (Q_M.presheaf.stalk qm) := hQDom
  have : IsDiscreteValuationRing (Q_M.presheaf.stalk qm) := hQDVR
  -- Step 3: Compare ramification index `e_x` of `cA.stalkMap x` with `e_T` of `vT.stalkMap v`.
  let eStalkU0 : U0.presheaf.stalk u0 ≅ U0.presheaf.stalk (cA x) :=
    U0.presheaf.stalkCongr (Inseparable.of_eq hx.symm)
  let φc : U0.presheaf.stalk u0 →+* πAU.presheaf.stalk x :=
    (eStalkU0.hom ≫ cA.stalkMap x).hom
  have : IsLocalHom φc := by
    have : IsLocalHom eStalkU0.hom.hom := ⟨fun a ha => by
      obtain ⟨u, hu⟩ := ha
      refine isUnit_iff_exists_inv.mpr ⟨eStalkU0.commRingCatIsoToRingEquiv.symm (u⁻¹).val,
        eStalkU0.commRingCatIsoToRingEquiv.injective ?_⟩
      rw [map_mul, map_one, eStalkU0.commRingCatIsoToRingEquiv.apply_symm_apply]
      exact (congrArg (· * (u⁻¹).val) hu.symm).trans u.mul_inv⟩
    have : IsLocalHom (cA.stalkMap x).hom := Scheme.Hom.isLocalHom_stalkMap_toAlgebra cA x
    show IsLocalHom ((cA.stalkMap x).hom.comp eStalkU0.hom.hom)
    infer_instance
  have hφc_inj : Function.Injective φc := by
    have h1 : Function.Injective eStalkU0.hom.hom :=
      ((ConcreteCategory.isIso_iff_bijective eStalkU0.hom).mp inferInstance).1
    exact hcA_inj.comp h1
  have hφcϖ : φc ϖ ≠ 0 := fun hz => hϖ.ne_zero (hφc_inj (hz.trans (map_zero φc).symm))
  have : Ring.KrullDimLE 1 (U0.presheaf.stalk u0) :=
    ⟨(IsDiscreteValuationRing.ringKrullDim_eq_one _).le⟩
  have : Ring.KrullDimLE 1 (πAU.presheaf.stalk x) :=
    ⟨(IsDiscreteValuationRing.ringKrullDim_eq_one _).le⟩
  obtain ⟨Fc, e_x, he_x_ne, hFcExt, hFcScale⟩ :=
    dvrOrdFrac_scaling_of_localHom φc hϖ hφcϖ
  -- Show `(vT.stalkMap v).hom` has the same ramification index `e_x` via `bU` and `bT` on `Q_M`.
  obtain ⟨ϖ', hϖ'⟩ := IsDiscreteValuationRing.exists_irreducible (T'.presheaf.stalk (vT v))
  let eQ_U : U0.presheaf.stalk u0 ≅ U0.presheaf.stalk (bU qm) :=
    U0.presheaf.stalkCongr (Inseparable.of_eq hqmU.symm)
  let eQ_T : T'.presheaf.stalk (vT v) ≅ T'.presheaf.stalk (bT qm) :=
    T'.presheaf.stalkCongr (Inseparable.of_eq (by rw [hvT, hqmT]))
  have hmap_max : ∀ {A B : Type u} [CommRing A] [IsLocalRing A] [CommRing B] [IsLocalRing B]
      (f : A ≃+* B), (IsLocalRing.maximalIdeal A).map f.toRingHom = IsLocalRing.maximalIdeal B := by
    intro A B _ _ _ _ f
    ext b
    rw [Ideal.mem_map_iff_of_surjective f.toRingHom f.surjective]
    constructor
    · rintro ⟨a, ha, rfl⟩
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at ha ⊢
      intro hu
      apply ha
      obtain ⟨u, hu⟩ := hu
      refine isUnit_iff_exists_inv.mpr ⟨f.symm (↑u⁻¹ : B), f.injective ?_⟩
      rw [map_mul, map_one, f.apply_symm_apply]
      exact (congrArg (· * (↑u⁻¹ : B)) hu.symm).trans u.mul_inv
    · intro hb
      refine ⟨f.symm b, ?_, f.apply_symm_apply b⟩
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hb ⊢
      intro hu
      exact hb (by rw [← f.apply_symm_apply b]; exact hu.map f.toRingHom)
  have hgen_bU : Ideal.span {(eQ_U.hom ≫ bU.stalkMap qm).hom ϖ} =
      IsLocalRing.maximalIdeal (Q_M.presheaf.stalk qm) := by
    have h1 := AlgebraicGeometry.map_maximalIdeal_stalkMap_of_etale bU qm
    have h2 : (IsLocalRing.maximalIdeal (U0.presheaf.stalk u0)).map eQ_U.hom.hom =
        IsLocalRing.maximalIdeal (U0.presheaf.stalk (bU qm)) :=
      hmap_max eQ_U.commRingCatIsoToRingEquiv
    rw [← h1, ← h2, Ideal.map_map, hϖ.maximalIdeal_eq, Ideal.map_span, Set.image_singleton]
    rfl
  have hgen_bT : Ideal.span {(eQ_T.hom ≫ bT.stalkMap qm).hom ϖ'} =
      IsLocalRing.maximalIdeal (Q_M.presheaf.stalk qm) := by
    have h1 := AlgebraicGeometry.map_maximalIdeal_stalkMap_of_etale bT qm
    have h2 : (IsLocalRing.maximalIdeal (T'.presheaf.stalk (vT v))).map eQ_T.hom.hom =
        IsLocalRing.maximalIdeal (T'.presheaf.stalk (bT qm)) :=
      hmap_max eQ_T.commRingCatIsoToRingEquiv
    rw [← h1, ← h2, Ideal.map_map, hϖ'.maximalIdeal_eq, Ideal.map_span, Set.image_singleton]
    rfl
  have hassoc_Q : Associated ((eQ_U.hom ≫ bU.stalkMap qm).hom ϖ)
      ((eQ_T.hom ≫ bT.stalkMap qm).hom ϖ') :=
    Ideal.span_singleton_eq_span_singleton.mp (hgen_bU.trans hgen_bT.symm)
  -- Transport `hassoc_Q` along `vQ.stalkMap v` to `V.presheaf.stalk v`.
  let eV_Q : Q_M.presheaf.stalk qm ≅ Q_M.presheaf.stalk (vQ v) :=
    Q_M.presheaf.stalkCongr (Inseparable.of_eq hvQ.symm)
  have hassoc_V : Associated
      ((eQ_U.hom ≫ bU.stalkMap qm ≫ eV_Q.hom ≫ vQ.stalkMap v).hom ϖ)
      ((eQ_T.hom ≫ bT.stalkMap qm ≫ eV_Q.hom ≫ vQ.stalkMap v).hom ϖ') :=
    hassoc_Q.map (eV_Q.hom ≫ vQ.stalkMap v).hom
  -- Identify the RHS with `(vT.stalkMap v).hom ϖ'` and the LHS with `(eV_A.hom ≫ vA.stalkMap v).hom (φc ϖ)`.
  have hstalk_comp : ∀ {S T U : Scheme.{u}} (f : S ⟶ T) (g : T ⟶ U) (s : S) (t : T) (u : U)
      (ht : t = f s) (hu1 : u = g t) (hu2 : u = (f ≫ g) s),
      (U.presheaf.stalkCongr (Inseparable.of_eq hu1)).hom ≫ g.stalkMap t ≫
        (T.presheaf.stalkCongr (Inseparable.of_eq ht)).hom ≫ f.stalkMap s =
      (U.presheaf.stalkCongr (Inseparable.of_eq hu2)).hom ≫ (f ≫ g).stalkMap s := by
    rintro S T U f g s _ _ rfl rfl hu2
    rw [Scheme.Hom.stalkMap_comp f g s]
    simp only [TopCat.Presheaf.stalkCongr_hom]
    rw [TopCat.Presheaf.stalkSpecializes_refl, TopCat.Presheaf.stalkSpecializes_refl,
      Category.id_comp, Category.id_comp]
    change g.stalkMap (f s) ≫ f.stalkMap s =
      U.presheaf.stalkSpecializes (specializes_refl (g (f s))) ≫
        g.stalkMap (f s) ≫ f.stalkMap s
    rw [TopCat.Presheaf.stalkSpecializes_refl, Category.id_comp]
  have hstalk_congr : ∀ {S U : Scheme.{u}} (f₁ f₂ : S ⟶ U) (_ : f₁ = f₂) (s : S) (u : U)
      (h1 : u = f₁ s) (h2 : u = f₂ s),
      (U.presheaf.stalkCongr (Inseparable.of_eq h1)).hom ≫ f₁.stalkMap s =
      (U.presheaf.stalkCongr (Inseparable.of_eq h2)).hom ≫ f₂.stalkMap s := by
    rintro S U f₁ _ rfl s _ rfl h2; rfl
  have hRHS_eq : (eQ_T.hom ≫ bT.stalkMap qm ≫ eV_Q.hom ≫ vQ.stalkMap v).hom ϖ' =
      (vT.stalkMap v).hom ϖ' := by
    have h1 := hstalk_comp vQ bT v qm (vT v) hvQ.symm (by rw [hvT, hqmT]) rfl
    have h2 : eQ_T.hom ≫ bT.stalkMap qm ≫ eV_Q.hom ≫ vQ.stalkMap v = vT.stalkMap v := by
      refine h1.trans ?_
      rw [TopCat.Presheaf.stalkCongr_hom, TopCat.Presheaf.stalkSpecializes_refl, Category.id_comp]
    exact congrArg (fun f : T'.presheaf.stalk (vT v) ⟶ V.presheaf.stalk v => f.hom ϖ') h2
  let eV_A : πAU.presheaf.stalk x ≅ πAU.presheaf.stalk (vA v) :=
    πAU.presheaf.stalkCongr (Inseparable.of_eq hvA.symm)
  have hLHS_eq : (eQ_U.hom ≫ bU.stalkMap qm ≫ eV_Q.hom ≫ vQ.stalkMap v).hom ϖ =
      (eV_A.hom ≫ vA.stalkMap v).hom (φc ϖ) := by
    have hpb : vA ≫ cA = vQ ≫ bU := by
      simpa only [vA, vP, vQ, Category.assoc] using Limits.pullback.condition (f := aA ≫ cA) (g := bU)
    have huQ : u0 = (vQ ≫ bU) v := by
      rw [Scheme.Hom.comp_apply, hvQ, hqmU]
    have huA : u0 = (vA ≫ cA) v := by
      rw [Scheme.Hom.comp_apply, hvA, hx]
    have hstep1 := hstalk_comp vQ bU v qm u0 hvQ.symm hqmU.symm huQ
    have hstep2 := hstalk_comp vA cA v x u0 hvA.symm hx.symm huA
    have hcongr_pb := hstalk_congr (vQ ≫ bU) (vA ≫ cA) hpb.symm v u0 huQ huA
    have hall := hstep1.trans (hcongr_pb.trans hstep2.symm)
    exact congrArg (fun f : U0.presheaf.stalk u0 ⟶ V.presheaf.stalk v => f.hom ϖ) hall
  rw [hLHS_eq, hRHS_eq] at hassoc_V
  -- Compute `ordFrac` of `(eV_A.hom ≫ vA.stalkMap v).hom (φc ϖ)` = `WithZero.exp (e_x : ℤ)`.
  have hord_LHS : Ring.ordFrac (V.presheaf.stalk v)
      (algebraMap (V.presheaf.stalk v) (FractionRing (V.presheaf.stalk v))
        ((eV_A.hom ≫ vA.stalkMap v).hom (φc ϖ))) = WithZero.exp (e_x : ℤ) := by
    let eFracA : FractionRing (πAU.presheaf.stalk x) ≃+* FractionRing (πAU.presheaf.stalk (vA v)) :=
      IsLocalization.ringEquivOfRingEquiv
        (M := nonZeroDivisors (πAU.presheaf.stalk x))
        (T := nonZeroDivisors (πAU.presheaf.stalk (vA v)))
        (FractionRing (πAU.presheaf.stalk x))
        (FractionRing (πAU.presheaf.stalk (vA v)))
        eV_A.commRingCatIsoToRingEquiv (by
          ext y
          rw [Submonoid.mem_map, mem_nonZeroDivisors_iff_ne_zero]
          constructor
          · rintro ⟨a, ha, rfl⟩
            rw [mem_nonZeroDivisors_iff_ne_zero] at ha
            exact fun h => ha (eV_A.commRingCatIsoToRingEquiv.injective (h.trans (map_zero _).symm))
          · intro hy
            refine ⟨eV_A.commRingCatIsoToRingEquiv.symm y, ?_,
              eV_A.commRingCatIsoToRingEquiv.apply_symm_apply y⟩
            rw [mem_nonZeroDivisors_iff_ne_zero]
            intro h
            apply hy
            rw [← eV_A.commRingCatIsoToRingEquiv.apply_symm_apply y, h, map_zero])
    have heFracA_map : ∀ a : πAU.presheaf.stalk x,
        eFracA (algebraMap _ _ a) = algebraMap _ _ (eV_A.hom.hom a) := fun a =>
      IsLocalization.ringEquivOfRingEquiv_eq _ a
    have h1 : Ring.ordFrac (V.presheaf.stalk v)
        (algebraMap _ (FractionRing (V.presheaf.stalk v)) ((eV_A.hom ≫ vA.stalkMap v).hom (φc ϖ))) =
        Ring.ordFrac (πAU.presheaf.stalk (vA v))
          (algebraMap _ (FractionRing (πAU.presheaf.stalk (vA v))) (eV_A.hom.hom (φc ϖ))) := by
      rw [CommRingCat.hom_comp, RingHom.comp_apply, ← hFAExt, hFAOrd]
    have h2 : Ring.ordFrac (πAU.presheaf.stalk (vA v))
        (algebraMap _ (FractionRing (πAU.presheaf.stalk (vA v))) (eV_A.hom.hom (φc ϖ))) =
        Ring.ordFrac (πAU.presheaf.stalk x)
          (algebraMap _ (FractionRing (πAU.presheaf.stalk x)) (φc ϖ)) := by
      rw [← heFracA_map]
      exact TauCeti.Ring.ordFrac_map_of_ringEquiv eV_A.commRingCatIsoToRingEquiv eFracA.toRingHom
        heFracA_map _
    have h3 : Ring.ordFrac (πAU.presheaf.stalk x)
        (algebraMap _ (FractionRing (πAU.presheaf.stalk x)) (φc ϖ)) =
        WithZero.exp (e_x : ℤ) := by
      rw [← hFcExt, hFcScale, Ring.ordFrac_irreducible hϖ, ← WithZero.exp_nsmul,
        nsmul_eq_mul, mul_one]
    exact h1.trans (h2.trans h3)
  have hvTϖ'_ne : (vT.stalkMap v).hom ϖ' ≠ 0 := by
    intro hz
    have h0 : Ring.ordFrac (V.presheaf.stalk v)
        (algebraMap _ (FractionRing (V.presheaf.stalk v)) ((vT.stalkMap v).hom ϖ')) = 0 := by
      rw [hz, map_zero, map_zero]
    obtain ⟨u, hu⟩ := hassoc_V
    have h1 : Ring.ordFrac (V.presheaf.stalk v)
        (algebraMap _ (FractionRing (V.presheaf.stalk v)) ((vT.stalkMap v).hom ϖ')) =
        WithZero.exp (e_x : ℤ) := by
      rw [← hu, map_mul, map_mul, hord_LHS, Ring.ordFrac_of_isUnit u.isUnit, mul_one]
    rw [h0] at h1
    exact WithZero.zero_ne_coe h1
  have : IsLocalHom (vT.stalkMap v).hom := Scheme.Hom.isLocalHom_stalkMap_toAlgebra vT v
  obtain ⟨Fb, e_T, he_T_ne, hFbExt, hFbScale⟩ :=
    dvrOrdFrac_scaling_of_localHom (vT.stalkMap v).hom hϖ' hvTϖ'_ne
  have he_T_eq : e_T = e_x := by
    obtain ⟨u, hu⟩ := hassoc_V
    have hL : Ring.ordFrac (V.presheaf.stalk v)
        (algebraMap _ (FractionRing (V.presheaf.stalk v)) ((vT.stalkMap v).hom ϖ')) =
        WithZero.exp (e_x : ℤ) := by
      rw [← hu, map_mul, map_mul, hord_LHS, Ring.ordFrac_of_isUnit u.isUnit, mul_one]
    have hR : Ring.ordFrac (V.presheaf.stalk v)
        (algebraMap _ (FractionRing (V.presheaf.stalk v)) ((vT.stalkMap v).hom ϖ')) =
        WithZero.exp (e_T : ℤ) := by
      rw [← hFbExt, hFbScale, Ring.ordFrac_irreducible hϖ', ← WithZero.exp_nsmul,
        nsmul_eq_mul, mul_one]
    have heq : WithZero.exp (e_T : ℤ) = WithZero.exp (e_x : ℤ) := hR.symm.trans hL
    have heqZ : (e_T : ℤ) = (e_x : ℤ) := WithZero.exp_injective heq
    exact Int.ofNat.inj heqZ
  -- Step 4: Construct the modification `vT ≫ p' ≅ vW ≫ q'` in `νM.source.X`.
  have hmodV : Nonempty (Pseudofunctor.StrongTrans.Modification
      ((ofPresheafHom (yoneda.map vT)).vcomp p')
      ((ofPresheafHom (yoneda.map vW)).vcomp q')) := by
    let E := StackInGroupoids.yonedaEquiv V νM.source.X
    let objL := E.functor.obj ((ofPresheafHom (yoneda.map vW)).vcomp q')
    let objR := E.functor.obj ((ofPresheafHom (yoneda.map vT)).vcomp p')
    -- Compare their images under `pM.left` in `M(V)` (discrete category of presheaf points).
    have hptEq : pt M.left.obj ((pM.left.app ⟨op V⟩).toFunctor.obj objL) =
        pt M.left.obj ((pM.left.app ⟨op V⟩).toFunctor.obj objR) := by
      obtain ⟨mπ⟩ := hπ₀mod
      obtain ⟨mover⟩ := hoverM
      have h1 : pt M.left.obj ((pM.left.app ⟨op V⟩).toFunctor.obj objL) =
          pt M.left.obj ((π.left.app ⟨op V⟩).toFunctor.obj ((q.app ⟨op V⟩).toFunctor.obj ⟨⟨vW⟩⟩)) := by
        have hm1 := hom_eq M.left.obj ((mover.inv.as.app ⟨op V⟩).toNatTrans.app ⟨⟨vW⟩⟩)
        have hm2 := hom_eq M.left.obj ((mπ.app ⟨op V⟩).toNatTrans.app
          ((q.app ⟨op V⟩).toFunctor.obj ⟨⟨vW⟩⟩))
        exact hm1.trans hm2
      have h2 : pt M.left.obj ((π.left.app ⟨op V⟩).toFunctor.obj ((q.app ⟨op V⟩).toFunctor.obj ⟨⟨vW⟩⟩)) =
          pt M.left.obj ((π.left.app ⟨op V⟩).toFunctor.obj ((bAgC.app ⟨op V⟩).toFunctor.obj ⟨⟨vA⟩⟩)) := by
        have hm1 := hom_eq M.left.obj ((π.left.app ⟨op V⟩).toFunctor.map
          ((mrPW.app ⟨op V⟩).toNatTrans.app ⟨⟨vP⟩⟩))
        have hm2 := hom_eq M.left.obj ((π.left.app ⟨op V⟩).toFunctor.map
          ((mrPA.app ⟨op V⟩).toNatTrans.app ⟨⟨vP⟩⟩))
        exact hm1.symm.trans hm2
      have h3 : pt M.left.obj ((π.left.app ⟨op V⟩).toFunctor.obj ((bAgC.app ⟨op V⟩).toFunctor.obj ⟨⟨vA⟩⟩)) =
          pt M.left.obj ((m0St.app ⟨op V⟩).toFunctor.obj ⟨⟨vQ ≫ bU⟩⟩) := by
        have hcomp := congrArg (fun k : StackInGroupoids.Hom (schemeStack πAU) (StackOver.ofAlgSpace M).X =>
          pt M.left.obj ((k.app ⟨op V⟩).toFunctor.obj ⟨⟨vA⟩⟩)) hcA_compat
        have hpb : vA ≫ cA = vQ ≫ bU := by
          simpa only [vA, vP, vQ, Category.assoc] using
            Limits.pullback.condition (f := aA ≫ cA) (g := bU)
        have h4 : pt M.left.obj ((((HodgeAtoms.schemeStackMap cA).vcomp m0St).app ⟨op V⟩).toFunctor.obj ⟨⟨vA⟩⟩) =
            pt M.left.obj ((m0St.app ⟨op V⟩).toFunctor.obj ⟨⟨vA ≫ cA⟩⟩) := by
          rw [HodgeAtoms.schemeStackMap_def]; rfl
        exact hcomp.trans (h4.trans (congrArg (fun g : V ⟶ U0 =>
          pt M.left.obj ((m0St.app ⟨op V⟩).toFunctor.obj ⟨⟨g⟩⟩)) hpb))
      have h4 : pt M.left.obj ((m0St.app ⟨op V⟩).toFunctor.obj ⟨⟨vQ ≫ bU⟩⟩) =
          pt M.left.obj ((pM.left.app ⟨op V⟩).toFunctor.obj objR) := by
        have hm1 := hom_eq M.left.obj ((mrQU.app ⟨op V⟩).toNatTrans.app ⟨⟨vQ⟩⟩)
        have hm2 := hom_eq M.left.obj ((mrQT.app ⟨op V⟩).toNatTrans.app ⟨⟨vQ⟩⟩)
        exact hm1.symm.trans hm2
      exact h1.trans (h2.trans (h3.trans h4))
    have hobjEq : (pM.left.app ⟨op V⟩).toFunctor.obj objL =
        (pM.left.app ⟨op V⟩).toFunctor.obj objR :=
      (CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv (op V)).injective hptEq
    have hEqV : (pM.left.app ⟨op V⟩).toFunctor.IsEquivalence :=
      (StackInGroupoids.Hom.isFiberwiseEquiv_iff pM.left).mp hνequiv V
    let : (pM.left.app ⟨op V⟩).toFunctor.IsEquivalence := hEqV
    let isoObj : objR ≅ objL :=
      ((Functor.FullyFaithful.ofFullyFaithful (pM.left.app ⟨op V⟩).toFunctor).preimageIso
        (eqToIso hobjEq)).symm
    exact ⟨(E.fullyFaithfulFunctor.preimage
      (X := (ofPresheafHom (yoneda.map vT)).vcomp p')
      (Y := (ofPresheafHom (yoneda.map vW)).vcomp q') isoObj.hom).as⟩
  -- Step 5: Apply `coarseNormalization_chartField_naturality` to prove `e_x = eRam`.
  obtain ⟨ρ, -, hρ, hρchart⟩ := divisorialOrder_eq_schemeOrd_chart_compatible X W (k + 1) (by omega)
    (by rw [hk1]; exact hW) ν i.1 (by rw [hk1, ite_eq_left i.2.2]; exact i.2.1) Wc q hEtq (vW v)
    (by rw [hvW]; exact huD)
  have hcohVW : Order.coheight (vW v) = 1 := by rw [hvW]; exact hcohW
  have : IsFractionRing (Wc.presheaf.stalk (vW v)) Wc.functionField := inferInstance
  let φWc : FractionRing (Wc.presheaf.stalk (vW v)) ≃ₐ[Wc.presheaf.stalk (vW v)] Wc.functionField :=
    FractionRing.algEquiv (Wc.presheaf.stalk (vW v)) Wc.functionField
  let Fa' : Wc.functionField →+* FractionRing (V.presheaf.stalk v) := Fa.comp φWc.symm.toRingHom
  have hcompat : ∀ y : substackFunctionField (StackOver.ofAlgSpace M) MWhole,
      Fa' (ρ (e.symm y)) =
        Fb (chartRationalPullback (StackOver.ofAlgSpace M) MWhole νM T' p' hp'Et hp'Surj (vT v)
          (νM.fieldIso y)) := by
    obtain ⟨ρU, pWU, eU, hUdom, hUlift, hUcoarse, hUeval, hρdef⟩ := hρchart
    have hpull := coarseNormalization_chartField_naturality ν.source (StackOver.ofAlgSpace M)
      ν.sourceWhole MWhole νM π (ν.fieldIso.toRingHom.comp e.symm.toRingHom) he
      π₀ hπ₀mod Wc q q' hoverM T' p' hp'Et hp'Surj V vW vT v hmodV ρU
      ⟨pWU, eU, hUdom, hUlift, hUcoarse, hUeval⟩ Fa Fb hFaExt hFbExt
    intro y
    have h1 : Fa' (ρ (e.symm y)) = Fa (ρU (ν.fieldIso (e.symm y))) := by
      rw [hρdef]
      change Fa (φWc.symm (φWc (ρU (ν.fieldIso (e.symm y))))) = _
      rw [AlgEquiv.symm_apply_apply]
    exact h1.trans (hpull y)
  have hform' := (intrinsicValuation_existsUnique K (StackOver.ofAlgSpace M) MWhole k
    hMdim νM j.1 hjD).choose_spec.1 T' p' hp'Et hp'Surj Z' j' hc' e' hcomp' z' hgen'
  have hval_pow : ∀ y : substackFunctionField X W,
      (intrinsicValuation_existsUnique K X W k hW ν i.1 hiD).choose y =
        ((intrinsicValuation_existsUnique K (StackOver.ofAlgSpace M) MWhole k
          hMdim νM j.1 hjD).choose (e y)) ^ e_x := by
    intro y
    by_cases hy : y = 0
    · subst hy; rw [map_zero, map_zero, map_zero, zero_pow he_x_ne]
    · have hordφ : ∀ z : FractionRing (Wc.presheaf.stalk (vW v)),
          Ring.ordFrac (Wc.presheaf.stalk (vW v)) (φWc z) =
            Ring.ordFrac (Wc.presheaf.stalk (vW v)) z := fun z =>
        TauCeti.Ring.ordFrac_map_of_ringEquiv (RingEquiv.refl _) φWc.toRingHom
          (fun a0 => φWc.commutes a0) z
      have hA : (intrinsicValuation_existsUnique K X W k hW ν i.1 hiD).choose y =
          Ring.ordFrac (Wc.presheaf.stalk (vW v)) (ρ y) := by
        have : IsIntegral (selectedCoarseDenseAffineOpen X W).2.2.1 :=
          (selectedCoarseDenseAffineOpen_properties X W).2.2
        obtain ⟨u, hu⟩ : ∃ u : (substackFunctionField X W)ˣ,
            (u : substackFunctionField X W) = y := by
          have hunit : IsUnit y := by
            change IsUnit (show (selectedCoarseDenseAffineOpen X W).2.2.1.functionField from y)
            exact isUnit_iff_ne_zero.mpr hy
          exact hunit
        subst hu
        have hf : ρ (u : substackFunctionField X W) ≠ 0 :=
          Units.ne_zero (Units.map ρ.toMonoidHom u)
        have hDiv : divisorialOrder K X W k hW ν i.1 hiD (Additive.ofMul u) =
            (WithZero.unitsWithZeroEquiv (Units.map
              (intrinsicValuation_existsUnique K X W k hW ν i.1 hiD).choose.toMonoidHom u)).toAdd := rfl
        have hρu : divisorialOrder K X W k hW ν i.1 hiD (Additive.ofMul u) =
            Scheme.ord (ρ (u : substackFunctionField X W)) (vW v) := by
          simpa [hk1] using hρ u
        have h3 : Scheme.ord (ρ (u : substackFunctionField X W)) (vW v) =
            (WithZero.unitsWithZeroEquiv (Units.map
              (intrinsicValuation_existsUnique K X W k hW ν i.1 hiD).choose.toMonoidHom u)).toAdd :=
          hρu.symm.trans hDiv
        have h4 := (Scheme.ord_eq_iff hcohVW hf).mp h3
        rw [ofAdd_toAdd] at h4
        have h5 : ((WithZero.unitsWithZeroEquiv (Units.map
              (intrinsicValuation_existsUnique K X W k hW ν i.1 hiD).choose.toMonoidHom u) :
              Multiplicative ℤ) : WithZero (Multiplicative ℤ)) =
            (intrinsicValuation_existsUnique K X W k hW ν i.1 hiD).choose
              (u : substackFunctionField X W) := by
          rw [WithZero.coe_unitsWithZeroEquiv_eq_units_val]; rfl
        exact h5.symm.trans h4.symm
      have hc := hcompat (e y)
      rw [RingEquiv.symm_apply_apply] at hc
      have hσ' : Ring.ordFrac (T'.presheaf.stalk (vT v))
            (chartRationalPullback (StackOver.ofAlgSpace M) MWhole νM T' p' hp'Et hp'Surj (vT v)
              (νM.fieldIso (e y))) =
          (intrinsicValuation_existsUnique K (StackOver.ofAlgSpace M) MWhole k hMdim νM
            j.1 hjD).choose (e y) := by
        have h1 := DFunLike.congr_fun hform' (e y)
        simp only [MonoidWithZeroHom.comp_apply, RingHom.coe_toMonoidWithZeroHom] at h1
        rw [h1]
        have hcast : ∀ (t1 t2 : T') (ht : t1 = t2)
            [IsDomain (T'.presheaf.stalk t1)] [IsDiscreteValuationRing (T'.presheaf.stalk t1)]
            [Ring.KrullDimLE 1 (T'.presheaf.stalk t1)]
            [IsDomain (T'.presheaf.stalk t2)] [IsDiscreteValuationRing (T'.presheaf.stalk t2)]
            [Ring.KrullDimLE 1 (T'.presheaf.stalk t2)],
            Ring.ordFrac (T'.presheaf.stalk t1)
              (chartRationalPullback (StackOver.ofAlgSpace M) MWhole νM T' p' hp'Et hp'Surj t1
                (νM.fieldIso (e y))) =
            Ring.ordFrac (T'.presheaf.stalk t2)
              (chartRationalPullback (StackOver.ofAlgSpace M) MWhole νM T' p' hp'Et hp'Surj t2
                (νM.fieldIso (e y))) := by
          rintro t1 _ rfl _ _ _ _ _ _; rfl
        exact hcast (vT v) (j' z') hvT
      calc (intrinsicValuation_existsUnique K X W k hW ν i.1 hiD).choose y
          = Ring.ordFrac (Wc.presheaf.stalk (vW v)) (ρ y) := hA
        _ = Ring.ordFrac (Wc.presheaf.stalk (vW v)) (φWc (φWc.symm (ρ y))) := by
            rw [AlgEquiv.apply_symm_apply]
        _ = Ring.ordFrac (Wc.presheaf.stalk (vW v)) (φWc.symm (ρ y)) := hordφ _
        _ = Ring.ordFrac (V.presheaf.stalk v) (Fa' (ρ y)) := (hFaOrd _).symm
        _ = Ring.ordFrac (V.presheaf.stalk v)
              (Fb (chartRationalPullback (StackOver.ofAlgSpace M) MWhole νM T' p' hp'Et hp'Surj
                (vT v) (νM.fieldIso (e y)))) := by rw [hc]
        _ = (Ring.ordFrac (T'.presheaf.stalk (vT v))
              (chartRationalPullback (StackOver.ofAlgSpace M) MWhole νM T' p' hp'Et hp'Surj
                (vT v) (νM.fieldIso (e y)))) ^ e_T := hFbScale _
        _ = ((intrinsicValuation_existsUnique K (StackOver.ofAlgSpace M) MWhole k hMdim νM
              j.1 hjD).choose (e y)) ^ e_x := by rw [hσ', he_T_eq]
  have he_x_eq : e_x = eRam := by
    obtain ⟨g0, hg0⟩ := divisorialOrder_exists_ne_zero K W k hk hW ν i.1 hiD
    have hv := hval_pow (g0 : substackFunctionField X W)
    have hD_val : (intrinsicValuation_existsUnique K X W k hW ν i.1 hiD).choose
        (g0 : substackFunctionField X W) =
        WithZero.exp (divisorialOrder K X W k hW ν i.1 hiD (Additive.ofMul g0)) := by
      change _ = WithZero.exp ((WithZero.unitsWithZeroEquiv (Units.map
        (intrinsicValuation_existsUnique K X W k hW ν i.1 hiD).choose.toMonoidHom g0)).toAdd)
      rw [WithZero.exp, ofAdd_toAdd, WithZero.coe_unitsWithZeroEquiv_eq_units_val]; rfl
    have hD'_val : (intrinsicValuation_existsUnique K (StackOver.ofAlgSpace M) MWhole k
        hMdim νM j.1 hjD).choose (e (g0 : substackFunctionField X W)) =
        WithZero.exp (divisorialOrder K (StackOver.ofAlgSpace M) MWhole k hMdim νM j.1 hjD
          (Additive.ofMul (Units.map e.toMonoidHom g0))) := by
      change _ = WithZero.exp ((WithZero.unitsWithZeroEquiv (Units.map
        (intrinsicValuation_existsUnique K (StackOver.ofAlgSpace M) MWhole k hMdim νM j.1
          hjD).choose.toMonoidHom (Units.map e.toMonoidHom g0))).toAdd)
      rw [WithZero.exp, ofAdd_toAdd, WithZero.coe_unitsWithZeroEquiv_eq_units_val]; rfl
    rw [hD_val, hD'_val, ← WithZero.exp_nsmul, nsmul_eq_mul] at hv
    have h1 : divisorialOrder K X W k hW ν i.1 hiD (Additive.ofMul g0) =
        (e_x : ℤ) * divisorialOrder K (StackOver.ofAlgSpace M) MWhole k hMdim νM j.1 hjD
          (Additive.ofMul (Units.map e.toMonoidHom g0)) := WithZero.exp_injective hv
    have h2 : divisorialOrder K X W k hW ν i.1 hiD (Additive.ofMul g0) =
        (eRam : ℤ) * divisorialOrder K (StackOver.ofAlgSpace M) MWhole k hMdim νM j.1 hjD
          (Additive.ofMul (Units.map e.toMonoidHom g0)) := hOrdEq g0
    have hne : divisorialOrder K (StackOver.ofAlgSpace M) MWhole k hMdim νM j.1 hjD
        (Additive.ofMul (Units.map e.toMonoidHom g0)) ≠ 0 := by
      intro hz; apply hg0; rw [h2, hz, mul_zero]
    have h3 : (e_x : ℤ) = (eRam : ℤ) := mul_right_cancel₀ hne (h1.symm.trans h2)
    exact Int.ofNat.inj h3
  -- Step 6: Conclude `Ideal.span {φc ϖ} = Ideal.span {t ^ eRam}`.
  obtain ⟨n, hn⟩ := IsDiscreteValuationRing.associated_pow_irreducible hφcϖ ht
  have hn_copy := hn
  obtain ⟨u, hu⟩ := hn_copy
  have hord1 : Ring.ordFrac (πAU.presheaf.stalk x)
      (algebraMap _ (FractionRing (πAU.presheaf.stalk x)) (φc ϖ)) =
      WithZero.exp (eRam : ℤ) := by
    rw [← hFcExt, hFcScale, Ring.ordFrac_irreducible hϖ, ← WithZero.exp_nsmul,
      nsmul_eq_mul, mul_one, he_x_eq]
  have hord2 : Ring.ordFrac (πAU.presheaf.stalk x)
      (algebraMap _ (FractionRing (πAU.presheaf.stalk x)) (φc ϖ)) =
      WithZero.exp (n : ℤ) := by
    have h1 : φc ϖ = t ^ n * (u⁻¹ : (πAU.presheaf.stalk x)ˣ) := by
      rw [← hu, mul_assoc, Units.mul_inv, mul_one]
    rw [h1, map_mul, map_mul, map_pow, map_pow, Ring.ordFrac_irreducible ht,
      Ring.ordFrac_of_isUnit (u⁻¹).isUnit, mul_one, ← WithZero.exp_nsmul, nsmul_eq_mul, mul_one]
  have hn_eq : n = eRam := Int.ofNat.inj (WithZero.exp_injective (hord2.symm.trans hord1))
  rw [hn_eq] at hn
  exact Ideal.span_singleton_eq_span_singleton.mpr hn

end HodgeAtoms.Stack
