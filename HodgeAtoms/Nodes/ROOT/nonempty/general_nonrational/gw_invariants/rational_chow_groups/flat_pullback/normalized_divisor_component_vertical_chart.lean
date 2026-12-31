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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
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
import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map.api
import TauCeti.AlgebraicGeometry.Morphisms.StalkMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.normalized_divisor_component_vertical_chart_s1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.normalized_divisor_component_vertical_chart_s2
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.normalized_divisor_component_vertical_chart_s3
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.normalized_divisor_component_vertical_chart_s4

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Common-chart compatibility for the vertical case: the divisor `E` and the divisor
`D` have étale charts with closed-chart data as in `intrinsicValuation_existsUnique`,
their stalks at the generic points are discrete valuation rings, and there is a local
homomorphism of stalks from the `D`-stalk to the `E`-stalk, not killing a uniformizer
of the `D`-stalk, through which the chart pullback followed by `ψ` agrees with every
fraction-field extension of the stalk map applied to the `D`-chart pullback. -/
@[blueprint "flat_pullback_normalized_divisor_component_vertical_chart"]
theorem flat_pullback_normalized_divisor_component_vertical_chart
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
        (ClosedSubstack.top (ClosedSubstack.toStackOver N.source E.W).X)) :
∃ (U : Scheme.{u}) (p : StackInGroupoids.Hom (schemeStack U) N.source.X)
      (hpEt : IsRepresentableWith (HoldsViaSome @Etale) p)
      (hpSurj : IsRepresentableWith (HoldsViaSome @Surjective) p)
      (ZU : Scheme.{u}) (jU : ZU ⟶ U) (hClosedU : AlgebraicGeometry.IsClosedImmersion jU)
      (eU : @Bicategory.Equivalence (LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1}) _
        (schemeStack ZU).toSchPseudofunctor
        (TauCeti.Stack.twoFiberProduct.{u + 1, u} (ClosedSubstack.inclusionOver N.source E.W).left p))
      (hCompatU : ∀ (S : LocallyDiscrete Scheme.{u}ᵒᵖ)
        (φ : (schemeStack ZU).toSchPseudofunctor.obj S),
        (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
            (ClosedSubstack.inclusionOver N.source E.W).left p).app S).toFunctor.obj
              ((eU.hom.app S).toFunctor.obj φ)).down.as = φ.down.as ≫ jU)
      (zU : ZU) (hGenericU : ∃ C ∈ irreducibleComponents ZU, IsGenericPoint zU C)
      (V : Scheme.{u}) (q : StackInGroupoids.Hom (schemeStack V) ν.source.X)
      (hqEt : IsRepresentableWith (HoldsViaSome @Etale) q)
      (hqSurj : IsRepresentableWith (HoldsViaSome @Surjective) q)
      (ZV : Scheme.{u}) (jV : ZV ⟶ V) (hClosedV : AlgebraicGeometry.IsClosedImmersion jV)
      (eV : @Bicategory.Equivalence (LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1}) _
        (schemeStack ZV).toSchPseudofunctor
        (TauCeti.Stack.twoFiberProduct.{u + 1, u} (ClosedSubstack.inclusionOver ν.source D.W).left q))
      (hCompatV : ∀ (S : LocallyDiscrete Scheme.{u}ᵒᵖ)
        (φ : (schemeStack ZV).toSchPseudofunctor.obj S),
        (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
            (ClosedSubstack.inclusionOver ν.source D.W).left q).app S).toFunctor.obj
              ((eV.hom.app S).toFunctor.obj φ)).down.as = φ.down.as ≫ jV)
      (zV : ZV) (hGenericV : ∃ C ∈ irreducibleComponents ZV, IsGenericPoint zV C)
      (hDomU : IsDomain (U.presheaf.stalk (jU zU)))
      (hDVRU : IsDiscreteValuationRing (U.presheaf.stalk (jU zU)))
      (hNoethU : IsNoetherianRing (U.presheaf.stalk (jU zU)))
      (hDimU : Ring.KrullDimLE 1 (U.presheaf.stalk (jU zU)))
      (hDomV : IsDomain (V.presheaf.stalk (jV zV)))
      (hDVRV : IsDiscreteValuationRing (V.presheaf.stalk (jV zV)))
      (hNoethV : IsNoetherianRing (V.presheaf.stalk (jV zV)))
      (hDimV : Ring.KrullDimLE 1 (V.presheaf.stalk (jV zV)))
      (φst : V.presheaf.stalk (jV zV) →+* U.presheaf.stalk (jU zU)) (hφloc : IsLocalHom φst)
      (ϖ : V.presheaf.stalk (jV zV)), Irreducible ϖ ∧ φst ϖ ≠ 0 ∧
      ∀ (F : FractionRing (V.presheaf.stalk (jV zV)) →+*
          FractionRing (U.presheaf.stalk (jU zU))),
        (∀ z : V.presheaf.stalk (jV zV),
          F (algebraMap _ _ z) = algebraMap _ _ (φst z)) →
        ∀ x : substackFunctionField ν.source ν.sourceWhole,
          F (chartRationalPullback Y W ν V q hqEt hqSurj (jV zV) x) =
            chartRationalPullback X Z N U p hpEt hpSurj (jU zU) (ψ x) := by
  classical
  -- The composite morphism `N.source ⟶ ν.source` induced by `g`.
  let γl : N.source.X.toSchPseudofunctor ⟶ ν.source.X.toSchPseudofunctor :=
    g.left ≫ (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left
  -- An étale surjective chart `V` of `ν.source`.
  obtain ⟨V, q, hqEt, hqSurj⟩ := ν.sourceWhole.isDeligneMumford.exists_etale_atlas
  -- An étale surjective atlas `U` of the fibre product `N.source ×_{ν.source} V`.
  have hFdm : IsDeligneMumford (twoFibreProductStack γl q) :=
    dmStackFibreProduct_isDeligneMumford γl q N.sourceWhole.isDeligneMumford
      ν.sourceWhole.isDeligneMumford (schemeStack_isDeligneMumford V)
  obtain ⟨U, r, hrEt, hrSurj⟩ := hFdm.exists_etale_atlas
  let p : StackInGroupoids.Hom (schemeStack U) N.source.X :=
    r.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} γl q)
  have hpEt : IsRepresentableWith (HoldsViaSome @Etale) p :=
    compositionRepresentableEtale r _ hrEt
      (twoFiberProductFst_isRepresentableWith_gen γl q
        (fun T => N.source.X.isGroupoid T) (fun T => (schemeStack V).isGroupoid T) hqEt)
  have hpSurj : IsRepresentableWith (HoldsViaSome @Surjective) p :=
    compositionRepresentable_of_comp (P₁ := @Surjective) (P₂ := @Surjective)
      (P₃ := @Surjective)
      (fun k l hk hl => (@Surjective.comp_iff _ _ _ k l hk).mpr hl) r _ hrSurj
      (twoFiberProductFst_isRepresentableWith_gen γl q
        (fun T => N.source.X.isGroupoid T) (fun T => (schemeStack V).isGroupoid T) hqSurj)
  -- The scheme morphism `θ : U ⟶ V` from the second projection.
  let θ : U ⟶ V := yoneda.preimage
    (homOfStrongTrans (r.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} γl q)))
  have heθ : (r ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} γl q) ≅
      schemeStackMap θ := by
    rw [schemeStackMap_def,
      show yoneda.map θ = homOfStrongTrans
        (r.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} γl q)) from
        yoneda.map_preimage _]
    exact (mapNatTransHomOfStrongTransIso _).symm
  have hcompatθ := CategoryTheory.Bicategory.whiskerLeftIso r
    (TauCeti.Stack.twoFiberProduct.iso γl q)
  -- Closed-chart data for `E` in `U`, with a point over the generic point of `E`.
  have hEne : E.dimension ≠ ⊥ := by
    rw [(integerDimensionIndex X N.source Z E (k + (n : ℤ)) hd hE).2.2]
    simp
  obtain ⟨ZU, jU, hClosedU, eU, hCompatU, -, -⟩ :=
    exists_closed_atlas_genericPoint N.source E hEne U p hpEt hpSurj
  let pZE : StackInGroupoids.Hom (schemeStack ZU) E.W.toStack :=
    eU.hom ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
      (ClosedSubstack.inclusionOver N.source E.W).left p
  have hpZEdef : pZE = eU.hom ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
      (ClosedSubstack.inclusionOver N.source E.W).left p := rfl
  obtain ⟨hpZEet, hpZEsurj⟩ :=
    closed_chart_atlas_fst N.source E.W U p hpEt hpSurj ZU eU
  obtain ⟨zU, CU, hCUm, hzUgen, hzUimg⟩ :=
    integralClosedSubstack_atlas_genericPoint E ZU pZE hpZEet hpZEsurj
  have hpr : p = r.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
      (g.left ≫ (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left) q) := rfl
  -- Closed-chart data for `D` in `V`.
  have hDne : D.dimension ≠ ⊥ := by
    rw [(integerDimensionIndex Y ν.source W D k hW hD).2.2]
    simp
  obtain ⟨ZV, jV, hClosedV, eV, hCompatV, -, -⟩ :=
    exists_closed_atlas_genericPoint ν.source D hDne V q hqEt hqSurj
  obtain ⟨pZV, hpZVet, hpZVsurj⟩ := closed_chart_atlas ν.source D.W V q hqEt hqSurj ZV eV
  -- The stalk map at `θ (jU zU)`.
  let φst : V.presheaf.stalk (θ (jU zU)) →+* U.presheaf.stalk (jU zU) :=
    (θ.stalkMap (jU zU)).hom
  have hφloc : IsLocalHom φst :=
    AlgebraicGeometry.Scheme.Hom.isLocalHom_stalkMap_toAlgebra θ (jU zU)
  -- Step S1: `q` sends `v` to a point generic in the range of `D`.
  have hS1 : ∃ ηD : dmFiniteTypeProperStacks.points D.W.toStack,
      (letI : TopologicalSpace (dmFiniteTypeProperStacks.points D.W.toStack) :=
        dmFiniteTypeProperStacks.pointsTopology D.W.toStack
      IsGenericPoint ηD Set.univ) ∧
      StackPoints.ofScheme q (θ (jU zU)) =
        stackPointsMap (ClosedSubstack.inclusionOver ν.source D.W).left ηD :=
    flat_pullback_normalized_divisor_component_vertical_chart_s1 K hX hY f hf n hn k hk W hW ν Z hZ N hd g hg ψ hψ E hE D hD hcont hmin U p hpEt hpSurj V q hqEt hqSurj θ r heθ hcompatθ hpr ZU jU eU hCompatU pZE hpZEdef zU hzUimg
  -- Step S2: a point of `ZV` over `θ (jU zU)`, generic in its component.
  have hS2 : ∃ zV : ZV, jV zV = θ (jU zU) ∧
      ∃ C ∈ irreducibleComponents ZV, IsGenericPoint zV C :=
    flat_pullback_normalized_divisor_component_vertical_chart_s2 K hX hY f hf n hn k hk W hW ν Z hZ N hd g hg ψ hψ E hE D hD hcont hmin U p hpEt hpSurj V q hqEt hqSurj θ r heθ hcompatθ ZU jU zU ZV jV hClosedV eV hCompatV pZV hS1
  obtain ⟨zV, hzVeq, hzVgen⟩ := hS2
  -- Discrete valuation ring data at the two points.
  have hIndexU := integerDimensionIndex X N.source Z E (k + (n : ℤ)) hd hE
  have hIndexV := integerDimensionIndex Y ν.source W D k hW hD
  obtain ⟨hDomU, hDVRU⟩ := chart_local_dvr K X (k + (n : ℤ)).toNat Z hIndexU.2.1 N E
    hIndexU.2.2 U p hpEt hpSurj ZU jU hClosedU eU hCompatU zU ⟨CU, hCUm, hzUgen⟩
  obtain ⟨hDomV, hDVRV⟩ := chart_local_dvr K Y k.toNat W hIndexV.2.1 ν D hIndexV.2.2
    V q hqEt hqSurj ZV jV hClosedV eV hCompatV zV hzVgen
  -- The stalk map transported to the point `jV zV`.
  let φst' : V.presheaf.stalk (jV zV) →+* U.presheaf.stalk (jU zU) :=
    φst.comp (RingEquiv.cast (R := fun t => ↥(V.presheaf.stalk t)) hzVeq).toRingHom
  have hφst' : ∀ s : V.presheaf.stalk (jV zV),
      φst' s = φst (RingEquiv.cast (R := fun t => ↥(V.presheaf.stalk t)) hzVeq s) :=
    fun s => rfl
  have hφloc' : IsLocalHom φst' := by
    haveI := hφloc
    haveI : IsLocalHom (RingEquiv.cast (R := fun t => ↥(V.presheaf.stalk t)) hzVeq).toRingHom :=
      ⟨fun x hx => by
        simpa using hx.map
          (RingEquiv.cast (R := fun t => ↥(V.presheaf.stalk t)) hzVeq).symm.toRingHom⟩
    exact RingHom.isLocalHom_comp φst _
  have hDim_of_DVR : ∀ {A : Type u} [CommRing A] [IsDomain A]
      [IsDiscreteValuationRing A], Ring.KrullDimLE 1 A := by
    intro A _ _ _
    obtain ⟨ϖA, hϖA⟩ := IsDiscreteValuationRing.exists_irreducible A
    refine Ring.KrullDimLE.mk₁' (fun I hI hprime => ?_)
    obtain ⟨m, hm⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible hI hϖA
    have hm0 : m ≠ 0 := by
      rintro rfl
      simp only [pow_zero] at hm
      exact hprime.ne_top' (by rw [hm]; exact Ideal.span_singleton_eq_top.mpr isUnit_one)
    have hϖmem : ϖA ∈ I := by
      have hmem : ϖA ^ m ∈ I := by
        rw [hm]
        exact Ideal.subset_span (Set.mem_singleton _)
      exact (hprime.pow_mem_iff_mem m (Nat.pos_of_ne_zero hm0)).mp hmem
    have hIeq : I = Ideal.span {ϖA} := by
      apply le_antisymm
      · rw [hm]
        exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
          (Ideal.pow_mem_of_mem _ (Ideal.subset_span (Set.mem_singleton ϖA)) m
            (Nat.pos_of_ne_zero hm0)))
      · exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hϖmem)
    rw [hIeq, ← (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖA).mp hϖA]
    exact IsLocalRing.maximalIdeal.isMaximal A
  have hNoethU : IsNoetherianRing (U.presheaf.stalk (jU zU)) := by
    letI := hDomU
    letI := hDVRU
    infer_instance
  have hNoethV : IsNoetherianRing (V.presheaf.stalk (jV zV)) := by
    letI := hDomV
    letI := hDVRV
    infer_instance
  have hDimU : Ring.KrullDimLE 1 (U.presheaf.stalk (jU zU)) := by
    letI := hDomU
    letI := hDVRU
    exact hDim_of_DVR
  have hDimV : Ring.KrullDimLE 1 (V.presheaf.stalk (jV zV)) := by
    letI := hDomV
    letI := hDVRV
    exact hDim_of_DVR
  -- A uniformizer of the `D`-stalk.
  letI := hDomV
  letI := hDVRV
  obtain ⟨ϖ, hϖirr⟩ := IsDiscreteValuationRing.exists_irreducible
    (V.presheaf.stalk (jV zV))
  -- Step S3: the stalk map is injective, hence does not kill `ϖ`.
  have hS3inj : Function.Injective φst :=
    flat_pullback_normalized_divisor_component_vertical_chart_s3 K hX hY f hf n hn k hk W hW ν Z hZ N hd g hg ψ hψ E hE D hD hcont hmin U p hpEt hpSurj V q hqEt hqSurj θ r heθ hcompatθ hpr ZU jU zU ZV jV zV hzVeq hDomU hDVRU hDomV hDVRV
  have hS3inj' : Function.Injective φst' := by
    intro a b hab
    rw [hφst', hφst'] at hab
    exact (RingEquiv.cast (R := fun t => ↥(V.presheaf.stalk t)) hzVeq).toEquiv.injective
      (hS3inj hab)
  have hφϖ : φst' ϖ ≠ 0 := by
    intro h0
    exact hϖirr.ne_zero (hS3inj' (by rw [h0, map_zero]))
  -- Step S4: compatibility of the chart pullbacks through `φst`.
  have hS4 : ∀ (F : FractionRing (V.presheaf.stalk (jV zV)) →+*
        FractionRing (U.presheaf.stalk (jU zU))),
      (∀ z : V.presheaf.stalk (jV zV),
        F (algebraMap _ _ z) = algebraMap _ _ (φst' z)) →
      ∀ x : substackFunctionField ν.source ν.sourceWhole,
        F (chartRationalPullback Y W ν V q hqEt hqSurj (jV zV) x) =
          chartRationalPullback X Z N U p hpEt hpSurj (jU zU) (ψ x) :=
    flat_pullback_normalized_divisor_component_vertical_chart_s4 K hX hY f hf n hn k hk W hW ν Z hZ N hd g hg ψ hψ E hE D hD hcont hmin U p hpEt hpSurj V q hqEt hqSurj θ r heθ hcompatθ hpr ZU jU zU ZV jV zV hzVeq φst' hφst'
  exact ⟨U, p, hpEt, hpSurj, ZU, jU, hClosedU, eU, hCompatU, zU, ⟨CU, hCUm, hzUgen⟩,
    V, q, hqEt, hqSurj, ZV, jV, hClosedV, eV, hCompatV, zV, hzVgen,
    hDomU, hDVRU, hNoethU, hDimU, hDomV, hDVRV, hNoethV, hDimV,
    φst', hφloc', ϖ, hϖirr, hφϖ, hS4⟩

end HodgeAtoms.Stack
