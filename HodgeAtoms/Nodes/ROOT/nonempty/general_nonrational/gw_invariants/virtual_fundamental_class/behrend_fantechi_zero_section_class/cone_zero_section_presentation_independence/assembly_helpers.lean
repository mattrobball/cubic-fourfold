module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.cone_zero_section_presentation_independence_public.coneChartZeroSectionClass
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.closed_substack_fundamental_chow_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.rational_chow_zero_section_gysin.api
import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
import HodgeAtoms.Nodes.«def».chow.eg_pair_pullbacks_bijective.atlas_dim_le
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.flat_morphism_dm_stacks_generalizingMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.integral_points_generic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.strict_transform.dimension_point
import HodgeAtoms.Nodes.«def».chow.stack_points_quasi_sober
import HodgeAtoms.Nodes.«def».chow.stack_points_scheme
import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_of_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.two_fibre_product_snd_is_representable_with_smooth
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.qcqs_algebraic_space_agreement
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_stack_over_dm_ft
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child4
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.proper_morphism_dm_stacks_points_closed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.closed_substack_inclusion_proper
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.points_map_continuous
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_map_of_scheme_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.generic_fibre_generic_lifts_aux
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.point_trans_public.pointTrans
import HodgeAtoms.Nodes.«def».chow.stack_points_empty_of_no_geometric_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_of_scheme_eq_of_modification
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- The fundamental rational Chow class of a closed substack vanishes in degree `d`
when no integral closed substack has dimension `d` (with `0 ≤ d`): every coefficient
of its fundamental cycle is then zero. -/
theorem closedSubstackFundamentalChowClass_eq_zero_of_forall_dimension_ne
    {K : Type u} [Field K] (X : StackOver (Spec (CommRingCat.of K)))
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (W : ClosedSubstack X.X) (d : ℤ)
    (hdim : ∀ Z : IntegralClosedSubstack X,
      Z.dimension = WithBot.some (Int.toNat d : ℕ∞) → 0 ≤ d → False) :
    closedSubstackFundamentalChowClass X hX W d = 0 := by
  classical
  let α := (closedSubstackFundamentalCycle_existsUnique X hX W d).exists.choose
  have hα : IsClosedSubstackFundamentalCycle X hX W d α :=
    (closedSubstackFundamentalCycle_existsUnique X hX W d).exists.choose_spec
  have hα_zero : α = 0 := by
    ext Z
    apply (hα Z).2
    intro _
    exact (hdim Z.1 Z.2.1 Z.2.2).elim
  change (rationalChowQuotientComparison X hX d).exists.choose
    (Submodule.Quotient.mk α) = 0
  rw [hα_zero]
  simp

/-- Flat pullback along the bundle projection undoes the zero-section Gysin map. -/
theorem rationalChowFlatPullback_rationalChowZeroSectionGysin {K : Type u} [Field K]
    (X : StackOver (Spec (CommRingCat.of K)))
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (r : ℕ) (E : StackFiniteLocallyFreeModule X.X)
    (bundle : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX.1 r E)
    (hV : IsDeligneMumford (⟨bundle.total, bundle.proj.vcomp X.toBase⟩ :
        StackOver (Spec (CommRingCat.of K))).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack
        ⟨bundle.total, bundle.proj.vcomp X.toBase⟩ ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack
        ⟨bundle.total, bundle.proj.vcomp X.toBase⟩)
    (hf : IsFlatMorphismDMStacks (Over.homMk bundle.proj rfl :
      StackOver.Hom (⟨bundle.total, bundle.proj.vcomp X.toBase⟩ :
        StackOver (Spec (CommRingCat.of K))) X).left)
    (hr : IsPureRelativeDimensionDMStacks (Over.homMk bundle.proj rfl :
      StackOver.Hom (⟨bundle.total, bundle.proj.vcomp X.toBase⟩ :
        StackOver (Spec (CommRingCat.of K))) X).left r)
    (d : ℤ)
    (y : rationalChowGroup (⟨bundle.total, bundle.proj.vcomp X.toBase⟩ :
      StackOver (Spec (CommRingCat.of K))).X (d + (r : ℤ))) :
    rationalChowFlatPullback hV hX (Over.homMk bundle.proj rfl) hf r hr d
      (rationalChowZeroSectionGysin X hX r E bundle hV hf hr d y) = y := by
  rw [rationalChowZeroSectionGysin_def, ← LinearEquiv.ofBijective_apply]
  exact LinearEquiv.apply_symm_apply _ y

/-- The zero-section Gysin map undoes flat pullback along the bundle projection. -/
theorem rationalChowZeroSectionGysin_rationalChowFlatPullback {K : Type u} [Field K]
    (X : StackOver (Spec (CommRingCat.of K)))
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (r : ℕ) (E : StackFiniteLocallyFreeModule X.X)
    (bundle : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX.1 r E)
    (hV : IsDeligneMumford (⟨bundle.total, bundle.proj.vcomp X.toBase⟩ :
        StackOver (Spec (CommRingCat.of K))).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack
        ⟨bundle.total, bundle.proj.vcomp X.toBase⟩ ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack
        ⟨bundle.total, bundle.proj.vcomp X.toBase⟩)
    (hf : IsFlatMorphismDMStacks (Over.homMk bundle.proj rfl :
      StackOver.Hom (⟨bundle.total, bundle.proj.vcomp X.toBase⟩ :
        StackOver (Spec (CommRingCat.of K))) X).left)
    (hr : IsPureRelativeDimensionDMStacks (Over.homMk bundle.proj rfl :
      StackOver.Hom (⟨bundle.total, bundle.proj.vcomp X.toBase⟩ :
        StackOver (Spec (CommRingCat.of K))) X).left r)
    (d : ℤ)
    (x : rationalChowGroup X.X d) :
    rationalChowZeroSectionGysin X hX r E bundle hV hf hr d
      (rationalChowFlatPullback hV hX (Over.homMk bundle.proj rfl) hf r hr d x) = x := by
  rw [rationalChowZeroSectionGysin_def,
    ← LinearEquiv.ofBijective_apply
      (rationalChowFlatPullback hV hX (Over.homMk bundle.proj rfl) hf r hr d),
    LinearEquiv.coe_toLinearMap]
  exact LinearEquiv.symm_apply_apply _ x

/-- The chart zero-section class vanishes in degrees above any bound on the
dimensions of integral closed substacks of the total space. -/
theorem coneChartZeroSectionClass_eq_zero_of_gt_of_forall_dimension_le {K : Type u}
    [Field K]
    (X : StackOver (Spec (CommRingCat.of K)))
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (r : ℕ) (M : StackFiniteLocallyFreeModule X.X)
    (bundle : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX.1 r M)
    (hV : IsDeligneMumford (⟨bundle.total, bundle.proj.vcomp X.toBase⟩ :
        StackOver (Spec (CommRingCat.of K))).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack
        ⟨bundle.total, bundle.proj.vcomp X.toBase⟩ ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack
        ⟨bundle.total, bundle.proj.vcomp X.toBase⟩)
    (hf : IsFlatMorphismDMStacks (Over.homMk bundle.proj rfl :
      StackOver.Hom (⟨bundle.total, bundle.proj.vcomp X.toBase⟩ :
        StackOver (Spec (CommRingCat.of K))) X).left)
    (hr : IsPureRelativeDimensionDMStacks (Over.homMk bundle.proj rfl :
      StackOver.Hom (⟨bundle.total, bundle.proj.vcomp X.toBase⟩ :
        StackOver (Spec (CommRingCat.of K))) X).left r)
    (CG : ClosedSubstack bundle.total) (k : ℤ) {n : ℕ}
    (hn : ∀ D : IntegralClosedSubstack ⟨bundle.total, bundle.proj.vcomp X.toBase⟩,
      D.dimension ≤ (n : WithBot ℕ∞))
    (hk : (n : ℤ) < k + (r : ℤ)) :
    coneChartZeroSectionClass X hX r M bundle hV hf hr CG k = 0 := by
  have hfund : closedSubstackFundamentalChowClass
      (⟨bundle.total, bundle.proj.vcomp X.toBase⟩ :
        StackOver (Spec (CommRingCat.of K))) hV CG (k + (r : ℤ)) = 0 := by
    apply closedSubstackFundamentalChowClass_eq_zero_of_forall_dimension_ne
    intro Z hZdim _
    have hle := hn Z
    rw [hZdim] at hle
    have h1 : Int.toNat (k + (r : ℤ)) ≤ n := by exact_mod_cast hle
    have h1z : (Int.toNat (k + (r : ℤ)) : ℤ) ≤ (n : ℤ) := by exact_mod_cast h1
    have h3 : (0 : ℤ) ≤ k + (r : ℤ) :=
      le_trans (Int.natCast_nonneg n) hk.le
    rw [Int.toNat_of_nonneg h3] at h1z
    omega
  change rationalChowZeroSectionGysin X hX r M bundle hV hf hr k
    (closedSubstackFundamentalChowClass _ hV CG (k + (r : ℤ))) = 0
  rw [hfund, map_zero]

/-- The dimensions of integral closed substacks of a separated finite-type
Deligne–Mumford stack over a field are bounded by a natural number: they are
heights of points of the point space, which has the Krull dimension of an affine
étale atlas. -/
theorem exists_integralClosedSubstack_dimension_le {K : Type u} [Field K]
    (X : StackOver (Spec (CommRingCat.of K)))
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X) :
    ∃ n : ℕ, ∀ D : IntegralClosedSubstack X, D.dimension ≤ (n : WithBot ℕ∞) := by
  classical
  have hcontMap : ∀ {A B : StackInGroupoids.{u}} (φ : StackInGroupoids.Hom A B),
      @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology A)
        (dmFiniteTypeProperStacks.pointsTopology B) (stackPointsMap φ) := by
    intro A B φ
    have hEq : stackPointsMap φ = (points_map_continuous φ).choose := by
      funext y
      induction y using Quot.ind with
      | _ a =>
        obtain ⟨S, hS, x⟩ := a
        obtain ⟨s0⟩ : Nonempty S := by
          obtain ⟨K, hK, ⟨e⟩⟩ := hS
          letI := hK.toField
          exact ⟨e.inv ⟨⊥, Ideal.isPrime_bot⟩⟩
        have h1 := (points_map_continuous φ).choose_spec.2 S
          (HodgeAtoms.Stack.pointTrans A.toSchPseudofunctor S x) s0
        rw [dmFiniteTypeProperStacks_pointOfScheme,
          dmFiniteTypeProperStacks_pointOfScheme,
          ← stackPointsMap_ofScheme_comp,
          HodgeAtoms.Stack.aux_hofScheme_pointTrans] at h1
        exact h1.symm
    rw [hEq]
    exact (points_map_continuous φ).choose_spec.1
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points X.X) :=
    dmFiniteTypeProperStacks.pointsTopology X.X
  by_cases hpt : Nonempty (dmFiniteTypeProperStacks.points X.X)
  · have hgeo : Nonempty (GeometricPoint X.X) := by
      by_contra hNo
      have hEmpty := stackPoints_isEmpty_of_not_nonempty_geometricPoint X.X hNo
      exact hEmpty.false hpt.some
    obtain ⟨U, p, hUaff, hUlft, het, hsurj, hd0, hdimle⟩ :=
      exists_affine_etale_atlas_krullDim_le X ⟨hX.1, hX.2.1, hX.2.2⟩ hgeo
    have key : ∀ {U' T' : Scheme.{u}}
        (h : (schemeStack U').toSchPseudofunctor.StrongTrans
          (schemeStack T').toSchPseudofunctor),
        IsRepresentableWith (HoldsViaSome @Flat) h →
        Flat (yoneda.preimage (homOfStrongTrans h)) := by
      intro U' T' h hh
      obtain ⟨R, hR⟩ := hh.2.2 T'
        (Pseudofunctor.StrongTrans.id ((schemeStack T').toSchPseudofunctor))
      obtain ⟨k, hpb⟩ := SpaceRep.exists_isPullback
        (X := TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj U')
        (Y := TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj T') R
      have ht : homOfStrongTrans
          (Pseudofunctor.StrongTrans.id ((schemeStack T').toSchPseudofunctor)) =
          𝟙 (yoneda.obj T') := by
        ext b x
        rfl
      have hi : IsIso (homOfStrongTrans
          (Pseudofunctor.StrongTrans.id ((schemeStack T').toSchPseudofunctor))) := by
        rw [ht]
        infer_instance
      have : IsIso k := hpb.isIso_fst_of_isIso (inst := hi)
      have hk_eq : k ≫ homOfStrongTrans h = R.toBase := by
        calc k ≫ homOfStrongTrans h =
              R.toBase ≫ homOfStrongTrans
                (Pseudofunctor.StrongTrans.id ((schemeStack T').toSchPseudofunctor)) :=
            hpb.w
          _ = R.toBase := by
            rw [ht]
            simp
      obtain ⟨π, hπ⟩ := hR
      have hsome : HoldsViaSome @Flat
          (yoneda.map (yoneda.preimage (homOfStrongTrans h))) := by
        rw [yoneda.map_preimage]
        refine ⟨{ U := π.U
                  a := π.a ≫ k
                  isEtaleAtlas := π.isEtaleAtlas.comp_iso (asIso k) }, ?_⟩
        show Flat (yoneda.preimage ((π.a ≫ k) ≫ homOfStrongTrans h))
        have hcomp : (π.a ≫ k) ≫ homOfStrongTrans h = π.a ≫ R.toBase := by
          rw [Category.assoc, hk_eq]
        rw [hcomp]
        exact hπ
      exact ((scheme_agreement _).2.2.1).mp hsome
    have hflatRep : IsRepresentableWith (HoldsViaSome @Flat) p.left := by
      refine ⟨het.1, het.2.1, fun S s => ?_⟩
      obtain ⟨R, π, hπ⟩ := het.2.2 S s
      refine ⟨R, π, ?_⟩
      have hEt : Etale (yoneda.preimage (π.a ≫ R.toBase)) := hπ
      exact (Etale.iff_flat_and_formallyUnramified.mp hEt).1
    have hflat : IsFlatMorphismDMStacks p.left := by
      intro T t U' q hqE _
      apply key
      have hsndRep : IsRepresentableWith (HoldsViaSome @Flat)
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left t) :=
        twoFibreProductSnd_isRepresentableWith p.left t hflatRep
      refine compositionRepresentable_of_comp ?_ q _ hqE hsndRep
      intro X' Y' Z' k l hk _
      have : Etale k := hk
      exact MorphismProperty.comp_mem (W := @Flat) k l inferInstance inferInstance
    haveI : IsAffine U.left := hUaff
    haveI : LocallyOfFiniteType U.hom := hUlft
    have hX0 : IsDeligneMumford (schemeStack U.left) ∧
        dmFiniteTypeProperStacks.IsSeparatedStack
          ⟨schemeStack U.left, schemeStackMap U.hom⟩ ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack
          ⟨schemeStack U.left, schemeStackMap U.hom⟩ :=
      schemeStackOver_dm_ft U
    haveI : QuasiSober (dmFiniteTypeProperStacks.points X.X) :=
      stackPoints_quasiSober X hX
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points (schemeStack U.left)) :=
      dmFiniteTypeProperStacks.pointsTopology _
    have hgen : @GeneralizingMap _ _
        (dmFiniteTypeProperStacks.pointsTopology (schemeStack U.left))
        (dmFiniteTypeProperStacks.pointsTopology X.X) (stackPointsMap p.left) :=
      flat_morphism_dm_stacks_generalizingMap
        ⟨schemeStack U.left, schemeStackMap U.hom⟩ X hX0 hX p.left hflat
    have hSm : IsRepresentableWith (HoldsViaSome @Smooth) p.left := by
      refine ⟨het.1, het.2.1, fun T t => ?_⟩
      obtain ⟨R, π, hπ⟩ := het.2.2 T t
      have : Etale (yoneda.preimage (π.a ≫ R.toBase)) := hπ
      exact ⟨R, π, inferInstance⟩
    let A : SmoothAtlas X.X.toSchPseudofunctor :=
      { U := U.left
        map := p.left
        isSmooth := hSm
        isSurjective := hsurj }
    have hsurjMap : Function.Surjective (stackPointsMap p.left) := by
      intro y
      obtain ⟨s, hs⟩ := smoothAtlas_pointOfScheme_surjective X.X A y
      refine ⟨dmFiniteTypeProperStacks.pointOfScheme (schemeStack U.left) U.left
        (Pseudofunctor.StrongTrans.id _) s, ?_⟩
      rw [dmFiniteTypeProperStacks_pointOfScheme]
      have h2 : StackPoints.ofScheme
            ((Pseudofunctor.StrongTrans.id
              (schemeStack U.left).toSchPseudofunctor).vcomp p.left) s =
          StackPoints.ofScheme p.left s := by
        rw [StackPoints.ofScheme_eq_ofObj
            ((Pseudofunctor.StrongTrans.id
              (schemeStack U.left).toSchPseudofunctor).vcomp p.left) s,
          StackPoints.ofScheme_eq_ofObj p.left s]
        congr 1
      exact (stackPointsMap_ofScheme_comp _ _ _).trans
        (h2.trans ((dmFiniteTypeProperStacks_pointOfScheme p.left s).symm.trans hs))
    have hkrullU : topologicalKrullDim
        (dmFiniteTypeProperStacks.points (schemeStack U.left)) =
        topologicalKrullDim U.left :=
      (IsHomeomorph.topologicalKrullDim_eq _
        (isHomeomorph_stackPointsOfScheme_id U.left)).symm
    have hkrullX : topologicalKrullDim (dmFiniteTypeProperStacks.points X.X) ≤
        ↑↑(Int.toNat (sSup {m : ℤ | ∃ x : GeometricPoint X.X,
          HasDimensionAt X x m})) :=
      le_trans
        (@GeneralizingMap.topologicalKrullDim_le_of_surjective _ _ _ _ _ _
          hgen (hcontMap p.left) hsurjMap)
        (hkrullU ▸ hdimle)
    refine ⟨Int.toNat (sSup {m : ℤ | ∃ x : GeometricPoint X.X,
      HasDimensionAt X x m}), fun D => ?_⟩
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points D.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology _
    obtain ⟨η, hη⟩ := integral_points_generic D
    have hη' : closure ({η} : Set (dmFiniteTypeProperStacks.points D.W.toStack)) =
        Set.univ := hη
    have hcontD : @Continuous _ _
        (dmFiniteTypeProperStacks.pointsTopology D.W.toStack)
        (dmFiniteTypeProperStacks.pointsTopology X.X) D.W.pointsMap := by
      rw [← ClosedSubstack.stackPointsMap_inclusionOver X D.W]
      exact hcontMap _
    have hproper : IsProperMorphismDMStacks
        (closedSubstack_inherits_stack_properties X D) hX
        (ClosedSubstack.inclusionOver X D.W) :=
      closedSubstack_inclusionOver_isProper hX D.W
        (closedSubstack_inherits_stack_properties X D)
    have hclosedMap := isClosedMap_stackPointsMap_of_isProper
      (closedSubstack_inherits_stack_properties X D) hX
      (ClosedSubstack.inclusionOver X D.W) hproper
    have hgenD : @IsGenericPoint _
        (dmFiniteTypeProperStacks.pointsTopology X.X)
        (D.W.pointsMap η) (Set.range D.W.pointsMap) := by
      rw [isGenericPoint_def]
      apply le_antisymm
      · apply closure_minimal (Set.singleton_subset_iff.mpr (Set.mem_range_self η))
        have hclosed : IsClosed (Set.range D.W.pointsMap) := by
          have h1 : IsClosed (D.W.pointsMap '' Set.univ) := by
            letI : TopologicalSpace (dmFiniteTypeProperStacks.points
                (ClosedSubstack.toStackOver X D.W).toOver.left) :=
              dmFiniteTypeProperStacks.pointsTopology _
            rw [← ClosedSubstack.stackPointsMap_inclusionOver X D.W]
            exact hclosedMap _ isClosed_univ
          rwa [Set.image_univ] at h1
        exact hclosed
      · rintro y ⟨x', rfl⟩
        have hx' : x' ∈ closure ({η} :
            Set (dmFiniteTypeProperStacks.points D.W.toStack)) := by
          rw [hη']
          trivial
        have hsub := image_closure_subset_closure_image hcontD (s := {η})
        rw [Set.image_singleton] at hsub
        exact hsub ⟨x', hx', rfl⟩
    have hdim := strictTransform_dimension_eq_height X hX D (D.W.pointsMap η) hgenD
    rw [hdim]
    exact le_trans (TauCeti.height_le_topologicalKrullDim _) hkrullX
  · refine ⟨0, fun D => ?_⟩
    exfalso
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points D.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology _
    have hne : Nonempty (dmFiniteTypeProperStacks.points D.W.toStack) :=
      D.irreducible.toNonempty
    exact hpt ⟨D.W.pointsMap hne.some⟩

end HodgeAtoms.Stack
