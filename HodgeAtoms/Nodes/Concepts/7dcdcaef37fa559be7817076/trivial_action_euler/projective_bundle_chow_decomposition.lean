module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_complement_geometry
public import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_surjective
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_sequence
public import HodgeAtoms.Nodes.change.localized_trivial_action_betti_generation_step
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_cycle_pushforward_comp_flat_pullback
public import HodgeAtoms.Nodes.«def».chow.eg_pair_pullbacks_bijective.bundle_over_field
public import HodgeAtoms.Nodes.«def».chow.eg_pair_pullbacks_bijective.bundle_proj_flat_over_field
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback_comp_zero
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback.api.rational_chow_flat_pullback_def
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward.api.chow_proper_pushforward_def
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.api
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_is_flat
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_pure_relative_dimension
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_is_separated
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_is_finite_type
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_biprod_unit_rank
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_public.projectiveCompletionGraphMap
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package_public.projectiveCompletionAffineChart
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.total_stack_presheaf_map

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Opposite
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

private theorem pushforward_flatPullback_of_isEquivalence
    {K : Type u} [Field K] {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (e : StackOver.Hom X Y) (heEquiv : e.left.IsFiberwiseEquiv)
    (heProper : IsProperMorphismDMStacks hX hY e)
    (heFlat : IsFlatMorphismDMStacks e.left)
    (hePure : IsPureRelativeDimensionDMStacks e.left 0)
    (k : ℤ) (α : rationalChowGroup Y.X k) :
    rationalChowReindex (X := Y.X) (Int.add_zero k)
      (chowProperPushforward K (k + ((0 : ℕ) : ℤ)) hX hY e heProper
        (rationalChowFlatPullback hX hY e heFlat 0 hePure k α)) = α := by
  classical
  let eYk := (rationalChowQuotientComparison Y hY k).exists.choose
  let eYk0 := (rationalChowQuotientComparison Y hY (k + ((0 : ℕ) : ℤ))).exists.choose
  let eXk0 := (rationalChowQuotientComparison X hX (k + ((0 : ℕ) : ℤ))).exists.choose
  have hcast : ∀ {m n : ℤ} (h : m = n)
      (z : rationalCycleGroupDMStack Y hY.1 hY.2.1 hY.2.2 m ⧸
        rationalEquivalenceSubspace K Y hY m),
      rationalChowReindex (X := Y.X) h
          ((rationalChowQuotientComparison Y hY m).exists.choose z) =
        (rationalChowQuotientComparison Y hY n).exists.choose
          (LinearEquiv.cast (R := ℚ)
            (M := fun d : ℤ => rationalCycleGroupDMStack Y hY.1 hY.2.1 hY.2.2 d ⧸
              rationalEquivalenceSubspace K Y hY d) h z) := by
    intro m n h z
    subst h
    rfl
  have hcastQ : ∀ {a b : ℤ} (h : a = b)
      (y : rationalCycleGroupDMStack Y hY.1 hY.2.1 hY.2.2 a),
      LinearEquiv.cast (R := ℚ)
          (M := fun d : ℤ => rationalCycleGroupDMStack Y hY.1 hY.2.1 hY.2.2 d ⧸
            rationalEquivalenceSubspace K Y hY d) h (Submodule.Quotient.mk y) =
        Submodule.Quotient.mk
          (cast (congrArg (rationalCycleGroupDMStack Y hY.1 hY.2.1 hY.2.2) h) y) := by
    intro a b h y
    subst h
    rfl
  obtain ⟨β, hβ⟩ := Submodule.Quotient.mk_surjective (rationalEquivalenceSubspace K Y hY k)
    (eYk.symm α)
  have hα : eYk (Submodule.Quotient.mk β) = α := by
    rw [hβ]
    exact eYk.apply_symm_apply α
  rw [← hα]
  have hpull : rationalChowFlatPullback hX hY e heFlat 0 hePure k
      (eYk (Submodule.Quotient.mk β)) =
      eXk0 (FlatPullback K hX hY e heFlat 0 hePure k
        (Submodule.Quotient.mk β)) := by
    rw [rationalChowFlatPullback_def]
    dsimp only [eYk, eXk0, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    rw [LinearEquiv.symm_apply_apply]
  rw [hpull]
  have hdesc : rationalEquivalenceSubspace K X hX (k + ((0 : ℕ) : ℤ)) ≤
      (rationalEquivalenceSubspace K Y hY (k + ((0 : ℕ) : ℤ))).comap
        (cyclePushforward hX hY e heProper (k + ((0 : ℕ) : ℤ))) := by
    rw [rationalEquivalenceSubspace_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨W, hW, ν, f, rfl⟩
    exact principal_divisor_pushforward hX hY e heProper (k + ((0 : ℕ) : ℤ)) W hW ν f
  have hpush : chowProperPushforward K (k + ((0 : ℕ) : ℤ)) hX hY e heProper
      (eXk0 (FlatPullback K hX hY e heFlat 0 hePure k
        (Submodule.Quotient.mk β))) =
      eYk0 (Submodule.Quotient.mk
        (cyclePushforward hX hY e heProper (k + ((0 : ℕ) : ℤ))
          (flatPullbackCycleMap hX hY e heFlat 0 hePure
            (flat_pullback_dimension_over_field K hX hY e heFlat 0 hePure) k β))) := by
    rw [chowProperPushforward_def K (k + ((0 : ℕ) : ℤ)) hX hY e heProper]
    dsimp only [eXk0, eYk0]
    apply congrArg (rationalChowQuotientComparison Y hY (k + ((0 : ℕ) : ℤ))).exists.choose
    change (rationalEquivalenceSubspace K X hX (k + ((0 : ℕ) : ℤ))).mapQ
        (rationalEquivalenceSubspace K Y hY (k + ((0 : ℕ) : ℤ)))
        (cyclePushforward hX hY e heProper (k + ((0 : ℕ) : ℤ))) hdesc
        (eXk0.symm (eXk0 (FlatPullback K hX hY e heFlat 0 hePure k
          (Submodule.Quotient.mk β)))) =
      Submodule.Quotient.mk
        (cyclePushforward hX hY e heProper (k + ((0 : ℕ) : ℤ))
          (flatPullbackCycleMap hX hY e heFlat 0 hePure
            (flat_pullback_dimension_over_field K hX hY e heFlat 0 hePure) k β))
    rw [eXk0.symm_apply_apply, FlatPullback_mkQ]
    simp only [Submodule.mapQ_apply]
  rw [hpush]
  change rationalChowReindex (X := Y.X) (Int.add_zero k)
    ((rationalChowQuotientComparison Y hY (k + ((0 : ℕ) : ℤ))).exists.choose
      (Submodule.Quotient.mk
        (cyclePushforward hX hY e heProper (k + ((0 : ℕ) : ℤ))
          (flatPullbackCycleMap hX hY e heFlat 0 hePure
            (flat_pullback_dimension_over_field K hX hY e heFlat 0 hePure) k β)))) =
    (rationalChowQuotientComparison Y hY k).exists.choose (Submodule.Quotient.mk β)
  let cyc := cyclePushforward hX hY e heProper (k + ((0 : ℕ) : ℤ))
    (flatPullbackCycleMap hX hY e heFlat 0 hePure
      (flat_pullback_dimension_over_field K hX hY e heFlat 0 hePure) k β)
  calc
    rationalChowReindex (X := Y.X) (Int.add_zero k)
      ((rationalChowQuotientComparison Y hY (k + ((0 : ℕ) : ℤ))).exists.choose
        (Submodule.Quotient.mk cyc)) =
      (rationalChowQuotientComparison Y hY k).exists.choose
        (LinearEquiv.cast (R := ℚ)
          (M := fun d : ℤ => rationalCycleGroupDMStack Y hY.1 hY.2.1 hY.2.2 d ⧸
            rationalEquivalenceSubspace K Y hY d) (Int.add_zero k)
          (Submodule.Quotient.mk cyc)) :=
      hcast (Int.add_zero k) (Submodule.Quotient.mk cyc)
    _ = (rationalChowQuotientComparison Y hY k).exists.choose
        (Submodule.Quotient.mk
          (cast (congrArg (rationalCycleGroupDMStack Y hY.1 hY.2.1 hY.2.2)
            (Int.add_zero k)) cyc)) :=
      congrArg (rationalChowQuotientComparison Y hY k).exists.choose
        (hcastQ (Int.add_zero k) cyc)
    _ = (rationalChowQuotientComparison Y hY k).exists.choose
        (Submodule.Quotient.mk β) := by
      have hcyc := cyclePushforward_comp_flatPullback_of_isEquivalence hX hY e heEquiv
        heProper heFlat hePure k β
      have hcyc' : cast (congrArg (rationalCycleGroupDMStack Y hY.1 hY.2.1 hY.2.2)
          (Int.add_zero k)) cyc = β := by
        simpa only [Int.add_zero, cyc] using hcyc
      exact congrArg (fun x => (rationalChowQuotientComparison Y hY k).exists.choose
        (Submodule.Quotient.mk x)) hcyc'

private theorem rationalChowFlatPullback_injective_of_isEquivalence
    {K : Type u} [Field K] {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsSeparatedDMFiniteType X) (hY : IsSeparatedDMFiniteType Y)
    (e : StackOver.Hom X Y) (heEquiv : e.left.IsFiberwiseEquiv)
    (heProper : IsProperMorphismDMStacks hX hY e)
    (heFlat : IsFlatMorphismDMStacks e.left)
    (hePure : IsPureRelativeDimensionDMStacks e.left 0)
    (k : ℤ) :
    Function.Injective (rationalChowFlatPullback hX hY e heFlat 0 hePure k) := by
  intro α β h
  have hzero : rationalChowFlatPullback hX hY e heFlat 0 hePure k (α - β) = 0 := by
    rw [map_sub, h, sub_self]
  have hpush := pushforward_flatPullback_of_isEquivalence hX hY e heEquiv heProper
    heFlat hePure k (α - β)
  have hpzero : chowProperPushforward K (k + ((0 : ℕ) : ℤ)) hX hY e heProper
      (rationalChowFlatPullback hX hY e heFlat 0 hePure k (α - β)) = 0 := by
    rw [hzero, map_zero]
  rw [hpzero, map_zero] at hpush
  have hsub : α - β = 0 := hpush.symm
  exact sub_eq_zero.mp hsub

private theorem rationalChowReindex_injective {X : TauCeti.AlgebraicGeometry.StackInGroupoids.{u}}
    {m n : ℤ} (h : m = n) :
    Function.Injective (rationalChowReindex (X := X) h) := by
  subst h
  intro a b hab
  simpa [rationalChowReindex] using hab

/-- Decomposition of every rational Chow class on the projective completion
`P_X(E ⊕ O_X)` of a constant-rank bundle `E` over `X`: it is the flat pullback of a
class on `X` together with the proper pushforward of a class on the hyperplane at
infinity `P_X(E)`. In particular, for the trivial rank-`n` bundle on `X`, this is the
decomposition on `P_X(O^{n+1})` with hyperplane `P_X(O^n)`. -/
@[blueprint "projectiveBundle_chow_decomposition"]
theorem projectiveBundle_chow_decomposition
    {K : Type u} [Field K] (X : StackOver (Spec (CommRingCat.of K)))
    (hX : IsSeparatedDMFiniteType X)
    (r : ℕ) (E : StackFiniteLocallyFreeModule X.X)
    (hE : ∀ (x : X.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (E.pullback x).rank t = r)
    (bundle : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX.1 r E)
    (k : ℤ) :
    let P : StackOver (Spec (CommRingCat.of K)) :=
      (projectiveCompletionProjPair X hX.1 E bundle.rank_eq).1
    let q : StackOver.Hom P X :=
      (projectiveCompletionProjPair X hX.1 E bundle.rank_eq).2
    let hP : IsSeparatedDMFiniteType P :=
      ⟨stackProjectiveBundle_isDeligneMumford hX.1 _ _,
        HodgeAtoms.stackProjectiveBundle_isSeparated hX.1 hX.2.1 _ _,
        stackProjectiveBundle_isFiniteType hX.1 hX.2.2 _ _⟩
    ∃ (hqflat : IsFlatMorphismDMStacks q.left)
      (hqpure : IsPureRelativeDimensionDMStacks q.left r),
      ∀ (x : rationalChowGroup P.X (k + (r : ℤ))),
        ∃ (H : ClosedSubstack P.X)
          (hH : IsSeparatedDMFiniteType (H.toStackOver P))
          (_hU : IsSeparatedDMFiniteType (H.openComplement P).1)
          (hi : IsProperMorphismDMStacks hH hP (H.inclusionOver P))
          (_hj : IsFlatMorphismDMStacks (H.openComplement P).2.left)
          (_hjdim : IsPureRelativeDimensionDMStacks (H.openComplement P).2.left 0)
          (a : rationalChowGroup X.X k)
          (b : rationalChowGroup (H.toStackOver P).X (k + (r : ℤ))),
          (∀ (T : Scheme.{u}) (y : P.X.toSchPseudofunctor.obj (.mk (op T))),
            H.objects.prop (.mk (op T)) y ↔
              projectiveCompletionCoordAAtPoint X hX.1 E bundle.rank_eq ⟨T, y⟩ = 0) ∧
          x = rationalChowFlatPullback hP hX q hqflat r hqpure k a
              + chowProperPushforward K (k + (r : ℤ)) hH hP
                (H.inclusionOver P) hi b := by
  intro P q hP
  have hqflat : IsFlatMorphismDMStacks q.left := by
    simp only [P, q, projectiveCompletionProjPair, stackProjectiveBundle_snd]
    exact stackProjectiveBundle_isFlat hX.1
      (stackFiniteLocallyFree_toEtale (projectiveCompletionBundle X E))
      (stackFiniteLocallyFree_toEtale_hasRank hX.1
        (projectiveCompletionBundle X E) (r + 1)
        (stackFiniteLocallyFree_biprod_unit_rank E hE))
  have hqpure : IsPureRelativeDimensionDMStacks q.left r := by
    simpa only [P, q, projectiveCompletionProjPair, stackProjectiveBundle,
      stackProjectiveBundle_snd, Nat.succ_sub_one] using
      stackProjectiveBundle_isPureRelativeDimension hX.1
        (stackFiniteLocallyFree_toEtale (projectiveCompletionBundle X E))
        (Nat.succ_pos r)
        (stackFiniteLocallyFree_toEtale_hasRank hX.1
          (projectiveCompletionBundle X E) (r + 1)
          (stackFiniteLocallyFree_biprod_unit_rank E hE))
  have hPtriple : IsDeligneMumford P.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack P ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack P := hP
  refine ⟨hqflat, hqpure, ?_⟩
  intro x
  let V : StackOver (Spec (CommRingCat.of K)) :=
    ⟨bundle.total, bundle.proj.vcomp X.toBase⟩
  let π : StackOver.Hom V X := HodgeAtoms.Stack.bundleProj hX.1 bundle
  have hV : IsSeparatedDMFiniteType V := by
    simpa only [V, bundleTotalSpace] using
      bundleTotalSpace_isSeparatedDMFiniteType_overBase X hX r E bundle
  have hπ := bundleProjection_flatPureRelativeDimension_overBase X hX r E bundle
  have hπflat : IsFlatMorphismDMStacks π.left := by
    simpa only [π, bundleProj, bundleTotalSpace] using hπ.1
  have hπpure : IsPureRelativeDimensionDMStacks π.left r := by
    simpa only [π, bundleProj, bundleTotalSpace] using hπ.2
  obtain ⟨H, hH, hU, eV, hHcoord, heVEquiv, heVFlat, heVDim0, heVProper,
    heVcomp, _section⟩ :=
    projectiveCompletionChartComplementGeometry X hX r E bundle hV
  let j : StackOver.Hom (H.openComplement P).1 P := (H.openComplement P).2
  obtain ⟨_hZloc, _hUloc, hi, hj, hjdim, _hrep, _hexact⟩ :=
    chowLocalizationSequence P H hPtriple
  have hH' : IsSeparatedDMFiniteType (H.toStackOver P) := hH
  have hU' : IsSeparatedDMFiniteType (H.openComplement P).1 := hU
  -- The chart morphism `J = eV ≫ j : V ⟶ P`.
  let J : StackOver.Hom V P := Over.homMk (eV.left ≫ j.left)
    (by rw [Category.assoc, Over.w j, Over.w eV]; rfl)
  obtain ⟨hJflat0, hJdim0, hJcomp0⟩ :=
    rationalChowFlatPullback_comp_zero hV hU hP eV j heVFlat hj 0 heVDim0 hjdim
  have hJflat : IsFlatMorphismDMStacks J.left := hJflat0
  have hJdim : IsPureRelativeDimensionDMStacks J.left 0 := hJdim0
  have hJcomp : ∀ (k' : ℤ) (z : rationalChowGroup P.X k'),
      rationalChowFlatPullback hV hP J hJflat 0 hJdim k' z =
        rationalChowReindex (X := V.X) (Int.add_zero (k' + ((0 : ℕ) : ℤ)))
          (rationalChowFlatPullback hV hU eV heVFlat 0 heVDim0 (k' + ((0 : ℕ) : ℤ))
            (rationalChowFlatPullback hU hP j hj 0 hjdim k' z)) := hJcomp0
  -- Compare `J` with the graph map followed by the chart inclusion.
  have hJleft_geom : J.left =
      (projectiveCompletionGraphMap X hX.1 E bundle.rank_eq bundle).left ≫
        (projectiveCompletionAffineChartIncl X hX.1 E bundle.rank_eq).left := heVcomp
  have hChartQ : (projectiveCompletionAffineChartIncl X hX.1 E bundle.rank_eq).left ≫ q.left =
      totalStackProj (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1}
        (projectiveCompletionAffineChartSections X hX.1 E bundle.rank_eq).toFunctor) := by
    have h := totalStackPresheafLift_proj
      (p := totalStackProj (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1}
        (projectiveCompletionAffineChartSections X hX.1 E bundle.rank_eq).toFunctor))
      (F := stackProjectiveBundleSections hX.1
        (stackFiniteLocallyFree_toEtale (projectiveCompletionBundle X E))
        (stackFiniteLocallyFree_toEtale_hasRank hX.1 (projectiveCompletionBundle X E) (r + 1)
          (stackFiniteLocallyFree_biprod_unit_rank E hE)))
      (s := fun y =>
        (projectiveCompletionAffineChartSectionsIncl X hX.1 E bundle.rank_eq).app
          (op ⟨y.base, y.fiber.base⟩) y.fiber.fiber.down.as)
      (hs := fun f =>
        totalStackPresheafMap_natural
          (projectiveCompletionAffineChartSectionsIncl X hX.1 E bundle.rank_eq) f)
    dsimp only [q, projectiveCompletionProjPair, stackProjectiveBundle_snd,
      stackProjectiveBundleProj, projectiveCompletionAffineChartIncl,
      totalStackPresheafMap] at h ⊢
    exact h
  have hGraphProj :
      (projectiveCompletionGraphMap X hX.1 E bundle.rank_eq bundle).left ≫
        totalStackProj (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1}
          (projectiveCompletionAffineChartSections X hX.1 E bundle.rank_eq).toFunctor) =
        bundle.proj := by
    have h := totalStackPresheafLift_proj
      (p := bundle.proj)
      (F := (projectiveCompletionAffineChartSections X hX.1 E bundle.rank_eq).toFunctor)
      (s := fun v =>
        ⟨projectiveCompletionGraphSection X hX.1 E bundle.rank_eq bundle v,
          projectiveCompletionGraphSection_mem_affineChart X hX.1 E bundle.rank_eq bundle v⟩)
      (hs := fun f =>
        projectiveCompletionGraphSection_natural X hX.1 E bundle.rank_eq bundle f)
    dsimp only [projectiveCompletionGraphMap] at h ⊢
    exact h
  have hJqleft : J.left ≫ q.left = bundle.proj := by
    rw [hJleft_geom, Category.assoc, hChartQ, hGraphProj]
  -- The composite `J ≫ q` is the bundle projection.
  let Jq : StackOver.Hom V X := Over.homMk (J.left ≫ q.left)
    (by rw [Category.assoc, Over.w q, Over.w J])
  have hJqeq : Jq = π := by
    apply CategoryTheory.Over.OverMorphism.ext
    exact hJqleft
  obtain ⟨hJqflat0, hJqdim0, hJqcomp0⟩ :=
    rationalChowFlatPullback_comp_zero hV hP hX J q hJflat hqflat r hJdim hqpure
  have hJqflat : IsFlatMorphismDMStacks Jq.left := hJqflat0
  have hJqdim : IsPureRelativeDimensionDMStacks Jq.left r := hJqdim0
  have hJqcomp : ∀ (k' : ℤ) (z : rationalChowGroup X.X k'),
      rationalChowFlatPullback hV hX Jq hJqflat r hJqdim k' z =
        rationalChowReindex (X := V.X) (Int.add_zero (k' + (r : ℤ)))
          (rationalChowFlatPullback hV hP J hJflat 0 hJdim (k' + (r : ℤ))
            (rationalChowFlatPullback hP hX q hqflat r hqpure k' z)) := hJqcomp0
  -- Lift the chart pullback of `x` along the bundle projection.
  let eX := (rationalChowQuotientComparison X hX k).exists.choose
  let eVc := (rationalChowQuotientComparison V hV (k + (r : ℤ))).exists.choose
  let y : rationalChowGroup V.X (k + (r : ℤ)) :=
    rationalChowReindex (X := V.X) (Int.add_zero (k + (r : ℤ)))
      (rationalChowFlatPullback hV hP J hJflat 0 hJdim (k + (r : ℤ)) x)
  have hsurj := vectorBundleFlatPullbackSurjective X hX r E bundle hV hπflat hπpure k
  obtain ⟨q0, hq0⟩ := hsurj (eVc.symm y)
  let a : rationalChowGroup X.X k := eX q0
  have hπa : rationalChowFlatPullback hV hX π hπflat r hπpure k a = y := by
    have hpullπ := rationalChowFlatPullback_def hV hX π hπflat r hπpure k
    rw [hpullπ]
    change eVc (FlatPullback K hV hX π hπflat r hπpure k (eX.symm a)) = y
    rw [show eX.symm a = q0 from LinearEquiv.symm_apply_apply eX q0]
    dsimp only [π, bundleProj]
    rw [hq0]
    exact eVc.apply_symm_apply y
  have hJqapply : rationalChowFlatPullback hV hX Jq hJqflat r hJqdim k a =
      rationalChowFlatPullback hV hX π hπflat r hπpure k a := by
    simp only [hJqeq]
  have hqpart : rationalChowReindex (X := V.X) (Int.add_zero (k + (r : ℤ)))
      (rationalChowFlatPullback hV hP J hJflat 0 hJdim (k + (r : ℤ))
        (rationalChowFlatPullback hP hX q hqflat r hqpure k a)) = y := by
    rw [← hJqcomp k a, hJqapply, hπa]
  -- The difference pulls back to zero on the open complement.
  have hdiffJ : rationalChowFlatPullback hV hP J hJflat 0 hJdim (k + (r : ℤ))
      (x - rationalChowFlatPullback hP hX q hqflat r hqpure k a) = 0 := by
    apply rationalChowReindex_injective (X := V.X) (Int.add_zero (k + (r : ℤ)))
    simp only [map_sub, map_zero, hqpart, y]
    exact sub_self _
  have hEVzero : rationalChowFlatPullback hV hU eV heVFlat 0 heVDim0
      ((k + (r : ℤ)) + ((0 : ℕ) : ℤ))
      (rationalChowFlatPullback hU hP j hj 0 hjdim (k + (r : ℤ))
        (x - rationalChowFlatPullback hP hX q hqflat r hqpure k a)) = 0 := by
    apply rationalChowReindex_injective (X := V.X)
      (Int.add_zero ((k + (r : ℤ)) + ((0 : ℕ) : ℤ)))
    rw [map_zero, ← hJcomp (k + (r : ℤ))]
    exact hdiffJ
  have hdiffj : rationalChowFlatPullback hU hP j hj 0 hjdim (k + (r : ℤ))
      (x - rationalChowFlatPullback hP hX q hqflat r hqpure k a) = 0 := by
    apply rationalChowFlatPullback_injective_of_isEquivalence hV hU eV heVEquiv
      heVProper heVFlat heVDim0 ((k + (r : ℤ)) + ((0 : ℕ) : ℤ))
    rw [map_zero]
    exact hEVzero
  obtain ⟨b, hb⟩ := exists_chowProperPushforward_of_openComplement_eq_zero P H hPtriple
    hH' hU' hi hj hjdim (k + (r : ℤ))
    (x - rationalChowFlatPullback hP hX q hqflat r hqpure k a) hdiffj
  refine ⟨H, hH, hU, hi, hj, hjdim, a, b, hHcoord, ?_⟩
  have hb' : chowProperPushforward K (k + (r : ℤ)) hH hP
      (H.inclusionOver P) hi b =
      x - rationalChowFlatPullback hP hX q hqflat r hqpure k a := hb
  have hx : x = chowProperPushforward K (k + (r : ℤ)) hH hP
      (H.inclusionOver P) hi b +
      rationalChowFlatPullback hP hX q hqflat r hqpure k a :=
    sub_eq_iff_eq_add.mp hb'.symm
  rw [hx]
  exact add_comm (chowProperPushforward K (k + (r : ℤ)) hH hP
    (H.inclusionOver P) hi b)
    (rationalChowFlatPullback hP hX q hqflat r hqpure k a)

end HodgeAtoms.Stack
