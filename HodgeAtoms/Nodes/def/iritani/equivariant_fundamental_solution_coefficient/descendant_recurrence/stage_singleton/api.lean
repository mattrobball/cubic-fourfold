module

public import HodgeAtoms.Nodes.Concepts.is_geometric_stable_map_borel_stage
public import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.borel_stage_restriction
public import HodgeAtoms.Nodes.change.virtual_borel_pushforward.dual_cap_projection
public import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.descendant_recurrence.stack_line_nat_pow
public import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.descendant_recurrence.stack_line_nat_pow.api
public import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.descendant_recurrence.chern_word_ops
public import HodgeAtoms.Nodes.«def».chow.torus_character_line
public import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».moving_weight_bundle.rank
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.etale_module_has_rank_one_is_invertible
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale_hasRank
public import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.etale_retraction_bridge
public import HodgeAtoms.Nodes.Concepts.is_algebraic_associated_bundle
public import HodgeAtoms.Nodes.Concepts.borel_associated_bundle_chart
public import HodgeAtoms.Nodes.change.geometric_borel_evaluation_projections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class.complex_integral_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class
import all HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient
import all HodgeAtoms.Nodes.change.finite_borel_descendant_stage_reindex
import all HodgeAtoms.Nodes.Concepts.is_geometric_stable_map_borel_stage
import all HodgeAtoms.Nodes.Concepts.is_stable_map_associated_borel_stage
import all HodgeAtoms.Nodes.Concepts.stable_map_finite_borel_stage
import all HodgeAtoms.Nodes.Concepts.is_algebraic_associated_bundle
import all HodgeAtoms.Nodes.Concepts.borel_associated_bundle_chart
import all HodgeAtoms.Nodes.change.geometric_borel_evaluation_projections
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.descendant_recurrence.stage_singleton_helpers
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.stage_lambda_chow_bridge
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.stage_eval_comparison
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.associated_bundle_properties
import HodgeAtoms.Nodes.«def».chow.good_pair_quotient_smooth
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.mixed_stage_bridge.api
import HodgeAtoms.Nodes.Concepts.«7dcdcaef37fa559be7817076».trivial_action_euler.mixed_stage_proj_product_bridge
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part1.commutativity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_line_bundle_first_chern_class_pullback
import HodgeAtoms.Nodes.«def».general_analytic_line_bundle_of_invertible_sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class.complex_integral_class.api
import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient.degree.api
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Descent
import Other.AlgebraicGeometry.ComplexPoint.ProjectiveSecondCountable
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory Limits MonoidalCategory
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped BigOperators MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- Smoothness, analytic topology, and complex first Chern class identification for the
`n`-fold associated-bundle fibre product over the base quotient of a standard stable pair. -/
theorem IsGeometricStableMapBorelStage.stage_base_chern_eq
    (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over]
    [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (n s : ℕ) (jIdx dIdx : ℤ) (hjc : dIdx - jIdx < ((s + 1 : ℕ) : ℤ))
    (Yb : Over (mkStandardStablePair (k := ℂ) (r := 1) jIdx dIdx (s + 1) hjc).pair.quotient.left)
    (eB : ComplexPoint (mkStandardStablePair (k := ℂ) (r := 1) jIdx dIdx (s + 1) hjc).pair.quotient ≃ₜ
      borelApproximation PUnit s)
    (eY : ComplexPoint ((Over.map (mkStandardStablePair (k := ℂ) (r := 1) jIdx dIdx (s + 1) hjc).pair.quotient.hom).obj Yb) ≃ₜ
      borelApproximation (ComplexPoint Y.over) s)
    (coordinates : ComplexPoint (mkStandardStablePair (k := ℂ) (r := 1) jIdx dIdx (s + 1) hjc).pair.torsorObject.E ≃ₜ
      (Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)))
    (labels : ULift.{0} (Fin (mkStandardStablePair (k := ℂ) (r := 1) jIdx dIdx (s + 1) hjc).pair.dimension) ≃
      ULift.{0} (Fin 1) × ULift.{0} (Fin (s + 1)))
    (cover : (mkStandardStablePair (k := ℂ) (r := 1) jIdx dIdx (s + 1) hjc).pair.torsorObject.E ⊗ Y.over ⟶
      (Over.map (mkStandardStablePair (k := ℂ) (r := 1) jIdx dIdx (s + 1) hjc).pair.quotient.hom).obj Yb)
    (hdim : (mkStandardStablePair (k := ℂ) (r := 1) jIdx dIdx (s + 1) hjc).pair.dimension = s + 1)
    (hcoord :
      let a := mkStandardStablePair (k := ℂ) (r := 1) jIdx dIdx (s + 1) hjc
      letI := a.pair.action
      ∀ u : ComplexPoint a.pair.torsorObject.E, ∀ j : Fin (s + 1),
        (coordinates u).val j = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
          ((u ≫ a.pair.openTorsor.eps).left.appTop
            (AffineSpace.coord S (labels.symm (⟨0⟩, ⟨j⟩)))))
    (hchart : BorelAssociatedBundleChart s
      (mkStandardStablePair (k := ℂ) (r := 1) jIdx dIdx (s + 1) hjc).pair.torsorObject.E Y.over
      (mkStandardStablePair (k := ℂ) (r := 1) jIdx dIdx (s + 1) hjc).pair.quotient Yb
      (mkStandardStablePair (k := ℂ) (r := 1) jIdx dIdx (s + 1) hjc).pair.torsorObject.π
      cover coordinates eB eY)
    (actX : (T).X ⊗ Y.over ⟶ Y.over)
    (hAlg : let a := mkStandardStablePair (k := ℂ) (r := 1) jIdx dIdx (s + 1) hjc
      letI := a.pair.action
      IsAlgebraicAssociatedBundle (ModObj.smul (M := (T).X) (X := a.pair.torsorObject.E))
        actX a.pair.torsorObject.π Yb cover)
    [hInt : AlgebraicGeometry.IsIntegral
      ((Over.map (mkStandardStablePair (k := ℂ) (r := 1) jIdx dIdx (s + 1) hjc).pair.quotient.hom).obj
        (∏ᶜ fun _ : Fin n => Yb)).left]
    [_hNoeth : IsLocallyNoetherian
      ((Over.map (mkStandardStablePair (k := ℂ) (r := 1) jIdx dIdx (s + 1) hjc).pair.quotient.hom).obj
        (∏ᶜ fun _ : Fin n => Yb)).left]
    [hProj : IsProjective
      ((Over.map (mkStandardStablePair (k := ℂ) (r := 1) jIdx dIdx (s + 1) hjc).pair.quotient.hom).obj
        (∏ᶜ fun _ : Fin n => Yb)).hom] :
    let a := mkStandardStablePair (k := ℂ) (r := 1) jIdx dIdx (s + 1) hjc
    let split := (splitTorusOverSpecIso ℂ (ULift.{0} (Fin 1))).symm
    let B := a.pair.quotient
    let P_prod := ∏ᶜ (fun _ : Fin n => Yb)
    let P_sch : Over S := (Over.map B.hom).obj P_prod
    let E_B : StackFiniteLocallyFreeModule (schemeStack B.left) :=
      stackFiniteLocallyFree_pullback a.classifying.left
        (torusCharacterLine split (Finsupp.single ⟨0⟩ 1))
    let idB : (schemeStack B.left).toSchPseudofunctor.CoGrothendieck := ⟨B.left, ⟨⟨𝟙 B.left⟩⟩⟩
    let L_B : InvertibleSheaf B.left :=
      ⟨(E_B.pullback idB).obj,
        (FiniteLocallyFreeSheaf.isInvertible_iff_forall_rank_eq_one _).mpr
          (stackFiniteLocallyFree_pullback_rank a.classifying.left _ 1
            (torusCharacterLine_rank (k := ℂ) (r := 1) (Finsupp.single ⟨0⟩ 1)) idB)⟩
    let L_P : InvertibleSheaf P_sch.left := (InvertibleSheaf.pullback P_prod.hom).obj L_B
    let dP := n * TopologicalSpace.dim Y.over.left + s
    let lamB : (TopCat.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)
        (borelApproximation PUnit.{1} s) 2 : Type) :=
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
        (TopCat.ofHom (finiteModelProjectiveProjection PUnit.{1} s)) 2).hom (weightOneChernClass s)
    let pTop : TopCat.of (ComplexPoint P_sch) ⟶ borelApproximation PUnit.{1} s :=
      (geometricBorelEvaluationProjections s n B Yb eB eY).1
    ∃ (hPsmooth : SmoothOfRelativeDimension dP P_sch.hom)
      (hPt2 : T2Space (ComplexPoint P_sch))
      (hPsc : SecondCountableTopology (ComplexPoint P_sch)),
      letI := hPsmooth
      letI := hPt2
      letI := hPsc
      complexIntegralClass (TopCat.of (ComplexPoint P_sch)) 2
        (algebraicLineBundleFirstChernClass P_sch dP L_P) =
        (TopCat.singularCohomologyMap pTop 2).hom lamB := by
  intro a split B P_prod P_sch E_B idB L_B L_P dP lamB pTop
  have hBsmooth : SmoothOfRelativeDimension s B.hom := by
    have hb' := pair_quotient_smoothOfRelativeDimension 1 a
    rw [hdim, Nat.add_sub_cancel] at hb'
    exact hb'
  have hBproj : IsProjective B.hom :=
    mkStandardStablePair_quotient_isProjective 1 jIdx dIdx (s + 1) hjc
  have hBt2 : T2Space (ComplexPoint B) := inferInstance
  have hBsc : SecondCountableTopology (ComplexPoint B) :=
    generalAnalyticLineBundle_finite_type_second_countable B
  let mY := TopologicalSpace.dim Y.over.left
  have hYbsmooth : SmoothOfRelativeDimension mY Yb.hom := by
    have : IsZariskiLocalAtTarget (@SmoothOfRelativeDimension mY) :=
      HasRingHomProperty.instIsZariskiLocalAtTarget (P := @SmoothOfRelativeDimension mY)
        (Q := RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension mY))
    have : MorphismProperty.DescendsAlong (@SmoothOfRelativeDimension mY)
        (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation) :=
      MorphismProperty.descendsAlong_surjective_inf_flat_inf_locallyOfFinitePresentation _
    exact MorphismProperty.of_isPullback_of_descendsAlong (P := @SmoothOfRelativeDimension mY)
      (Q := @Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation)
      ((Over.forget S).map_isPullback hAlg.1.flip)
      ⟨⟨a.pair.torsorObject.isTorsor.isSurjective, a.pair.torsorObject.isTorsor.isFlat⟩,
        a.pair.torsorObject.isTorsor.locallyOfFinitePresentation⟩
      (inferInstance : SmoothOfRelativeDimension mY
        (pullback.fst a.pair.torsorObject.E.hom Y.over.hom))
  have hPprodsmooth : SmoothOfRelativeDimension (n * mY) P_prod.hom :=
    smoothOfRelativeDimension_pi_over Yb mY n
  have hPsmooth : SmoothOfRelativeDimension dP P_sch.hom :=
    smoothOfRelativeDimension_comp (n * mY) s P_prod.hom B.hom
  have hPsmooth' : Smooth P_sch.hom := SmoothOfRelativeDimension.smooth dP P_sch.hom
  have hPt2 : T2Space (ComplexPoint P_sch) := inferInstance
  have hPsc : SecondCountableTopology (ComplexPoint P_sch) :=
    ComplexPoint.secondCountableTopology P_sch
  let pOver : P_sch ⟶ B := Over.homMk P_prod.hom rfl
  have hpTop_eq : pTop =
      TopCat.ofHom (Point.continuousMap pOver) ≫ TopCat.ofHom eB.toContinuousMap := by
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro x
    rfl
  refine ⟨hPsmooth, hPt2, hPsc, ?_⟩
  change complexIntegralClass (TopCat.of (ComplexPoint P_sch)) 2
    (algebraicLineBundleFirstChernClass P_sch dP ((InvertibleSheaf.pullback pOver.left).obj L_B)) =
    (TopCat.singularCohomologyMap pTop 2).hom lamB
  rw [← algebraicLineBundleFirstChernClass_pullback P_sch B dP s pOver L_B,
    ← complexIntegralClass_singularCohomologyMap (TopCat.ofHom (Point.continuousMap pOver)) 2]
  have hBchern := standardPair_characterLine_firstChern_eq_weightOne s jIdx dIdx hjc
    eB coordinates labels hcoord (fun u => (hchart.2 u).1) L_B ⟨Iso.refl _⟩
  rw [hBchern, hpTop_eq]
  simp only [TopCat.singularCohomologyMap_comp_apply, lamB]

/-- On a single geometrically marked finite Borel stage, a word of mixed cotangent and character
lines annihilating all rational Chow groups of tests over the torus quotient induces the
corresponding homogeneous relation between the stage's descendant coefficients. -/
theorem IsGeometricStableMapBorelStage.singleton_relation_of_word
    (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over]
    [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (n : ℕ) (hn : 0 < n) (d : effectiveNumericalCurveClasses Y.structureMap)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (s : ℕ)
    (stage : FiniteBorelDescendantStage PUnit.{1} n s (2 * s)
      (borelApproximation (ComplexPoint Y.over) s) (borelApproximation PUnit.{1} s))
    (h : IsGeometricStableMapBorelStage Y n β s stage)
    (w : List ({m : ℕ // 0 < m} × ℤ))
    (c : ℕ → ℚ)
    (hcExp : ∀ {M : ℤ → Type 1} [∀ t, AddCommGroup (M t)] [∀ t, Module ℚ (M t)]
      (ψ Λ : ∀ t : ℤ, M t →ₗ[ℚ] M (t - 1))
      (_hcomm : ∀ (t : ℤ) (x : M t), ψ (t - 1) (Λ t x) = Λ (t - 1) (ψ t x))
      (t : ℤ) (x : M t),
      let stepψ : (Σ t, M t) → (Σ t, M t) := fun p => ⟨p.1 - 1, ψ p.1 p.2⟩
      let stepΛ : (Σ t, M t) → (Σ t, M t) := fun p => ⟨p.1 - 1, Λ p.1 p.2⟩
      let stepOp : ({m : ℕ // 0 < m} × ℤ) → (Σ t, M t) → (Σ t, M t) :=
        fun r p => ⟨p.1 - 1, (r.1.1 : ℚ) • ψ p.1 p.2 - (r.2 : ℚ) • Λ p.1 p.2⟩
      (w.foldr stepOp ⟨t, x⟩).2 = 0 →
        ∑ j ∈ Finset.range (w.length + 1),
          c j • (DirectSum.of M (stepΛ^[w.length - j] (stepψ^[j] ⟨t, x⟩)).1
            (stepΛ^[w.length - j] (stepψ^[j] ⟨t, x⟩)).2) = 0)
    (hw :
      let hT : IsSplitTorusOver T :=
        ⟨ULift (Fin 1), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
      let split := (splitTorusOverSpecIso ℂ (ULift.{0} (Fin 1))).symm
      let X₀ := stableMapEquivariantChowStack Y T hT n β (𝟙 T)
      let Q := (stackActionQuotient T X₀.stack X₀.action).X
      let q := stackActionQuotientForget T X₀.stack X₀.action
      ∀ (P : StackFiniteLocallyFreeModule Q)
        (hPL : IsStableMapQuotientMarkedLine Y T hT n β (𝟙 T) ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ P),
        let L : {m : ℕ // 0 < m} × ℤ → StackFiniteLocallyFreeModule Q := fun r =>
          stackFiniteLocallyFree_tensor (stackLineNatPow P r.1.1)
            (stackFiniteLocallyFree_pullback q.left
              (torusCharacterLine split (Finsupp.single ⟨0⟩ (-r.2))))
        let cap := fun (X : StackOver S) (hX : IsSeparatedDMFiniteType X)
            (g : StackInGroupoids.Hom X.X Q) (r : {m : ℕ // 0 < m} × ℤ)
            (x : Σ m : ℤ, rationalChowGroup X.X m) =>
          let M := stackFiniteLocallyFree_pullback g (L r)
          letI := etaleModuleHasRank_one_isInvertible _
            (stackFiniteLocallyFree_toEtale_hasRank hX.1 M 1
              (stackFiniteLocallyFree_pullback_rank g (L r) 1
                (stackFiniteLocallyFree_tensor_rank_one _ _ 1
                  (stackLineNatPow_rank_one P
                    (isStableMapQuotientMarkedLine_rank_one Y T hT n β (𝟙 T) _ P hPL) r.1.1)
                  (stackFiniteLocallyFree_pullback_rank q.left _ 1
                    (torusCharacterLine_rank (k := ℂ) (r := 1) (Finsupp.single ⟨0⟩ (-r.2)))))))
          (⟨x.1 - 1, firstChernChowOperation X hX (stackFiniteLocallyFree_toEtale M) x.1 x.2⟩ :
            Σ m : ℤ, rationalChowGroup X.X m)
        ∀ (X : StackOver S) (hX : IsSeparatedDMFiniteType X)
          (g : StackInGroupoids.Hom X.X Q) (x : Σ m : ℤ, rationalChowGroup X.X m),
          (w.foldr (cap X hX g) x).2 = 0)
    (v : Fin n → BorelCohomologyRing (ComplexPoint Y.over) ℂ) (k : ℕ) :
    ∑ j ∈ Finset.range (w.length + 1), (c j : ℂ) •
      ((borelStageRestriction PUnit.{1} s (borelLambda PUnit.{1} ℂ)) ^ (w.length - j) *
        cohomologyInvTotal (finiteBorelDescendantCoefficient d (Finset.univ : Finset PUnit.{1})
          (fun _ => d) (fun _ => True) (by intro z; simp)
          (stage.reindex (fun _ : ↥(Finset.univ : Finset PUnit.{1}) => PUnit.unit))
          (fun i => borelStageRestriction (ComplexPoint Y.over) s (v i))
          (fun i => if i.val + 1 = n then k + j else 0))) = 0 := by
  classical
  by_cases hunst : d = 0 ∧ n < 3
  · refine Finset.sum_eq_zero fun j _ => ?_
    rw [finiteBorelDescendantCoefficient_eq_zero_of_unstable d _ _ _ _
      (stage.reindex (fun _ : ↥(Finset.univ : Finset PUnit.{1}) => PUnit.unit)) _ _ hunst,
      map_zero, mul_zero, smul_zero]
  let hT : IsSplitTorusOver T :=
    ⟨ULift (Fin 1), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
  let split := (splitTorusOverSpecIso ℂ (ULift.{0} (Fin 1))).symm
  let X₀ := stableMapEquivariantChowStack Y T hT n β (𝟙 T)
  let M₀ := X₀.toStackOver
  let Q := (stackActionQuotient T X₀.stack X₀.action).X
  let q := stackActionQuotientForget T X₀.stack X₀.action
  let jIdx := M₀.chowDimension + 1
  have hjc : M₀.chowDimension - jIdx < ((s + 1 : ℕ) : ℤ) := by dsimp [jIdx]; omega
  let a := mkStandardStablePair (k := ℂ) (r := 1) jIdx M₀.chowDimension (s + 1) hjc
  obtain ⟨-, _, _, _, r₁, r₀, A, H, _, _, _, _, hdim, hB, H', _, hSA⟩ := h
  obtain ⟨-, Yb, eB, eY, coordinates, labels, cover, rep, yr, hcoord, hchart, hAlg, hMix,
    hInt, hNoeth, hProj, hFT, hP, br, ev, marks, lines, inv, hstage⟩ := hSA
  have := stage.hausdorff
  have := stage.compact
  let _ := stage.charts
  let B := a.pair.quotient
  let P_prod := ∏ᶜ (fun _ : Fin n => Yb)
  let P_sch : Over S := (Over.map B.hom).obj P_prod
  let M := a.mixed q
  let hM : IsSeparatedDMFiniteType M := (X₀.comparisons jIdx).mixedDM a
  let g : StackInGroupoids.Hom M.X Q := (a.toQuotient q).left
  let bM := StackOver.twoFibreProductSnd q a.classifying
  let iLast : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  let P_line := (lines iLast).val
  have hP_line : IsStableMapQuotientMarkedLine Y T hT n β (𝟙 T) iLast P_line := (lines iLast).2
  have hP_rank : ∀ (x : Q.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (P_line.pullback x).rank t = 1 :=
    isStableMapQuotientMarkedLine_rank_one Y T hT n β (𝟙 T) iLast P_line hP_line
  have hbr_id : br.left = 𝟙 (schemeStack B.left).toSchPseudofunctor := by
    apply strongTrans_eq_of_pt
    intro V b
    rcases b with ⟨⟨b'⟩⟩
    have hb := mixedAssociatedBundleQuotientChart_br_eq_id Y T (𝟙 T) a Yb cover rep br yr
      hAlg hMix marks.1 marks.2.1 marks.2.2.1 V ⟨⟨b'⟩⟩
    congr 1
    apply ULift.ext
    apply Discrete.ext
    exact hb
  have hev_base : ev.left.vcomp (schemeStackMap P_prod.hom) = bM.left := by
    rw [marks.2.2.2.2.1, hbr_id]
    apply strongTrans_eq_of_pt
    intro V x
    rfl
  let E_B : StackFiniteLocallyFreeModule (schemeStack B.left) :=
    stackFiniteLocallyFree_pullback a.classifying.left
      (torusCharacterLine split (Finsupp.single ⟨0⟩ 1))
  have hE_B_rank : ∀ (x : (schemeStack B.left).toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (E_B.pullback x).rank t = 1 :=
    stackFiniteLocallyFree_pullback_rank a.classifying.left _ 1
      (torusCharacterLine_rank (k := ℂ) (r := 1) (Finsupp.single ⟨0⟩ 1))
  let P_rep : StackOver S :=
    StackOver.ofAlgSpace (Over.mk (Spaces.AlgSpace.ofScheme.map P_sch.hom))
  have hP_rep : IsSeparatedDMFiniteType P_rep := hP
  let ev_rep : StackOver.Hom M P_rep := ev
  have hev_rep : IsProperMorphismDMStacks hM hP_rep ev_rep := marks.2.2.2.1
  let E_P : StackFiniteLocallyFreeModule P_rep.X :=
    stackFiniteLocallyFree_pullback (schemeStackMap P_prod.hom) E_B
  have hE_P_rank : ∀ (x : P_rep.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (E_P.pullback x).rank t = 1 :=
    stackFiniteLocallyFree_pullback_rank (schemeStackMap P_prod.hom) E_B 1 hE_B_rank
  have iE_P : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf P_rep.X.toSchPseudofunctor)
      (stackFiniteLocallyFree_toEtale E_P) :=
    etaleModuleHasRank_one_isInvertible _
      (stackFiniteLocallyFree_toEtale_hasRank hP_rep.1 E_P 1 hE_P_rank)
  let idB : (schemeStack B.left).toSchPseudofunctor.CoGrothendieck := ⟨B.left, ⟨⟨𝟙 B.left⟩⟩⟩
  let idP : P_rep.X.toSchPseudofunctor.CoGrothendieck := ⟨P_sch.left, ⟨⟨𝟙 P_sch.left⟩⟩⟩
  let L_B : InvertibleSheaf B.left :=
    ⟨(E_B.pullback idB).obj,
      (FiniteLocallyFreeSheaf.isInvertible_iff_forall_rank_eq_one _).mpr (hE_B_rank idB)⟩
  let L_P : InvertibleSheaf P_sch.left := (InvertibleSheaf.pullback P_prod.hom).obj L_B
  let pToB : (Pseudofunctor.CoGrothendieck.map (schemeStackMap P_prod.hom)).obj idP ⟶ idB :=
    { base := P_prod.hom
      fiber := eqToHom (by
        change ULift.up (Discrete.mk (𝟙 P_sch.left ≫ P_prod.hom)) =
          ULift.up (Discrete.mk (P_prod.hom ≫ 𝟙 B.left))
        rw [Category.id_comp, Category.comp_id]) }
  let eP_iso : (E_P.pullback idP).obj ≅ L_P.obj :=
    ((ObjectProperty.ι _).mapIso (stackFiniteLocallyFree_trans E_B pToB)).symm ≪≫
      eqToIso ((FiniteLocallyFreeSheaf.pullback_obj_obj P_prod.hom (E_B.pullback idB)).trans
        (InvertibleSheaf.pullback_obj_obj P_prod.hom L_B).symm)
  let N_M : SheafOfModules.{1} (structureSheaf M.X.toSchPseudofunctor) :=
    stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback ev_rep.left E_P)
  have iN_M : TauCeti.SheafOfModules.IsInvertible (R := structureSheaf M.X.toSchPseudofunctor)
      N_M :=
    etaleModuleHasRank_one_isInvertible _
      (stackFiniteLocallyFree_toEtale_hasRank hM.1 _ 1
        (stackFiniteLocallyFree_pullback_rank ev_rep.left E_P 1 hE_P_rank))
  let dP := n * TopologicalSpace.dim Y.over.left + s
  let pTop : TopCat.of (ComplexPoint P_sch) ⟶ borelApproximation PUnit.{1} s :=
    (geometricBorelEvaluationProjections s n B Yb eB eY).1
  obtain ⟨hPsmooth, hPt2, hPsc, hl⟩ :=
    @IsGeometricStableMapBorelStage.stage_base_chern_eq Y _ _ _ n s jIdx M₀.chowDimension hjc
      Yb eB eY coordinates labels cover hdim hcoord hchart _ hAlg hInt hNoeth hProj
  let ψ : ∀ t : ℤ, rationalChowGroup M.X t →ₗ[ℚ] rationalChowGroup M.X (t - 1) :=
    fun t => @firstChernChowOperation ℂ _ M hM
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g P_line)) (inv iLast) t
  have hcomm : ∀ (t : ℤ) (x : rationalChowGroup M.X t),
      ψ (t - 1) (@firstChernChowOperation ℂ _ M hM N_M iN_M t x) =
      @firstChernChowOperation ℂ _ M hM N_M iN_M (t - 1) (ψ t x) :=
    fun t x => @firstChernChowOperation_commutativity ℂ _ M hM _ _ (inv iLast) iN_M t x
  have hfold_zero :=
    IsGeometricStableMapBorelStage.stage_word_fold_zero Q q.left B.left a.classifying.left
      P_sch P_prod.hom M hM g bM.left ev_rep.left
      (TauCeti.Stack.twoFiberProduct.iso q.left a.classifying.left)
      hev_base P_line hP_rank (inv iLast) iN_M w (hw P_line hP_line M hM g)
  let stepψ : (Σ t : ℤ, rationalChowGroup M.X t) → (Σ t : ℤ, rationalChowGroup M.X t) :=
    fun p => ⟨p.1 - 1, ψ p.1 p.2⟩
  have hpow_list : ∀ m : ℕ,
      (List.ofFn fun i : Fin n => List.replicate (if i.val + 1 = n then m else 0) i).flatten =
        List.replicate m iLast := by
    intro m
    have hsplit : ∀ (N : ℕ) (hN : 0 < N),
        (List.ofFn fun i : Fin N =>
          List.replicate (if i.val + 1 = N then m else 0) i).flatten =
          List.replicate m ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩ := by
      intro N hN
      obtain ⟨N', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hN)
      rw [List.ofFn_succ', List.concat_eq_append, List.flatten_append, List.flatten_singleton]
      have hzero : (List.ofFn fun i : Fin N' =>
          List.replicate (if i.castSucc.val + 1 = N'.succ then m else 0) i.castSucc).flatten = [] := by
        rw [List.flatten_eq_nil_iff]
        intro l hl
        rw [List.mem_ofFn] at hl
        obtain ⟨i, rfl⟩ := hl
        have hne : ¬ i.castSucc.val + 1 = N'.succ := by
          have := i.isLt
          simp only [Fin.val_castSucc]
          omega
        rw [ite_eq_right hne]
        rfl
      rw [hzero, List.nil_append]
      simp [Fin.last]
    exact hsplit n hn
  have hk : ((r₀ : ℤ) - r₁) + (s : ℤ) = (s : ℤ) + r₀ - r₁ := by ring
  let vir : rationalChowGroup M.X (((r₀ : ℤ) - r₁) + s) :=
    (Equiv.ofBijective _ (hk.symm ▸ H'.presentation.homotopy)).symm
      (closedSubstackFundamentalChowClass H'.presentation.bundle H'.presentation.bundleDM
        (H'.presentation.cone.subcone.inverseImage H'.presentation.quotient.left)
        (((r₀ : ℤ) - r₁) + s + r₁))
  let baseCycle : Σ t : ℤ, rationalChowGroup M.X t := stepψ^[k] ⟨((r₀ : ℤ) - r₁) + s, vir⟩
  have hfoldl_rep : ∀ (m : ℕ) (p : Σ t : ℤ, rationalChowGroup M.X t),
      (List.replicate m iLast).foldl
        (fun (cycle : Σ t, rationalChowGroup M.X t) i =>
          ⟨cycle.1 - 1,
            (@firstChernChowOperation ℂ _ M hM
              (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g (lines i).val))
              (inv i) cycle.1 cycle.2)⟩) p = stepψ^[m] p := by
    intro m
    induction m with
    | zero => intro p; rfl
    | succ m ih =>
      intro p
      rw [List.replicate_succ, List.foldl_cons, ih, Function.iterate_succ_apply]
  let Xtop := TopCat.of (ComplexPoint P_sch)
  let pullbackIns := fun i : Fin n =>
    DirectSum.toModule ℂ ℕ (DirectSum ℕ (fun l =>
        ↥(TopCat.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) Xtop l))) fun l =>
      (DirectSum.lof ℂ ℕ (fun l =>
          ↥(TopCat.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) Xtop l)) l).comp
        (((TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) l).map
          ((geometricBorelEvaluationProjections s n B Yb eB eY).2 i).op).hom)
  let insProd := (List.ofFn fun i => pullbackIns i
    (borelStageRestriction (ComplexPoint Y.over) s (v i))).prod
  let cl := fun t : ℕ =>
    (show TensorProduct ℤ ℚ (TauCeti.AlgebraicGeometry.Chow.ChowGroup P_sch.left (t : ℤ)) →ₗ[ℚ]
        Homology ℚ Xtop (2 * t) from projectiveCycleClass P_sch (t : ℤ)).comp
      ((exists_addEquiv_chowGroup_schemeStack ℂ P_sch.left (t : ℤ)).choose.toIntLinearEquiv.toLinearMap.baseChange ℚ)
  have hcoeff_eq : ∀ j : ℕ,
      finiteBorelDescendantCoefficient d (Finset.univ : Finset PUnit.{1})
          (fun _ => d) (fun _ => True) (by intro z; simp)
          ((stableMapFiniteBorelStage (C := PUnit.{1}) Y T hT (𝟙 T) n β a s stage.orientation
            B Yb eB eY hP hM (a.mixed (absoluteEdidinGrahamMixedSpaces q).baseAction) hB
            (A.diagram.stage a) (A.stage a) r₁ r₀ H' br yr ev marks lines inv).reindex
            (fun _ : ↥(Finset.univ : Finset PUnit.{1}) => PUnit.unit))
          (fun i => borelStageRestriction (ComplexPoint Y.over) s (v i))
          (fun i => if i.val + 1 = n then k + j else 0) =
        if ht : 0 ≤ (stepψ^[j] baseCycle).1 then
          virtualBorelPushforward ℂ (2 * s) (2 * (stepψ^[j] baseCycle).1.toNat)
            stage.orientation pTop
            (qToCHomology Xtop (2 * (stepψ^[j] baseCycle).1.toNat)
              (cl (stepψ^[j] baseCycle).1.toNat
                (chowProperPushforward ℂ ((stepψ^[j] baseCycle).1.toNat : ℤ) hM hP_rep ev_rep
                  hev_rep ((Int.toNat_of_nonneg ht).symm ▸ (stepψ^[j] baseCycle).2))))
            insProd
        else 0 := by
    intro j
    have hstage_lit :
        (stableMapFiniteBorelStage (C := PUnit.{1}) Y T hT (𝟙 T) n β a s stage.orientation
          B Yb eB eY hP hM (a.mixed (absoluteEdidinGrahamMixedSpaces q).baseAction) hB
          (A.diagram.stage a) (A.stage a) r₁ r₀ H' br yr ev marks lines inv).reindex
          (fun _ : ↥(Finset.univ : Finset PUnit.{1}) => PUnit.unit) =
        { hausdorff := stage.hausdorff, charts := stage.charts, compact := stage.compact,
          orientation := stage.orientation, P := P_sch, integral := hInt, noetherian := hNoeth,
          projective := hProj, finiteType := hFT,
          p := pTop, pr := (geometricBorelEvaluationProjections s n B Yb eB eY).2,
          M := fun _ => M, hM := fun _ => hM,
          E := fun _ => H'.presentation.bundle, hE := fun _ => H'.presentation.bundleDM,
          bundle := fun _ => H'.presentation.projection,
          flat := fun _ => H'.presentation.projectionFlat,
          rank := fun _ => r₁, pureDim := fun _ => H'.presentation.projectionDim,
          v := fun _ => (r₀ : ℤ) - r₁,
          homotopy := fun _ => hk.symm ▸ H'.presentation.homotopy,
          cone := fun _ => closedSubstackFundamentalChowClass H'.presentation.bundle
            H'.presentation.bundleDM
            (H'.presentation.cone.subcone.inverseImage H'.presentation.quotient.left)
            (((r₀ : ℤ) - r₁) + s + r₁),
          psi := fun _ i => @firstChernChowOperation ℂ _ M hM
            (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g (lines i).val))
            (inv i),
          hP := hP, ev := fun _ => ev, proper := fun _ => marks.2.2.2.1 } := rfl
    rw [hstage_lit]
    unfold finiteBorelDescendantCoefficient
    rw [ite_eq_right hunst]
    rw [Finset.sum_eq_single (⟨PUnit.unit, Finset.mem_univ _⟩ : ↥(Finset.univ : Finset PUnit.{1}))
      (fun b _ hb => (hb (Subtype.ext rfl)).elim)
      (fun h => (h (Finset.mem_univ _)).elim)]
    have hadd : List.replicate (k + j) iLast = List.replicate k iLast ++ List.replicate j iLast := by
      rw [← List.replicate_add]
    have hcap : ((List.ofFn fun i : Fin n =>
          List.replicate (if i.val + 1 = n then k + j else 0) i).flatten).foldl
        (fun (cycle : Σ t, rationalChowGroup M.X t) i =>
          ⟨cycle.1 - 1,
            (@firstChernChowOperation ℂ _ M hM
              (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g (lines i).val))
              (inv i) cycle.1 cycle.2)⟩)
        ⟨((r₀ : ℤ) - r₁) + s, vir⟩ = stepψ^[j] baseCycle := by
      rw [hpow_list, hadd, List.foldl_append, hfoldl_rep k, hfoldl_rep j]
    have hdep : ∀ (q1 q2 : Σ t : ℤ, rationalChowGroup M.X t), q1 = q2 →
        (if ht : 0 ≤ q1.1 then
          virtualBorelPushforward ℂ (2 * s) (2 * q1.1.toNat) stage.orientation pTop
            (qToCHomology Xtop (2 * q1.1.toNat) (cl q1.1.toNat
              (chowProperPushforward ℂ (q1.1.toNat : ℤ) hM hP ev marks.2.2.2.1
                ((Int.toNat_of_nonneg ht).symm ▸ q1.2)))) insProd
        else 0) =
        (if ht : 0 ≤ q2.1 then
          virtualBorelPushforward ℂ (2 * s) (2 * q2.1.toNat) stage.orientation pTop
            (qToCHomology Xtop (2 * q2.1.toNat) (cl q2.1.toNat
              (chowProperPushforward ℂ (q2.1.toNat : ℤ) hM hP_rep ev_rep hev_rep
                ((Int.toNat_of_nonneg ht).symm ▸ q2.2)))) insProd
        else 0) := by
      rintro _ _ rfl
      rfl
    exact hdep _ _ hcap
  rw [hstage]
  refine (Finset.sum_congr rfl fun j _ => ?_).trans
    (@IsGeometricStableMapBorelStage.stage_relation_from_word_fold s dP
      stage.hausdorff stage.charts stage.compact stage.orientation P_sch
      hInt hNoeth hProj hFT hPsmooth hPt2 hPsc hP_rep E_P hE_P_rank iE_P L_P eP_iso
      M hM ev_rep hev_rep iN_M pTop hl insProd ψ hcomm w c hcExp baseCycle (hfold_zero baseCycle))
  rw [hcoeff_eq j]

end HodgeAtoms
