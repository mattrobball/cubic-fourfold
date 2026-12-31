module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.projective_bridge
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points
import HodgeAtoms.Nodes.«def».chow.good_pair_quotient_smooth
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_integral
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.borel_stage_restriction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation_public.gwVirtualDimension
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.contracted_stage_algebra
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.compatible_stages.singleton_restriction
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.compatible_stages.insertion_restriction
import HodgeAtoms.Nodes.change.finite_borel_descendant_stage_reindex.comp.api
import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient.degree.api
import HodgeAtoms.Nodes.Concepts.is_geometric_stable_map_borel_stage.api

import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.compatible_stages.overlap.capped.api
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.compatible_stages.overlap.evaluation_roof
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.compatible_stages.overlap.base_inclusion
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.compatible_stages.coordinate_inclusion
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.compatible_stages.chart_inclusion
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.compatible_stages.roof_cap.api
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.compatible_stages.cartesian_coefficient
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.compatible_stages.stage_orientation
import HodgeAtoms.Nodes.Concepts.borel_stage_unfold.api
import HodgeAtoms.Nodes.Concepts.borel_associated_bundle_chart.api
import HodgeAtoms.Nodes.«def».stack_layer.strong_trans_to_of_presheaf
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.stage_eval_comparison
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.associated_bundle_properties
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.descendant_recurrence.chern_word_ops
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.borel_associated_stage_variety
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.borel_standard_base
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_stack_over_dm_ft
import all HodgeAtoms.Nodes.Concepts.stable_map_finite_borel_stage
import all HodgeAtoms.Nodes.Concepts.stable_map_mixed_evaluation_product
import all HodgeAtoms.Nodes.change.geometric_borel_evaluation_projections

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Stack TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

attribute [local instance] Classical.propDecidable in
/-- Geometric singleton coefficients in nonnegative capped dimension agree under restriction. -/
theorem geometricStage_single_restrict (Y : SmoothProjectiveComplexVariety)
    [ModObj (T).X Y.over] [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (action : letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint Y.over) :=
        CategoryTheory.Hom.mulAction (𝟙_ (Over S))
      ∀ (g : 𝟙_ (Over S) ⟶ (T).X) (x : ComplexPoint Y.over),
        (TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ) (sigma := ULift (Fin 1))
          (ClosedPointAction.baseIso.hom ≫ g) ⟨0⟩) • x = g • x)
    (n : ℕ) (d : effectiveNumericalCurveClasses Y.structureMap)
    (β : IntegralSingularHomology 2 (ComplexPoint Y.over)) (k : Fin n → ℕ)
    (s t q : ℕ) (hst : s ≤ t) (hk : (∑ j, (k j : ℤ)) ≤ gwVirtualDimension Y n β + s) :
      ∀ (A : FiniteBorelDescendantStage PUnit.{1} n s (2 * s)
          (borelApproximation (ComplexPoint Y.over) s) (borelApproximation PUnit s))
        (A' : FiniteBorelDescendantStage PUnit.{1} n t (2 * t)
          (borelApproximation (ComplexPoint Y.over) t) (borelApproximation PUnit t)),
      IsGeometricStableMapBorelStage Y n β s A →
      IsGeometricStableMapBorelStage Y n β t A' →
      ∀ x : Fin n → DirectSum ℕ (borelStageFamily (ComplexPoint Y.over) t),
      cohomologyMap ℂ q (finiteModelInclusion PUnit s t hst)
        (finiteBorelDescendantCoefficient d (Finset.univ : Finset PUnit.{1}) (fun _ => d) (fun _ => True) (by intro z; simp)
          (A'.reindex Subtype.val) x k q) =
        finiteBorelDescendantCoefficient d (Finset.univ : Finset PUnit.{1}) (fun _ => d) (fun _ => True) (by intro z; simp)
          (A.reindex Subtype.val) (fun j => ordinaryCohomologyPullback ℂ
            (finiteModelInclusion (ComplexPoint Y.over) s t hst).hom (x j)) k q := by
  intro A A' hA hA' x
  let hT : IsSplitTorusOver T := ⟨ULift (Fin 1), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
  let X := stableMapEquivariantChowStack Y T hT n β (𝟙 T)
  let m := X.toStackOver.chowDimension
  let Q := stackActionQuotientForget T X.stack X.action
  let h := X.comparisons (m+1)
  let D := TopologicalSpace.dim Y.over.left
  have := SmoothOfRelativeDimension.of_isIntegral Y.over.hom
  have hc1 : m - (m+1) < ((s+1 : ℕ) : ℤ) := by omega
  let a := mkStandardStablePair (k := ℂ) (r := 1) (m+1) m (s+1) hc1
  let := a.pair.action
  obtain ⟨_, _, _, E1, l1, r1, L1, H1, hn1, hr1, hv1, hd1, dim1, b1, W1, hw1, hs1⟩ :=
    IsGeometricStableMapBorelStage.unfold Y n β s A hA
  obtain ⟨ho1, Y1, B1, F1, coord1, lab1, cov1, rep1, yr1, co1, ch1, ha1, hy1,
    int1, no1, proj1, ft1, hP1, br1, ev1, marks1, lines1, inv1, eq1⟩ :=
    IsStableMapAssociatedBorelStage.unfold Y T hT (𝟙 T) n β a s A _ _ _ _ _ _ _ _ hs1
  let := A.hausdorff
  let := A.compact
  let := A.charts
  let Z1 := stableMapFiniteBorelStage (C := PUnit.{1}) Y T hT (𝟙 T) n β a s A.orientation
    a.pair.quotient Y1 B1 F1 hP1 (h.mixedDM a) _ b1 (L1.diagram.stage a) (L1.stage a)
    l1 r1 W1 br1 yr1 ev1 marks1 lines1 inv1
  change A = Z1 at eq1
  have hb1 := pair_quotient_smoothOfRelativeDimension 1 a
  change a.pair.dimension = s + 1 at dim1
  rw [dim1, Nat.add_sub_cancel] at hb1
  have bi1 := mkStandardStablePair_quotient_isIntegral (k := ℂ) (m+1) m (s+1) hc1
  have bp1 := mkStandardStablePair_quotient_isProjective 1 (m+1) m (s+1) hc1
  have bpr1 : IsProper a.pair.quotient.hom := Stacks.AlgebraicGeometry.isProper_of_isProjectiveMorphism _
    ((isProjective_iff_isProjectiveMorphism _).mp bp1)
  have bft1 : LocallyOfFiniteType (a.pair.quotient.left ↘ S) :=
    (inferInstance : LocallyOfFiniteType a.pair.quotient.hom)
  have bn1 := LocallyOfFiniteType.isLocallyNoetherian a.pair.quotient.hom
  have sm1 := associatedBundle_smooth_dimension ha1 D
  let P1 := ∏ᶜ fun _ : Fin n => Y1
  have rel1 := smoothOfRelativeDimension_pi_over Y1 D n
  have abs1 := smoothOfRelativeDimension_comp (n*D) s P1.hom a.pair.quotient.hom
  have markCopy1 := marks1
  obtain ⟨hbr1, hyr1, hyb1, _, heb1, hem1⟩ := markCopy1
  have bid1 := mixedAssociatedBundleQuotientChart_br_eq_id Y T (𝟙 T) a Y1 cov1 rep1 br1 yr1
    ha1 hy1 hbr1 hyr1 hyb1
  have hby1 : yr1.left.vcomp (schemeStackMap Y1.hom) =
      (StackOver.twoFibreProductSnd (stackActionQuotientForget T
        (schemeActionEquivariantChowStack T Y.over (𝟙 T)).stack
        (schemeActionEquivariantChowStack T Y.over (𝟙 T)).action) a.classifying).left := by
    rw [hyb1]
    apply strongTrans_ofPresheaf_ext (P := yoneda.obj a.pair.quotient.left)
    exact fun V z => bid1 _ _
  have hbe1 : ev1.left.vcomp (schemeStackMap P1.hom) =
      (StackOver.twoFibreProductSnd Q a.classifying).left := by
    rw [heb1]
    apply strongTrans_ofPresheaf_ext (P := yoneda.obj a.pair.quotient.left)
    exact fun V z => bid1 _ _
  have orient1 := homologyMap_rationalFundamentalClass_eq_stageOrientation (m+1) m s hc1
    lab1 coord1 co1 B1 (fun u => (((borelAssociatedBundleChart_iff _ _ _ _ _ _ _ _ _ _).mp ch1).2 u).1)
    A.orientation ho1
  have hc2 : m - (m+1) < ((t+1 : ℕ) : ℤ) := by omega
  let c := mkStandardStablePair (k := ℂ) (r := 1) (m+1) m (t+1) hc2
  let := c.pair.action
  obtain ⟨_, _, _, E2, l2, r2, L2, H2, hn2, hr2, hv2, hd2, dim2, b2, W2, hw2, hs2⟩ :=
    IsGeometricStableMapBorelStage.unfold Y n β t A' hA'
  obtain ⟨ho2, Y2, B2, F2, coord2, lab2, cov2, rep2, yr2, co2, ch2, ha2, hy2,
    int2, no2, proj2, ft2, hP2, br2, ev2, marks2, lines2, inv2, eq2⟩ :=
    IsStableMapAssociatedBorelStage.unfold Y T hT (𝟙 T) n β c t A' _ _ _ _ _ _ _ _ hs2
  let := A'.hausdorff
  let := A'.compact
  let := A'.charts
  let Z2 := stableMapFiniteBorelStage (C := PUnit.{1}) Y T hT (𝟙 T) n β c t A'.orientation
    c.pair.quotient Y2 B2 F2 hP2 (h.mixedDM c) _ b2 (L2.diagram.stage c) (L2.stage c)
    l2 r2 W2 br2 yr2 ev2 marks2 lines2 inv2
  change A' = Z2 at eq2
  have hb2 := pair_quotient_smoothOfRelativeDimension 1 c
  change c.pair.dimension = t + 1 at dim2
  rw [dim2, Nat.add_sub_cancel] at hb2
  have bi2 := mkStandardStablePair_quotient_isIntegral (k := ℂ) (m+1) m (t+1) hc2
  have bp2 := mkStandardStablePair_quotient_isProjective 1 (m+1) m (t+1) hc2
  have bpr2 : IsProper c.pair.quotient.hom := Stacks.AlgebraicGeometry.isProper_of_isProjectiveMorphism _
    ((isProjective_iff_isProjectiveMorphism _).mp bp2)
  have bft2 : LocallyOfFiniteType (c.pair.quotient.left ↘ S) :=
    (inferInstance : LocallyOfFiniteType c.pair.quotient.hom)
  have bn2 := LocallyOfFiniteType.isLocallyNoetherian c.pair.quotient.hom
  have sm2 := associatedBundle_smooth_dimension ha2 D
  let P2 := ∏ᶜ fun _ : Fin n => Y2
  have rel2 := smoothOfRelativeDimension_pi_over Y2 D n
  have abs2 := smoothOfRelativeDimension_comp (n*D) t P2.hom c.pair.quotient.hom
  have markCopy2 := marks2
  obtain ⟨hbr2, hyr2, hyb2, _, heb2, hem2⟩ := markCopy2
  have bid2 := mixedAssociatedBundleQuotientChart_br_eq_id Y T (𝟙 T) c Y2 cov2 rep2 br2 yr2
    ha2 hy2 hbr2 hyr2 hyb2
  have hby2 : yr2.left.vcomp (schemeStackMap Y2.hom) =
      (StackOver.twoFibreProductSnd (stackActionQuotientForget T
        (schemeActionEquivariantChowStack T Y.over (𝟙 T)).stack
        (schemeActionEquivariantChowStack T Y.over (𝟙 T)).action) c.classifying).left := by
    rw [hyb2]
    apply strongTrans_ofPresheaf_ext (P := yoneda.obj c.pair.quotient.left)
    exact fun V z => bid2 _ _
  have hbe2 : ev2.left.vcomp (schemeStackMap P2.hom) =
      (StackOver.twoFibreProductSnd Q c.classifying).left := by
    rw [heb2]
    apply strongTrans_ofPresheaf_ext (P := yoneda.obj c.pair.quotient.left)
    exact fun V z => bid2 _ _
  have orient2 := homologyMap_rationalFundamentalClass_eq_stageOrientation (m+1) m t hc2
    lab2 coord2 co2 B2 (fun u => (((borelAssociatedBundleChart_iff _ _ _ _ _ _ _ _ _ _).mp ch2).2 u).1)
    A'.orientation ho2
  obtain ⟨i, ii, hi, hcoord⟩ := exists_coordinate_inclusion (m+1) m s t hst hc1 hc2 lab1 lab2
  obtain ⟨j, hj, ij⟩ := exists_quotient_inclusion a c i hi
  have hass := ha1
  rw [Grp.id_hom_hom, MonoidalCategory.id_whiskerRight, Category.id_comp] at hass
  obtain ⟨_, _, yi, _, _, _, yp⟩ := torusBorelAssociatedBundle_properties Y hc1 a rfl Y1 cov1 hass
  have ypr := Stacks.AlgebraicGeometry.isProper_of_isProjectiveMorphism _
    ((isProjective_iff_isProjectiveMorphism _).mp yp)
  have ppr := Stacks.AlgebraicGeometry.isProper_of_isProjectiveMorphism _
    ((isProjective_iff_isProjectiveMorphism _).mp proj1)
  obtain ⟨R, p, p', σ, w, g, f, sp, sp', sep, qc, ft, sq, sq', hσ, hf, -, cart, pr⟩ :=
    exists_evaluation_roof Y T hT (𝟙 T) a c Y1 Y2 n β cov1 cov2 rep1 ha1 ha2 yr1 yr2
      hyr1 hyr2 hby1 hby2 hy1 hy2 i j hi hj.w.symm ev1 ev2 hbe1 hbe2 hem1 hem2
  let g' := TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ) (sigma := ULift (Fin 1))
    (ClosedPointAction.baseIso.hom ≫ g) ⟨0⟩
  rw [Grp.id_hom_hom, Category.comp_id] at hf
  obtain ⟨base, factor⟩ := borelAssociatedBundleChart_comp_inclusion hst ch1 ch2 i j hj.w.symm
    (by
      intro u l
      rw [co2, show Point.map i u = u ≫ i from rfl, hcoord]
      split
      · exact (co1 u _).symm
      · rfl) f g g' (action g) hf
  have caps := commonFst_stageCappedCycle Y n β s t E1 l1 r1 L1 H1 hn1 hr1 hd1 E2 l2 r2 L2 H2
    hn2 hr2 hd2 A b1 W1 hw1 hs1 A' b2 W2 hw2 hs2 (hv1.trans hv2.symm) k
  rw [eq1, eq2] at caps ⊢
  refine @finiteBorelDescendantCoefficient_restrict_of_cartesian _ _ d _ _ _ _ s t n hst Z1 Z2 a.pair.quotient c.pair.quotient
    bi1 bn1 bp1 bft1 hb1 bi2 bn2 bp2 bft2 hb2
    j ij (σ ≫ p') (Over.homMk P1.hom rfl) (Over.homMk P2.hom rfl) cart (n*D) (n*D+s) (n*D+t) rel2 abs1 abs2
    (Nat.add_comm _ _) (Nat.add_comm _ _) B1 B2 base rfl rfl g' ?_ k (hv1.trans hv2.symm)
    (by change _ ≤ (r1 : ℤ) - l1 + s; rwa [hv1]) orient1 orient2 ?_ x q
  · intro l
    ext y
    change F2 (Point.map ((Over.map c.pair.quotient.hom).map (Pi.π (fun _ : Fin n => Y2) l))
      (Point.map (σ ≫ p') y)) = _
    rw [← Point.map_comp_apply, pr, Point.map_comp_apply]
    exact factor _
  · intro z r r' hdim hdim' hcy hcy'
    have he : (r' : ℤ) + a.pair.dimension = r + c.pair.dimension := by omega
    have rno := LocallyOfFiniteType.isLocallyNoetherian R.hom
    have rft : LocallyOfFiniteType (R.left ↘ S) := ft
    have op : p.left.IsOver S := ⟨Over.w p⟩
    have op' : p'.left.IsOver S := ⟨Over.w p'⟩
    obtain ⟨smp, dp⟩ := (smoothOfRelativeDimension_iff_smooth_and_pureRelativeDimension _).mp sp
    obtain ⟨smp', dp'⟩ := (smoothOfRelativeDimension_iff_smooth_and_pureRelativeDimension _).mp sp'
    have sz1 : SmoothOfRelativeDimension (n*D+s) Z1.P.hom := abs1
    have sz2 : SmoothOfRelativeDimension (n*D+t) Z2.P.hom := abs2
    exact stageEvaluationCycle_cap_of_roof Z1 Z2 PUnit.unit PUnit.unit k R (n*D+s) (n*D+t)
      c.pair.dimension a.pair.dimension p p' σ hσ (h.comparisonDM a c) (schemeStackOver_dm_ft R)
      (a.commonFst c Q) (h.fstFlat a c) (h.fstDim a c) (a.commonSnd c Q) (h.sndFlat a c)
      (h.sndDim a c) w sq sq' z r r' hdim hdim' hcy hcy' he (caps _ _ hcy hcy' he rfl rfl)

end HodgeAtoms
