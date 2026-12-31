module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_stable_map_associated_borel_stage
public import HodgeAtoms.Nodes.Concepts.is_algebraic_associated_bundle
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.one_parameter
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.mkStandardStablePair
import all HodgeAtoms.Nodes.Concepts.is_stable_map_associated_borel_stage
import all HodgeAtoms.Nodes.Concepts.stable_map_finite_borel_stage
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.associated_bundle_properties
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.standard_pair_charts
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.borel_stage_orientation
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.mixed_quotient_chart_exists
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.mixed_proper
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.stage_marked_lines
import HodgeAtoms.Nodes.«def».chow.scheme_action_equivariant_chow_stack.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
import HodgeAtoms.Nodes.Concepts.stable_map_quotient_marked_line
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_stack_over_dm_ft
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open _root_.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj MonoidalCategory Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T₁" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- An associated target over the standard rank-one pair and a mixed cone witness
give a finite stage with the analytic, evaluation and marked-line identifications. -/
theorem exists_stableMapAssociatedBorelStage
    (X : SmoothProjectiveComplexVariety) (hT : IsSplitTorusOver T₁)
    [ModObj (T₁).X X.over] [MulAction ℂˣ (ComplexPoint X.over)]
    [ContinuousSMul ℂˣ (ComplexPoint X.over)] (hx : IsRankOneTorusAction X)
    (n s : ℕ) :
    let a₀ := mkStandardStablePair (k := ℂ) (r := 1) 1 0 (s + 1) (by omega)
    ∀ (Y : Over a₀.pair.quotient.left)
      (cover : a₀.pair.torsorObject.E ⊗ X.over ⟶ (Over.map a₀.pair.quotient.hom).obj Y),
      IsAlgebraicAssociatedBundle
        (ModObj.smul (M := (T₁).X) (X := a₀.pair.torsorObject.E))
        (((𝟙 T₁ : T₁ ⟶ T₁).hom.hom ▷ X.over) ≫ ModObj.smul (M := (T₁).X) (X := X.over))
        a₀.pair.torsorObject.π Y cover →
    ∃ D : FiniteBorelDescendantStage Empty n s (2 * s)
        (borelApproximation (ComplexPoint X.over) s) (borelApproximation PUnit s),
    ∀ (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint X.over))
      (v d : ℤ) (hc : d - v < ((s + 1 : ℕ) : ℤ)),
    let a := mkStandardStablePair (k := ℂ) (r := 1) v d (s + 1) hc
    let M := stableMapEquivariantChowStack X T₁ hT n β (𝟙 T₁)
    let q := stackActionQuotientForget T₁ M.stack M.action
    ∀ (hM : IsSeparatedDMFiniteType (a.mixed q)) (base : StackOver S)
      (smooth : SmoothAlgebraicStackOfDimension base (s : ℤ)) (f : StackOver.Hom (a.mixed q) base)
      (E : RelativePerfectObstructionTheory f.left hM.1 smooth.1) (r₁ r₀ : ℕ)
      (H : BehrendFantechiConeWitness hM smooth f E r₁ r₀),
      ∃ stage : FiniteBorelDescendantStage PUnit.{1} n s (2 * s)
        (borelApproximation (ComplexPoint X.over) s) (borelApproximation PUnit s),
        (stage.charts = D.charts ∧ HEq stage.orientation D.orientation ∧
          stage.P = D.P ∧ HEq stage.p D.p ∧ HEq stage.pr D.pr) ∧
        IsStableMapAssociatedBorelStage X T₁ hT (𝟙 T₁) n β a s stage hM base smooth f E r₁ r₀ H := by
  intro a₀ Y cover hy
  let B := a₀.pair.quotient
  let U := a₀.pair.torsorObject.E
  let π := a₀.pair.torsorObject.π
  let := a₀.pair.torsorObject.act
  have : IsFppfGTorsor (G := (T₁).X) π := a₀.pair.torsorObject.isTorsor
  have hAss := hy
  rw [Grp.id_hom_hom, MonoidalCategory.id_whiskerRight, Category.id_comp] at hAss
  have hc₀ : (0 : ℤ) - 1 < ((s + 1 : ℕ) : ℤ) := by omega
  have : AlgebraicGeometry.IsProjective B.hom := mkStandardStablePair_quotient_isProjective 1 1 0 (s + 1) hc₀
  have : AlgebraicGeometry.IsProjective ((Over.map B.hom).obj Y).hom :=
    (torusBorelAssociatedBundle_properties X hc₀ a₀ rfl Y cover hAss).2.2.2.2.2.2
  obtain ⟨labels, u, hu, heq⟩ := mkStandardStablePair_rankOne_coordinates 1 0 s hc₀
  obtain ⟨eB, eY, charts⟩ :=
    exists_borelAssociatedBundleChart_of_coordinates s U B π u heq X hx Y cover hAss
  let P := (Over.map B.hom).obj (∏ᶜ fun _ : Fin n => Y)
  obtain ⟨hint, hn, hp, hft⟩ :=
    torusBorelAssociatedBundle_fibreProduct_properties X hc₀ a₀ rfl Y cover hAss n
  have hP : IsSeparatedDMFiniteType (schemeOverStack P) := schemeStackOver_dm_ft P
  obtain ⟨ht, hcomp, hc', o, ho⟩ := exists_borelStageComplexOrientation s
  let analytic := geometricBorelEvaluationProjections s n B Y eB eY
  let D : FiniteBorelDescendantStage Empty n s (2 * s)
      (borelApproximation (ComplexPoint X.over) s) (borelApproximation PUnit s) :=
    { orientation := o, P := P, p := analytic.1, pr := analytic.2, hP := hP
      M := fun e => e.elim, hM := fun e => (nomatch e)
      E := fun e => e.elim, hE := fun e => (nomatch e)
      bundle := fun e => (nomatch e), flat := fun e => (nomatch e)
      rank := fun e => e.elim, pureDim := fun e => (nomatch e)
      v := fun e => e.elim, homotopy := fun e => (nomatch e)
      cone := fun e => (nomatch e), psi := fun e => (nomatch e)
      ev := fun e => (nomatch e), proper := fun e => (nomatch e) }
  refine ⟨D, ?_⟩
  intro β v d hc a M q hM base smooth f E r₁ r₀ H
  have : AlgebraicGeometry.IsProjective a.pair.quotient.hom :=
    mkStandardStablePair_quotient_isProjective 1 v d (s + 1) hc
  have : AlgebraicGeometry.IsProper a.pair.quotient.hom := inferInstance
  have rep := schemeActionEquivariantChowStack_stack_val T₁ X.over (𝟙 T₁)
  obtain ⟨yr, hchart, hyr, hbase⟩ :=
    exists_mixedAssociatedBundleQuotientChart X T₁ (𝟙 T₁) a Y cover rep hy
  obtain ⟨ev, marks⟩ :=
    exists_stableMapMixedEvaluationProduct_of_yr X T₁ hT (𝟙 T₁) n β a Y hM hP yr hyr hbase
  obtain ⟨L, hL⟩ := stableMapQuotientMarkedLinesExist X T₁ hT n β (𝟙 T₁)
  have inv := fun i => isInvertible_pullback_quotientMarkedLine X T₁ hT n β (𝟙 T₁) i
    hM.1 (a.toQuotient q).left (hL i)
  let br : StackOver.Hom (schemeOverStack B) (schemeOverStack B) :=
    StackOver.Hom.mk' (Pseudofunctor.StrongTrans.id (schemeStack B.left).toSchPseudofunctor)
      (fun _ _ => rfl)
  let stage := stableMapFiniteBorelStage (C := PUnit.{1}) X T₁ hT (𝟙 T₁) n β a s o
    B Y eB eY hP hM base smooth f E r₁ r₀ H br yr ev marks (fun i => ⟨L i, hL i⟩) inv
  exact ⟨stage, ⟨rfl, HEq.rfl, rfl, HEq.rfl, HEq.rfl⟩, ho, Y, eB, eY, u, labels, cover, rep, yr, hu, charts, hy, hchart,
    hint, hn, hp, hft, hP, br, ev, marks, (fun i => ⟨L i, hL i⟩), inv, rfl⟩

end HodgeAtoms
