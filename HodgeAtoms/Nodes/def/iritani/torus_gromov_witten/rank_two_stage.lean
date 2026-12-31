module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.mixed_associated_bundle_quotient_chart
public import HodgeAtoms.Nodes.Concepts.stable_map_finite_borel_stage
public import HodgeAtoms.Nodes.Concepts.is_algebraic_associated_bundle
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.mkStandardStablePair
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.associated_bundle_properties
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.mixed_quotient_chart_exists
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.mixed_proper
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.stage_marked_lines
import HodgeAtoms.Nodes.«def».chow.scheme_action_equivariant_chow_stack.api
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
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
local notation "G" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 2))

/-- The standard rank-two pair supports a singleton finite stage with the given
analytic projections and orientation, the mixed obstruction cone, and the proper
evaluation product in the chart of the associated bundle. -/
theorem exists_rankTwo_geometricStage
    (X : SmoothProjectiveComplexVariety) (T : Grp (Over S)) (hT : IsSplitTorusOver T)
    [ModObj T.X X.over] [IsAffineHom T.X.hom] [Flat T.X.hom] [LocallyOfFinitePresentation T.X.hom]
    (ρ : G ⟶ T) (n s : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint X.over))
    (v d : ℤ) (hc : d - v < ((s + 1 : ℕ) : ℤ))
    (Z B' : TopCat) [T2Space B'] [CompactSpace B'] [ChartedSpace (Fin (4 * s) → ℝ) B']
    (o : TauCeti.HomologicalOrientation B' (Fin (4 * s) → ℝ) (4 * s)) :
    let a := mkStandardStablePair (k := ℂ) (r := 2) v d (s + 1) hc
    let B := a.pair.quotient
    let M := stableMapEquivariantChowStack X T hT n β ρ
    let q := stackActionQuotientForget G M.stack M.action
    let A := schemeActionEquivariantChowStack T X.over ρ
    let z := stackActionQuotientForget G A.stack A.action
    letI := a.pair.torsorObject.act
    ∀ (Y : Over B.left) (cover : a.pair.torsorObject.E ⊗ X.over ⟶ (Over.map B.hom).obj Y),
      IsAlgebraicAssociatedBundle (ModObj.smul (M := (G).X) (X := a.pair.torsorObject.E))
        ((ρ.hom.hom ▷ X.over) ≫ ModObj.smul (M := T.X) (X := X.over))
        a.pair.torsorObject.π Y cover →
    let P := (Over.map B.hom).obj (∏ᶜ fun _ : Fin n => Y)
    ∀ (p : TopCat.of (ComplexPoint P) ⟶ B') (pr : Fin n → (TopCat.of (ComplexPoint P) ⟶ Z))
      (hM : IsSeparatedDMFiniteType (a.mixed q)) (base : StackOver S)
      (smooth : SmoothAlgebraicStackOfDimension base ((2 * s : ℕ) : ℤ))
      (f : StackOver.Hom (a.mixed q) base)
      (E : RelativePerfectObstructionTheory f.left hM.1 smooth.1) (r₁ r₀ : ℕ)
      (H : BehrendFantechiConeWitness hM smooth f E r₁ r₀),
    let br : StackOver.Hom (schemeOverStack B) (schemeOverStack B) :=
      StackOver.Hom.mk' (Pseudofunctor.StrongTrans.id (schemeStack B.left).toSchPseudofunctor)
        (fun _ _ => rfl)
    let m := (r₀ : ℤ) - r₁
    ∃ (rep : A.stack.val = CategoryTheory.Pseudofunctor.ofPresheaf.{1} (yoneda.obj X.over))
      (yr : StackOver.Hom (a.mixed z) (schemeOverStack ((Over.map B.hom).obj Y)))
      (hP : IsSeparatedDMFiniteType (schemeOverStack P))
      (ev : StackOver.Hom (a.mixed q) (schemeOverStack P))
      (D : FiniteBorelDescendantStage PUnit.{1} n (2 * s) (4 * s) Z B'),
      MixedAssociatedBundleQuotientChart a A.stack A.action X.over ((Over.map B.hom).obj Y)
        rep cover yr ∧
      IsStableMapMixedEvaluationProduct X T hT ρ n β a B Y hM hP br yr ev ∧
      D.charts = ‹ChartedSpace (Fin (4 * s) → ℝ) B'› ∧ HEq D.orientation o ∧
      D.P = P ∧ HEq D.p p ∧ HEq D.pr pr ∧
      ∀ c, D.v c = m ∧ D.M c = a.mixed q ∧ D.E c = H.presentation.bundle ∧
        HEq (D.bundle c) H.presentation.projection ∧ D.rank c = r₁ ∧ HEq (D.ev c) ev ∧
        HEq (D.cone c) (closedSubstackFundamentalChowClass H.presentation.bundle
          H.presentation.bundleDM (H.presentation.cone.subcone.inverseImage
            H.presentation.quotient.left) (m + (2 * s : ℕ) + r₁)) := by
  intro a B M q A z Y cover hy P p pr hM base smooth f E r₁ r₀ H br m
  let := a.pair.torsorObject.act
  have : AlgebraicGeometry.IsProjective a.pair.quotient.hom :=
    mkStandardStablePair_quotient_isProjective 2 v d (s + 1) hc
  have : AlgebraicGeometry.IsProper a.pair.quotient.hom := inferInstance
  have prop := @torusBorelAssociatedBundle_fibreProduct_properties 2 X
    (Mod.scalarRestriction ρ.hom.hom X.over) v d (s + 1) hc a rfl Y cover hy n
  obtain ⟨hint, hn, hp, hft⟩ := prop
  have hP : IsSeparatedDMFiniteType (schemeOverStack P) := schemeStackOver_dm_ft P
  have rep := schemeActionEquivariantChowStack_stack_val T X.over ρ
  obtain ⟨yr, hchart, hyr, hbase⟩ :=
    exists_mixedAssociatedBundleQuotientChart X T ρ a Y cover rep hy
  obtain ⟨ev, marks⟩ :=
    exists_stableMapMixedEvaluationProduct_of_yr X T hT ρ n β a Y hM hP yr hyr hbase
  obtain ⟨L, hL⟩ := stableMapQuotientMarkedLinesExist X T hT n β ρ
  let cone := H.presentation
  let D : FiniteBorelDescendantStage PUnit.{1} n (2 * s) (4 * s) Z B' :=
    { orientation := o, P := P, p := p, pr := pr
      M := fun _ => a.mixed q, hM := fun _ => hM
      E := fun _ => cone.bundle, hE := fun _ => cone.bundleDM
      bundle := fun _ => cone.projection, flat := fun _ => cone.projectionFlat
      rank := fun _ => r₁, pureDim := fun _ => cone.projectionDim
      v := fun _ => m
      homotopy := fun _ => by
        rw [show m + ((2 * s : ℕ) : ℤ) = ((2 * s : ℕ) : ℤ) + r₀ - r₁ by dsimp [m]; omega]
        exact cone.homotopy
      cone := fun _ => closedSubstackFundamentalChowClass cone.bundle cone.bundleDM
        (cone.cone.subcone.inverseImage cone.quotient.left) (m + (2 * s : ℕ) + r₁)
      psi := fun _ i => by
        letI := isInvertible_pullback_quotientMarkedLine X T hT n β ρ i
          hM.1 (a.toQuotient q).left (hL i)
        exact firstChernChowOperation (a.mixed q) hM
          (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback (a.toQuotient q).left (L i)))
      hP := hP, ev := fun _ => ev, proper := fun _ => marks.2.2.2.1 }
  exact ⟨rep, yr, hP, ev, D, hchart, marks, rfl, HEq.rfl, rfl, HEq.rfl, HEq.rfl,
    fun _ => ⟨rfl, rfl, rfl, HEq.rfl, rfl, HEq.rfl, HEq.rfl⟩⟩

end HodgeAtoms
