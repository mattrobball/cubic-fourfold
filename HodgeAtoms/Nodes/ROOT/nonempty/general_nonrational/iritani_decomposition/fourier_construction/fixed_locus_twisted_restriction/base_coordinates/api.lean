module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.partition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.partition.expansion.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.represented_localization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.coarse_fixed
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cleared_fiber.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.complexPoint_continuousSMul
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.common_lifts
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.capped_decomposition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stage_functional
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.represented_point
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.isogeny_action.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.character_ratio
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stage_law
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ordinary_classes
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.transferred_cycle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cover_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.projective_tests
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.mapped_cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.test_maps
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.stackActionMixedQuotientMapAlong.api
import all HodgeAtoms.Nodes.Concepts.is_geometric_stable_map_borel_stage
import all HodgeAtoms.Nodes.Concepts.is_stable_map_associated_borel_stage
import all HodgeAtoms.Nodes.Concepts.stable_map_finite_borel_stage
import all HodgeAtoms.Nodes.Concepts.is_algebraic_associated_bundle
import all HodgeAtoms.Nodes.Concepts.borel_associated_bundle_chart
import all HodgeAtoms.Nodes.change.geometric_borel_evaluation_projections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.base_iso
import HodgeAtoms.Nodes.Concepts.borel_associated_bundle_chart.api
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.stage_eval_comparison
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import all HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.mkStandardStablePair
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.base_coordinates
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.base_coordinates
public noncomputable section
open CategoryTheory.Limits
open CategoryTheory
open MonoidalCategory CartesianMonoidalCategory

open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack _root_.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj Bicategory Pseudofunctor.StrongTrans MonoidalCategory TensorProduct Classical

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Laur" => LaurentPolynomial ℂ

set_option quotPrecheck false in
local notation "qMap" W:max => stackActionQuotientForget T (W).stack (W).action

local notation "Rep(" U ")" => (StackOver.mk (schemeStack (Over.left U)) (schemeStackMap (Over.hom U)) : StackOver S)
/-- A represented evaluation over the base of a chart has the chart's projective coordinate. -/
theorem bigJFixed_projection_of_chart {s : ℕ} {B P : Over S} {W : StackOver S}
    (bM : StackOver.Hom W Rep(B)) (ev : StackOver.Hom W Rep(P))
    (π : P ⟶ B) (br : StackOver.Hom Rep(B) Rep(B))
    (hev : ev.left.vcomp (schemeStackMap π.left) = bM.left.vcomp br.left)
    (hbr : ∀ (V : AlgebraicGeometry.Scheme.{0})
      (x : (schemeStack B.left).toSchPseudofunctor.obj ⟨Opposite.op V⟩),
      ((br.left.app ⟨Opposite.op V⟩).toFunctor.obj x).down.as = x.down.as)
    (eB : ComplexPoint B ≃ₜ borelApproximation PUnit.{1} s)
    (ψ : B ≅ (standardProjectiveO1 s).1)
    (hψ : ∀ x, Point.map ψ.hom x = standardProjectiveComplexPointMap s
      (finiteModelProjectiveProjection PUnit.{1} s (eB x))) :
    ∀ heq : W = W,
    let e : StackOver.Hom W Rep(P) := eqToHom (congrArg StackOver.toOver heq) ≫ ev
    ∃ ψ : B ≅ (standardProjectiveO1 s).1,
    ∀ (Z : Over S) (u : StackOver.Hom Rep(Z) W) (c : Z ⟶ P)
      (l : Z ⟶ (standardProjectiveO1 s).1),
      schemeStackMap c.left = u.left.vcomp e.left →
      schemeStackMap l.left = (u.left.vcomp bM.left).vcomp (schemeStackMap ψ.hom.left) →
      ∀ w : ComplexPoint Z, Point.map l w = standardProjectiveComplexPointMap s
        (finiteModelProjectiveProjection PUnit.{1} s (eB (Point.map π (Point.map c w)))) := by
  intro heq
  have hid : eqToHom (congrArg StackOver.toOver heq) ≫ ev = ev := by
    rw [eqToHom_refl, Category.id_comp]
  rw [hid]
  refine ⟨ψ, ?_⟩
  have hbr_id : br.left = 𝟙 (schemeStack B.left).toSchPseudofunctor := by
    apply strongTrans_eq_of_pt
    intro V x
    congr 1
    exact ULift.ext (Discrete.ext (hbr V x))
  have hev_base : ev.left.vcomp (schemeStackMap π.left) = bM.left := by
    rw [hev, hbr_id]
    apply strongTrans_eq_of_pt
    intro V x
    rfl
  intro Z u c l hcu hlu w
  rw [← hψ]
  rw [← hev_base] at hlu
  have assoc : ∀ {I J K L : StackInGroupoids.{0}} (f : StackInGroupoids.Hom I J)
      (g : StackInGroupoids.Hom J K) (h : StackInGroupoids.Hom K L),
      (f.vcomp g).vcomp h = f.vcomp (g.vcomp h) :=
    fun f g h => Category.assoc (obj := StackInGroupoids.{0}) f g h
  rw [← assoc u.left ev.left, ← hcu] at hlu
  apply Over.OverMorphism.ext
  have he := congrArg (fun f : StackInGroupoids.Hom (schemeStack Z.left)
        (schemeStack (standardProjectiveO1 s).1.left) =>
      ((f.app ⟨Opposite.op S⟩).toFunctor.obj ⟨⟨w.left⟩⟩).down.as) hlu
  exact he

theorem bigJFixed_base_coordinates (Y : SmoothProjectiveComplexVariety)
    [ModObj (TauCeti.SplitTorus.groupScheme ℂ (Fin 1)).X Y.over] (n : ℕ)
    (d : effectiveNumericalCurveClasses Y.structureMap) (_hd : d ≠ 0 ∨ 3 ≤ n)
    (j : representedStableMapNumericalFiber Y d) [orig : ModObj (T).X Y.over] :
    letI : MulAction (𝟙_ (Over S) ⟶ (TauCeti.SplitTorus.groupScheme ℂ (Fin 1)).X) (ComplexPoint Y.over) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint Y.over) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint Y.over) := complexPoint_continuousSMul Y.over
    let β := j.val.2
    let hT : IsSplitTorusOver T := ⟨ULift (Fin 1), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
    let X₀ := stableMapEquivariantChowStack Y T hT n β (𝟙 T)
    let good := fun (s : ℕ) (stage : FiniteBorelDescendantStage PUnit.{1} n s (2 * s)
      (borelApproximation (ComplexPoint Y.over) s) (borelApproximation PUnit s)) =>
      IsGeometricStableMapBorelStage Y n β s stage
    ∀ (k0 s : ℕ) (hc : X₀.toStackOver.chowDimension - (k0 : ℤ) < ((s+1 : ℕ) : ℤ))
      (D : FiniteBorelDescendantStage PUnit.{1} n s (2*s)
        (borelApproximation (ComplexPoint Y.over) s) (borelApproximation PUnit.{1} s)),
      good s D → bigJFixed_projection_tests X₀ k0 s hc D := by
  classical
  intro β hT X₀ good k0 s hc D hgood
  let _ : MulAction (𝟙_ (Over S) ⟶ (TauCeti.SplitTorus.groupScheme ℂ (Fin 1)).X)
      (ComplexPoint Y.over) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let _ : MulAction ℂˣ (ComplexPoint Y.over) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let _ : ContinuousSMul ℂˣ (ComplexPoint Y.over) := complexPoint_continuousSMul Y.over
  let m := X₀.toStackOver.chowDimension
  have hc1 : m - (m+1) < ((s+1 : ℕ) : ℤ) := by omega
  let a := mkStandardStablePair (k := ℂ) (r := 1) (m+1) m (s + 1) hc1
  let _ := a.pair.action
  let q := stackActionQuotientForget T X₀.stack X₀.action
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hassoc⟩ := hgood
  obtain ⟨_, Yb, eB, eY, coordinates, labels, cover, rep, yr, hcoord, hchart, hAlg, hMix,
    hInt, hNoeth, hProj, hFT, hP, br, ev, marks, lines, inv, hstage⟩ := hassoc
  have := D.hausdorff
  have := D.compact
  have := D.charts
  let B := a.pair.quotient
  let P_prod := ∏ᶜ (fun _ : Fin n => Yb)
  have hcψ : m - (m+1) < (s + 1 : ℤ) := by omega
  have heB : ∀ u : ComplexPoint a.pair.torsorObject.E,
      eB (Point.map a.pair.torsorObject.π u) =
        TauCeti.BalancedProduct.mk ℂˣ (coordinates u) PUnit.unit :=
    fun u => (((borelAssociatedBundleChart_iff s a.pair.torsorObject.E Y.over a.pair.quotient Yb
      a.pair.torsorObject.π cover coordinates eB eY).mp hchart).2 u).1
  obtain ⟨ψ, hψ⟩ := bigJFixed_base_iso s (m+1) m hcψ eB coordinates labels hcoord heB
  let bM := StackOver.twoFibreProductSnd q a.classifying
  let π : (Over.map B.hom).obj P_prod ⟶ B := Over.homMk P_prod.hom rfl
  have hbr := mixedAssociatedBundleQuotientChart_br_eq_id Y T (𝟙 T) a Yb cover rep br yr
    hAlg hMix marks.1 marks.2.1 marks.2.2.1
  rw [hstage]
  exact bigJFixed_projection_of_chart bM ev π br marks.2.2.2.2.1 hbr eB ψ hψ

end HodgeAtoms
