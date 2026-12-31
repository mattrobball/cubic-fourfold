module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.chart_descent_assembly
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.chart_projection_cell
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.test_chart_tail
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_etale_cotangent_complex.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.restricted_chart_factor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.chart_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.curve_differential_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.chart_representable
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.relative_cotangent_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.pullback_top_homology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.chart_factorization.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.curve_chart_endpoints

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.eval_bf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.Classes.classes.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.single_pairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.cotangent_morphism_descent_on_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.cotangent_morphism_descent_on_square.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.square.target_differentials
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.chart_derivation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.test_differential
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.curve_perturbation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.curve_perturbation.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.base_change_two_steps.coefficient_sections.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.chart_agreement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.chart_closed_point.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.stable_restricted_pair
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.test_chart_transfer
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.restricted_pair_difference
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.curve_chart_criterion.api
import StacksFrontier.AlgebraicGeometry.Thickenings.Affine
import HodgeAtoms.Nodes.«def».c.square_zero_thickening.api
public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
open CategoryTheory.Limits CategoryTheory.Abelian Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

attribute [local instance] _root_.Child1 derived_monoidal_structure derived_symmetric_monoidal_tensor
attribute [local instance] HasDerivedCategory.standard

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
set_option cleanup.letToHave false
set_option quotPrecheck false
set_option linter.style.haveILetI false

local notation "Et" X => schemeObjectSite (ofAlgSpace X).toSchPseudofunctor
local notation "O" X => (⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩ :
  Sheaf (Et X) RingCat)
local notation "SDM" T => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Modules" X => DifferentialStackModules X
local notation "Der" X => DerivedCategory (Modules X)

local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g



open HodgeAtoms.Nodes.«def».c.square_zero_thickening

attribute [local irreducible] inducedEtaleRingedToposMorphism squareZeroFibreComparison squareZeroLiftingCellPullback
/-- The pulled-back differential on the closed chart factors through the
diagonal class of the restricted lifts, with reversed endpoints. -/
theorem traceKernel_diagonal_transport
    {S Y : Scheme.{0}} (z : Y ⟶ S) [Smooth z] (moduli : StackOver S)
    {B C : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom moduli.X B)
    (q : StackInGroupoids.Hom C B)
    (h : StackInGroupoids.Hom C (schemeStack S)) :
    let M := moduli.X
    let U := twoFibreProductStack p q
    let π : StackInGroupoids.Hom U M := TauCeti.Stack.twoFiberProduct.fst p q
    let ρ : StackInGroupoids.Hom U C := TauCeti.Stack.twoFiberProduct.snd p q
    let y := schemeStackMap z
    ∀ (hM : IsDeligneMumford M) (hU : IsDeligneMumford U)
      (hB : IsAlgebraicStack B) (hC : IsAlgebraicStack C)
      (b : StackInGroupoids.Hom B (schemeStack S))
      (F : StackInGroupoids.Hom U (schemeStack Y))
      (eF : Cell(U, schemeStack S; F.vcomp y, ρ.vcomp h))
      (hp : HasSeparatedUnramifiedDiagonal p)
      (hρ : IsRepresentableWith (fun _ _ _ => True) ρ),
      let Ω := (sheafDifferentialPair
        (inducedEtaleRingedToposMorphism y (SDM S) (SDM Y)).structureMap).1
      let ΩU := (modulePullback (structureSheafCommRing (schemeStack Y).toSchPseudofunctor)
        (structureSheafCommRing U.toSchPseudofunctor) (inducedEtaleRingedToposMorphism F (SDM Y) hU)).obj Ω
      let A := (DerivedCategory.singleFunctor (Modules U) 0).obj ΩU
      let TY := (ihom Ω).obj (𝟙_ (Modules (schemeStack Y)))
      ∀ (a : SmoothAtlas B.toSchPseudofunctor)
        (a' : SmoothAtlas C.toSchPseudofunctor)
        (aS : SmoothAtlas (schemeStack S).toSchPseudofunctor),
        let I := RelativeDmCotangentPresentation.ofSmoothAtlas (f := p) hM hB a
        let I' := RelativeDmCotangentPresentation.ofSmoothAtlas (f := ρ) hU hC a'
        let d := (smoothTargetRelativeDifferential z (SDM Y) (SDM S)
          aS hU hC ρ hρ a' h F eF).val
        let c := (RelativeDmCotangentDescent hM hU hB hC p ρ π q
          (twoFibreProductComm p q) I I').val
        let K := I.cotangentObject hM hB
        ∀ (hbc : IsIso c)
          (hΩ : SheafOfModules.isFiniteLocallyFree
            (ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor)) Ω)
          (t : SquareZeroLiftingTest p b)
          (model : StableMapCurveModel z p q F t.T t.g)
          (w : StableMapLiftWitness z p q b F hM hU TY t model),
    let P := twoFibreProductStack π t.g.left
    let πP : StackInGroupoids.Hom P (schemeStack t.T.left) :=
       TauCeti.Stack.twoFiberProduct.snd.{1, 0} π t.g.left
    let fP : StackInGroupoids.Hom P (schemeStack Y) :=
       (TauCeti.Stack.twoFiberProduct.fst.{1, 0} π t.g.left).vcomp F
    let hP := dmStackFibreProduct_isDeligneMumford π t.g.left hU hM (SDM t.T.left)
    let Z := twoFibreProductStack p t.h'
    let z₀ : StackInGroupoids.Hom Z (schemeStack t.T') :=
       TauCeti.Stack.twoFiberProduct.snd.{1, 0} p t.h'
    let D := twoFibreProductStack z₀ z₀
    let J := comparisonIdeal t.i
    let hf := model.hf.trans (congrArg (fun u => model.π ≫ AlgSpace.ofScheme.map u) t.hbT.symm)
    isGammaCoherentLiftSquare p q t.i t.g.left t.h' t.γ w.j model.π w.π' w.sq
      model.r w.r' model.eπ w.eπ' w.eC →
    stableMapEvaluateFormula z p q b F hM hU TY t model w →
    ∀ (A' : RelativeDmCotangentPresentation (X := Z) (S := schemeStack t.T') z₀)
       (Bpres : RelativeDmCotangentPresentation (schemeStackMap t.i))
       (AΔ : RelativeDmCotangentPresentation (X := Z) (S := D)
         (relativeStackDiagonal.{0, 1} (C := Scheme.{0}) z₀)),
       let P₀ := squareZeroObstructionAndExtensions hM.isAlgebraicStack hB t.i t.hi p hp
         t.g.left t.h' t.γ I A' Bpres AΔ
       let ops := bfSquareZeroPulledClasses hM hB t.i t.hi p hp t.g.left t.h' t.γ I A' Bpres AΔ (𝟙 (I.cotangentObject hM hB))
       ∀ x y : P₀.2.1,
    let φ := dmTraceKernel_test_differential π F t.g.left hM hU (SDM Y) (SDM t.T.left) Ω J K hΩ (d ≫ inv c) (ops.2 x y)
    let ChartsX := InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace model.X).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace model.X).toSchPseudofunctor => A.object)
    let hj := squareZeroBaseChange_nilpotent t.i t.hi w.j model.π w.π' w.sq
    let invariance := exists_algebraic_space_etale_nilpotent_thickening_lift w.j hj
    let lift := invariance.choose
    let cell := invariance.choose_spec.choose_spec.choose_spec.choose
    ∀ (A₀ : ChartsX) (_aff : IsAffine A₀.U),
      let A₁ := lift.functor.obj A₀
      let jA := AlgSpace.ofScheme.preimage (A₀.chart.inv ≫ cell.app A₀ ≫ A₁.chart.hom)
      let πA' := schemeChartToBase A₁ (algebraicSpaceStackMap w.π')
      let fA := schemeChartToBase A₀ (algebraicSpaceStackMap model.f)
      ∀ (gA kA : A₁.U ⟶ Y),
        A₁.toX.vcomp (algebraicSpaceStackMap (w.evaluate y).val) = schemeStackMap gA →
        A₁.toX.vcomp (algebraicSpaceStackMap (w.evaluate x).val) = schemeStackMap kA →
      let hs := localLift_chartCompatibility t.i t.hi t.b' z w.j model.π w.π' w.sq model.f hf A₀
      traceKernel_chart_factorization z t.i t.hi hP fP πP model.r model.π model.f model.ef model.eπ
        φ A₀ jA πA' hs.1 hs.2.1 gA kA := by
  intro M U π ρ y₀ hM hU hB hC b F eF hp hρ Ω ΩU A TY a a' aS I I' d c K hbc hΩ t model w
    P πP fP hP Z z₀ D J hf hsq hev A' Bpres AΔ P₀ ops x y φ ChartsX hj invariance lift cell
    A₀ aff A₁ jA πA' fA gA kA eg ek hs
  let πA := schemeChartToBase A₀ (algebraicSpaceStackMap model.π)
  have hc := (isSquareZeroThickening_iff jA).mp hs.2.1
  haveI affB₁ : IsAffine A₁.U := Stacks.Thickenings.isAffine_of_isThickening
    (Stacks.Thickenings.isThickening_of_ker_pow_eq_bot jA hc.1 (n := 1) hc.2)
  let t₀ := model.r.vcomp πP
  have hpair := traceKernel_stable_restricted_pair (moduli := moduli) z p q b F hM hU TY t model w hev
    (U := A₀.U) (V := A₁.U) (j := jA) πA A₁.toX πA' hs.1.w.symm
  have hclosed := traceKernel_chart_closed_point (M := moduli.X) (N := B) (C := C)
    p q t.i t.g.left t.h' t.γ w.j model.π w.π' w.sq model.r w.r' model.eπ w.eπ' w.eC
    hsq hj A₀ hs.1.w.symm
  refine traceKernel_chart_factorization_intro z t.i t.hi hP fP πP model.r model.π model.f model.ef model.eπ
    φ A₀ jA πA' hs.1 hs.2.1 gA kA ?_
  intro cΩ cJ mΩ mJ hn
  let ea := Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) A₀.toX model.eπ ≪≫ cJ
  refine (hclosed ea).elim fun eb he => ?_
  refine he.elim fun eclosed hclosed' => ?_
  refine (hpair eb x y).elim fun x₁ hx => ?_
  refine hx.elim fun y₁ hy => ?_
  have ey₁ := hy.2.2.1.trans eg
  have ex₁ := hy.2.2.2.trans ek
  let r₁ : (schemeStack A₁.U).toSchPseudofunctor ⟶ (twoFibreProductStack q t.h').toSchPseudofunctor := A₁.toX.vcomp w.r'
  let q₁ := TauCeti.Stack.twoFiberProduct.fst.{1,0} q t.h'
  let q₂ := TauCeti.Stack.twoFiberProduct.snd.{1,0} q t.h'
  let c₁ := r₁ ≫ q₁
  let gu : (schemeStack A₀.U).toSchPseudofunctor ⟶ (moduli.X).toSchPseudofunctor := (schemeStackMap πA).vcomp t.g.left
  let hu : (schemeStack A₁.U).toSchPseudofunctor ⟶ (B).toSchPseudofunctor := (schemeStackMap πA').vcomp t.h'
  let δ : Cell(schemeStack A₁.U, B; c₁.vcomp q, hu) :=
    (α_ r₁ q₁ q) ≪≫ Bicategory.whiskerLeftIso r₁ (twoFibreProductComm q t.h') ≪≫
      (α_ r₁ q₂ t.h').symm ≪≫ Bicategory.whiskerRightIso eb t.h'
  let W := twoFibreProductStack p hu
  let lZ : W.toSchPseudofunctor ⟶ moduli.X.toSchPseudofunctor := TauCeti.Stack.twoFiberProduct.fst.{1,0} p hu
  let sZ : W.toSchPseudofunctor ⟶ (schemeStack A₁.U).toSchPseudofunctor := TauCeti.Stack.twoFiberProduct.snd.{1,0} p hu
  let θZ : Cell(W, B; lZ.vcomp p, (sZ.vcomp c₁).vcomp q) :=
    twoFibreProductComm p hu ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) sZ δ.symm ≪≫ (α_ sZ c₁ q).symm
  let m := twoFibreProductLift.{0,1,0,1} p q lZ (sZ ≫ c₁) θZ
  let η := twoFibreProductLift_sndIso.{0,1,0,1} p q lZ (sZ ≫ c₁) θZ
  let γu := squareZeroLiftingCellPullback (X := moduli.X) (S := B) hs.1.w.symm p t.g.left t.h' t.γ
  let v := squareZeroBaseChangedPoint (X := moduli.X) (S := B) jA p gu hu γu
  let pair := squareZeroBaseChangedLiftPairSquare_exists (X := moduli.X) (S := B) jA p gu hu γu y₁ x₁
  let hW := (squareZeroBaseChange_isDeligneMumford hM.isAlgebraicStack hB p hp hu).1
  let hq := (squareZeroBaseChange_isDeligneMumford hM.isAlgebraicStack hB p hp hu).2
  let proj : StackInGroupoids.Hom W (schemeStack A₁.U) := sZ
  let hD := dmRelativeSelfProduct_isDeligneMumford hW (SDM A₁.U) proj
  let a₁ := schemeStackSmoothAtlas A₁.U
  let C₁ := RelativeDmCotangentPresentation.ofSmoothAtlas (f := schemeStackMap z) (SDM Y) (SDM S).isAlgebraicStack aS
  let C₂ := RelativeDmCotangentPresentation.ofSmoothAtlas (f := proj) hW (SDM A₁.U).isAlgebraicStack a₁
  let B₁ := RelativeDmCotangentPresentation.ofSmoothAtlas (f := schemeStackMap jA) (SDM A₀.U) (SDM A₁.U).isAlgebraicStack a₁
  let D₁ := RelativeDmCotangentPresentation.ofSmoothAtlas
    (f := relativeStackDiagonal.{0,1} (C := Scheme.{0}) proj) hW hD.isAlgebraicStack
    (Classical.choice hD.isAlgebraicStack.nonempty_smoothAtlas)
  let g := inducedEtaleRingedToposMorphism (X := W) (X' := schemeStack A₀.U) v.1 hW (SDM A₀.U)
  let hK := (derivedPullbackTopHomology_isIso g (dmEtaleCotangentComplex (X := W) (S := schemeStack A₁.U) proj hW (SDM A₁.U)) 0
    (dmEtaleCotangentComplex_isLE proj hW (SDM A₁.U))).choose
  let hΔ := (derivedPullbackTopHomology_isIso g
    (dmEtaleCotangentComplex (X := W) (S := twoFibreProductStack proj proj) (relativeStackDiagonal.{0,1} (C := Scheme.{0}) proj) hW hD) (-1)
    (dmEtaleDiagonalCotangent_isLE (W := W) (V := schemeStack A₁.U) hW proj hq hD)).choose
  let gY := inducedEtaleRingedToposMorphism (schemeStackMap fA) (SDM Y) (SDM A₀.U)
  let hL := (derivedPullbackTopHomology_isIso gY (dmEtaleCotangentComplex (schemeStackMap z) (SDM Y) (SDM S)) 0
    (dmEtaleCotangentComplex_isLE (schemeStackMap z) (SDM Y) (SDM S))).choose
  let l : StackInGroupoids.Hom P U := TauCeti.Stack.twoFiberProduct.fst.{1,0} π t.g.left
  let R : StackInGroupoids.Hom (schemeStack A₀.U) P := A₀.toX.vcomp model.r
  let ef : Cell(schemeStack A₀.U, schemeStack Y; schemeStackMap fA, R.vcomp fP) := (cΩ.symm ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) A₀.toX model.ef.symm) ≪≫
    (Bicategory.associator (B := SchPseudofunctor.{0}) A₀.toX model.r fP).symm
  let et : Cell(schemeStack A₀.U, schemeStack t.T.left; schemeStackMap πA, R.vcomp πP) := (cJ.symm ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) A₀.toX model.eπ.symm) ≪≫
    (Bicategory.associator (B := SchPseudofunctor.{0}) A₀.toX model.r πP).symm
  let eL := eclosed ≪≫ (Bicategory.associator (B := SchPseudofunctor.{0}) A₀.toX model.r l).symm
  let τ : Cell(schemeStack A₀.U, schemeStack Y; schemeStackMap fA, v.1.vcomp (m.vcomp F)) := ef ≪≫ (Bicategory.associator (B := SchPseudofunctor.{0}) R l F).symm ≪≫ Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) eL.symm F ≪≫ (Bicategory.associator (B := SchPseudofunctor.{0}) v.1 m F)
  letI : IsIso (CategoryTheory.Bicategory.rightAdjointSquare.hcomp (B := SchPseudofunctor.{0}) eF.hom η.hom) := by
    dsimp [CategoryTheory.Bicategory.rightAdjointSquare.hcomp]
    infer_instance
  let e := asIso (CategoryTheory.Bicategory.rightAdjointSquare.hcomp (B := SchPseudofunctor.{0}) eF.hom η.hom)
  have hr := traceKernel_chart_representable (M := moduli.X) (N := B) (C := C) (T := schemeStack A₁.U) p q c₁ hu δ hρ
  have hd := traceKernel_curve_differential_descent z (SDM Y) (SDM S) aS (X := U) (S := C)
    hU hC ρ hρ a' h F eF (X' := W) (S' := schemeStack A₁.U) hW (SDM A₁.U) sZ hr a₁ c₁ m η
  letI : IsIso c := hbc
  have hc₁ := traceKernel_chart_descent (M := moduli.X) (N := B) (C := C) (T := schemeStack A₁.U) (Z := W)
    p q c₁ hu δ lZ sZ (twoFibreProductComm p hu) hM hU hW hB hC (SDM A₁.U).isAlgebraicStack I I' C₂ d
  let hA : IsDeligneMumford (schemeStack A₀.U) := SDM A₀.U
  let hY : IsDeligneMumford (schemeStack Y) := SDM Y
  let hT : IsDeligneMumford (schemeStack t.T.left) := SDM t.T.left
  let DΩ := (DerivedCategory.singleFunctor (Modules (schemeStack Y)) 0).obj Ω
  let EJ := (DerivedCategory.singleFunctor (Modules (schemeStack t.T.left)) 0).obj J
  let α := DerivedCategory.Q.map (cotangentDegreeZeroAugmentation_existsUnique
    (inducedEtaleRingedToposMorphism y₀ (SDM S) hY).structureMap).choose
  let aΩ := (dmStackDerivedPullback (schemeStackMap fA) hY hA).map α
  let iΩ := (dmEtaleDerivedTwoMorphism hY hA ef).app DΩ ≪≫ (dmDerivedPullbackCompIso fP R hY hP hA).app DΩ
  let bF := ringedToposSinglePullbackComparison (inducedEtaleRingedToposMorphism F hY hU) 0 Ω
  let pbL := dmStackDerivedPullback (X := U) (X' := P) l hU hP
  let dΩ := (dmDerivedPullbackCompIso F l hY hU hP).hom.app DΩ ≫
      pbL.map bF
  let H := dmStackDerivedPullback R hP hA
  let θ : Cell(schemeStack A₀.U, M; (R.vcomp l).vcomp π, (R.vcomp πP).vcomp t.g.left) :=
    Bicategory.associator (B := SchPseudofunctor.{0}) R l π ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) R (twoFibreProductComm π t.g.left) ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{0}) R πP t.g.left).symm
  let rL : StackInGroupoids.Hom (schemeStack A₀.U) U := R.vcomp l
  let rT : StackInGroupoids.Hom (schemeStack A₀.U) (schemeStack t.T.left) := R.vcomp πP
  let e₀ := (dmDerivedPullbackCompIso π rL hM hU hA).inv.app K ≫
        (dmEtaleDerivedTwoMorphism hM hA θ).hom.app K ≫
        (dmDerivedPullbackCompIso t.g.left rT hM hT hA).hom.app K
  let u := (dmDerivedPullbackCompIso t.g.left (schemeStackMap πA) hM hT hA).symm.app K
  let nt := dmEtaleDerivedTwoMorphism hT hA et
  let β := ringedToposSinglePullbackComparison gY 0 Ω
  let γ := ringedToposSinglePullbackComparison
    (inducedEtaleRingedToposMorphism (schemeStackMap πA) hT hA) 0 J
  let k := (dmDerivedPullbackCompIso l R hU hP hA).inv.app A
  let ld := (dmStackDerivedPullback rL hU hA).map (d ≫ inv c)
  let P₁ := (dmStackDerivedPullback t.g.left hM hT).obj K
  let a₀ := aΩ ≫ iΩ.hom ≫ H.map dΩ ≫ k ≫ ld ≫ e₀ ≫ nt.inv.app P₁ ≫ u.hom
  have hcoeff := traceKernel_test_chart_tail (Y := Y) (T := t.T.left) (U := A₀.U)
    (L := U) (M := moduli.X) π F t.g.left hM hU Ω J K hΩ (d ≫ inv c) (ops.2 x y)
    model.X model.r model.f model.π model.ef model.eπ A₀.toX fA πA cΩ cJ aΩ (squareZeroEtaleCoefficientMap t.hi hs.2.1 hs.1.w.symm)
  refine traceKernel_restricted_chart_factor z (X := moduli.X) (S := B) hM hB p hp I
    t.T.left t.T' A₀.U A₁.U t.i jA t.hi hs.2.1 πA πA' hs.1.w.symm t.g.left t.h' t.γ
    A' C₂ Bpres B₁ AΔ D₁ fA gA kA C₁ x y hL a₀ x₁ y₁ hy.1 hy.2.1 hK hΔ
    (m.vcomp F) (c₁.vcomp h) e τ _ ey₁ ex₁ hcoeff ?_
  let eps := twoFibreProductLift_fstIso.{0,1,0,1} p q lZ (sZ ≫ c₁) θZ
  have hcell := traceKernel_chart_projection_cell (M := moduli.X) (T := schemeStack t.T.left)
    (U := U) (W := W) (A := schemeStack A₀.U) (P := P) (X := ofAlgSpace model.X)
    π t.g.left v.1 m lZ l πP (twoFibreProductComm π t.g.left)
    A₀.toX model.r (schemeStackMap πA) (algebraicSpaceStackMap model.π)
    model.eπ cJ eps v.2.1 eclosed hclosed'
  have hpaste := traceKernel_chart_descent_assembly (Y := schemeStack Y) (U := U) (P := P)
    (W := W) (A := schemeStack A₀.U) (M := moduli.X) (T := schemeStack t.T.left)
    hY hU hP hW hA hM hT F l R m v.1 (schemeStackMap fA) ef eL π t.g.left lZ rT
    (schemeStackMap πA) et θ eps v.2.1 hcell α K bF (d ≫ inv c) d _ _ _ _ hd hc₁
  refine Eq.trans ?_ (hpaste.trans ?_)
  · congr 1
  · congr 1

end HodgeAtoms.Stack
