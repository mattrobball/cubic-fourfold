module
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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.curve_chart_criterion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.diagonal_transport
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

/-- On a lifted affine chart, the relative diagonal evaluated on a function
is the difference of its values under the two lifts. -/
theorem traceKernel_diagonal_chart_value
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
        jA ≫ gA = fA → jA ≫ kA = fA → gA ≫ z = kA ≫ z →
      ∀ (W : Y.Opens) (u : Γ(Y,W)) (_h : ⊤ ≤ fA ⁻¹ᵁ W),
      ∀ (_hg : ⊤ ≤ gA ⁻¹ᵁ W) (_hk : ⊤ ≤ kA ⁻¹ᵁ W),
      let hs := localLift_chartCompatibility t.i t.hi t.b' z w.j model.π w.π' w.sq model.f hf A₀
      traceKernel_chart_point_formula z t.i t.hi hP fP πP model.r model.π model.f model.ef model.eπ
        φ A₀ jA πA' hs.1 hs.2.1 gA kA W u := by
  intro M U π ρ y₀ hM hU hB hC b F eF hp hρ Ω ΩU A TY a a' aS I I' d c K hbc hΩ t model w
    P πP fP hP Z z₀ D J hf hsq hev A' Bpres AΔ P₀ ops x y φ ChartsX hj invariance lift cell
    A₀ aff A₁ jA πA' fA gA kA eg ek hgA hkA hbase W u hfB hg hk hs
  exact traceKernel_chart_value_intro z t.i t.hi hP fP πP model.r model.π model.f model.ef model.eπ
    φ A₀ jA πA' hs.1 hs.2.1 gA kA hgA hkA hbase
    (traceKernel_diagonal_transport z moduli p q h hM hU hB hC b F eF hp hρ a a' aS
      hbc hΩ t model w hsq hev A' Bpres AΔ x y A₀ aff gA kA eg ek) W u hg hk

end HodgeAtoms.Stack
