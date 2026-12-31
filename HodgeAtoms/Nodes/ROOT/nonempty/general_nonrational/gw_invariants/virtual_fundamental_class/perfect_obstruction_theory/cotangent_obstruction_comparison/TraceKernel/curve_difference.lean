module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.eval_bf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.Classes.classes.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.single_pairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.cotangent_morphism_descent_on_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.cotangent_morphism_descent_on_square.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.square.target_differentials
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.curve_translate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.curve_diagonal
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



/-- One uniform sign compares the contracted intrinsic difference of two lifts to the fixed-source translation between their evaluations. -/
@[blueprint "HodgeAtoms.Stack.stableMapTraceKernel_difference_class"]
theorem stableMapTraceKernel_difference_class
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
      (hρ : IsRepresentableWith (fun _ _ _ => True) ρ)
      (hc : hasAffineNodalSchemeCharts π),
      Nonempty (Cell(C, schemeStack S; q.vcomp b, h)) →
      Nonempty (Cell(M, schemeStack S; p.vcomp b, moduli.toBase)) →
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
        ∀ (hbc : IsIso c),
          ∀ (models : ∀ (T : Over S) [IsAffine T.left]
              (g : StackOver.Hom (schemeOverStack T) moduli),
              StableMapCurveModel z p q F T g)
            (witnesses : ∀ t : SquareZeroLiftingTest p b,
              StableMapLiftWitness z p q b F hM hU TY t (models t.T t.g)),
            (∀ t : SquareZeroLiftingTest p b,
              let model := models t.T t.g
              let w := witnesses t
              let P := twoFibreProductStack π t.g.left
              let πP : StackInGroupoids.Hom P (schemeStack t.T.left) :=
                TauCeti.Stack.twoFiberProduct.snd.{1, 0} π t.g.left
              let fP : StackInGroupoids.Hom P (schemeStack Y) :=
                (TauCeti.Stack.twoFiberProduct.fst.{1, 0} π t.g.left).vcomp F
              let hP := dmStackFibreProduct_isDeligneMumford π t.g.left hU hM (SDM t.T.left)
              let hf := model.hf.trans (congrArg (fun u => model.π ≫ AlgSpace.ofScheme.map u) t.hbT.symm)
              isGammaCoherentLiftSquare p q t.i t.g.left t.h' t.γ w.j model.π w.π' w.sq
                model.r w.r' model.eπ w.eπ' w.eC ∧
              isEvaluationCoefficientIso z t.i t.b' hP fP πP model.X model.π model.f hf
                model.r model.ef model.eπ w.coeffModule ∧
              stableMapEvaluateFormula z p q b F hM hU TY t model w) →
            ∀ (hΩ : SheafOfModules.isFiniteLocallyFree
                (ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor)) Ω)
              (hTY : SheafOfModules.isFiniteLocallyFree
                (ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor)) TY),
            let pairY := (traceKernel_single_pairing (X := schemeStack Y) Ω hΩ hTY).choose
            ∃ sign : Bool, ∀ t : SquareZeroLiftingTest p b,
    let model := models t.T t.g
    let w := witnesses t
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
    letI : HasExt.{1} (Sheaf (Et model.X) AddCommGrpCat.{1}) :=
       hasExt_of_enoughInjectives _
    let FModule := fixedSourceChartCoefficientModule t.i t.b' z model.X model.π model.f hf
    let FJ := (SheafOfModules.toSheaf (O model.X)).obj FModule
    let Lift := {k : w.X' ⟶ AlgSpace.ofScheme.obj Y //
       w.j ≫ k = model.f ∧ k ≫ AlgSpace.ofScheme.map z = w.π' ≫ AlgSpace.ofScheme.map t.b'}
    let coeff := (SheafOfModules.toSheaf (O model.X)).mapIso w.coeffModule
    let toH (i : ℕ) (x : dmExtGroup hM (SDM t.T.left) t.g.left K J i) :=
      dmCohomClassInFixedSource (SDM Y) (SDM t.T.left) hP fP πP model.X model.r TY J coeff i
        (@dmTraceKernelClass S moduli U (schemeStack Y) π F hU hM (SDM Y) Ω TY K hΩ hTY pairY hc (d ≫ inv c) t.T t.g J i x)
    let torsor (hne : Nonempty Lift) : AddTorsor (Sheaf.H FJ 0) Lift := w.liftTorsor hne
    (∀ (A' : RelativeDmCotangentPresentation (X := Z) (S := schemeStack t.T') z₀)
       (Bpres : RelativeDmCotangentPresentation (schemeStackMap t.i))
       (AΔ : RelativeDmCotangentPresentation (X := Z) (S := D)
         (relativeStackDiagonal.{0, 1} (C := Scheme.{0}) z₀)),
       let P₀ := squareZeroObstructionAndExtensions hM.isAlgebraicStack hB t.i t.hi p hp
         t.g.left t.h' t.γ I A' Bpres AΔ
       let ops := bfSquareZeroPulledClasses hM hB t.i t.hi p hp t.g.left t.h' t.γ I A' Bpres AΔ (𝟙 (I.cotangentObject hM hB))
       ∀ x y : P₀.2.1,
           letI := torsor ⟨w.evaluate y⟩
           (if sign then -(toH 0 (ops.2 x y)) else toH 0 (ops.2 x y)) +ᵥ w.evaluate y = w.evaluate x) := by
  intro M U π ρ y hM hU hB hC b F eF hp hρ hc eqC eqM Ω ΩU A TY a a' aS I I' d c K hbc
    models witnesses laws hΩ hTY pairY
  refine (stableMapTraceKernel_diagonal z moduli p q h hM hU hB hC b F eF
    hp hρ hc eqC eqM a a' aS hbc models witnesses laws hΩ).imp ?_
  intro sign H
  intro t model w P πP fP hP Z z₀ D J hf FModule FJ Lift coeff toH torsor
    A' Bpres AΔ P₀ ops x y
  refine stableMapTraceKernel_translate z moduli p q hM hU b F hc Ω K hΩ hTY _
    sign t model w (ops.2 x y) (w.evaluate y) (w.evaluate x)
    ?_
  exact H t A' Bpres AΔ x y

end HodgeAtoms.Stack
