module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.eval_bf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.Classes.classes.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.single_pairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.cotangent_morphism_descent_on_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.cotangent_morphism_descent_on_square.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.square.target_differentials
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.curve_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.curve_perturbation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.test_differential
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.chart_derivation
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



set_option cleanup.letToHave false

/-- For one test, if the signed section of the ordinary differential of a class perturbs one fixed-source lift to another on all lifted charts, its signed trace class translates the first lift to the second. -/
theorem stableMapTraceKernel_translate
    {S Y : Scheme.{0}} (z : Y ⟶ S) [Smooth z] (moduli : StackOver S)
    {B C : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom moduli.X B)
    (q : StackInGroupoids.Hom C B) :
    let M := moduli.X
    let U := twoFibreProductStack p q
    let π : StackInGroupoids.Hom U M := TauCeti.Stack.twoFiberProduct.fst p q
    ∀ (hM : IsDeligneMumford M) (hU : IsDeligneMumford U)
      (b : StackInGroupoids.Hom B (schemeStack S))
      (F : StackInGroupoids.Hom U (schemeStack Y))
      (hc : hasAffineNodalSchemeCharts π)
      (Ω : Modules (schemeStack Y)) (K : Der M)
      (hΩ : SheafOfModules.isFiniteLocallyFree
        (ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor)) Ω),
    let TY := (ihom Ω).obj (𝟙_ (Modules (schemeStack Y)))
    ∀ (hTY : SheafOfModules.isFiniteLocallyFree
        (ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor)) TY)
      (k : (DerivedCategory.singleFunctor (Modules U) 0).obj
        (dmModulePullbackObj (SDM Y) hU F Ω) ⟶ (dmStackDerivedPullback π hM hU).obj K)
      (sign : Bool) (t : SquareZeroLiftingTest p b)
      (model : StableMapCurveModel z p q F t.T t.g)
      (w : StableMapLiftWitness z p q b F hM hU TY t model),
    let pairY := (traceKernel_single_pairing (X := schemeStack Y) Ω hΩ hTY).choose
    let P := twoFibreProductStack π t.g.left
    let πP : StackInGroupoids.Hom P (schemeStack t.T.left) :=
       TauCeti.Stack.twoFiberProduct.snd.{1, 0} π t.g.left
    let fP : StackInGroupoids.Hom P (schemeStack Y) :=
       (TauCeti.Stack.twoFiberProduct.fst.{1, 0} π t.g.left).vcomp F
    let hP := dmStackFibreProduct_isDeligneMumford π t.g.left hU hM (SDM t.T.left)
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
        (@dmTraceKernelClass S moduli U (schemeStack Y) π F hU hM (SDM Y) Ω TY K hΩ hTY pairY hc k t.T t.g J i x)
    let torsor (hne : Nonempty Lift) : AddTorsor (Sheaf.H FJ 0) Lift := w.liftTorsor hne
    ∀ (a : dmExtGroup hM (SDM t.T.left) t.g.left K J 0) (l m : Lift),
    let φ := dmTraceKernel_test_differential π F t.g.left hM hU (SDM Y) (SDM t.T.left) Ω J K hΩ k a
    let G := modulePullback (structureSheafCommRing P.toSchPseudofunctor)
      (structureSheafCommRing (ofAlgSpace model.X).toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism model.r hP (algebraicSpace_isDeligneMumford model.X))
    let σ := dmTraceKernel_chart_derivation (SDM Y) (SDM t.T.left) hP fP πP model.X model.r Ω J hΩ
      ((restrictModuleToSchemeCharts model.X).map (G.map φ))
    letI := torsor ⟨l⟩
    (∀ A : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace model.X).toSchPseudofunctor)
        (fun Q : SchemeChartEtaleObjectData (ofAlgSpace model.X).toSchPseudofunctor => Q.object),
      let v := coeff.hom.hom.app (op A) (σ.val.app (op A) (1 : (O model.X).obj.obj (op A)))
      fixedSourceChartPerturbation t.i t.hi t.b' z w.j model.π w.π' w.sq model.f hf
        l m A (if sign then -v else v)) →
      (if sign then -(toH 0 a) else toH 0 a) +ᵥ l = m := by
  intro M U π hM hU b F hc Ω K hΩ TY hTY k sign t model w pairY P πP fP hP J hf FModule FJ Lift
    coeff toH torsor a l m φ G σ H
  refine fixedSourceLift_vadd_of_chart t.i t.hi t.b' z w.j model.π w.π' w.sq
    w.flat model.f hf (torsor ⟨l⟩) (w.liftTorsorAction ⟨l⟩)
    l m (if sign then -(toH 0 a) else toH 0 a) ?_
  intro V
  have hv := stableMapTraceKernel_zero_chart moduli π F hU hM (SDM Y) Ω K hΩ hTY hc
    k t.T t.g J a model.X model.r FJ coeff sign V
  refine (congrArg (fixedSourceChartPerturbation t.i t.hi t.b' z w.j model.π w.π' w.sq
    model.f hf l m V) hv).mpr ?_
  exact H V

end HodgeAtoms.Stack
