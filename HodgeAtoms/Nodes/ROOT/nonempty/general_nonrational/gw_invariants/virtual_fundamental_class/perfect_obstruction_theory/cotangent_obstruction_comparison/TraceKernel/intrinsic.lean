module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.eval_bf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.Classes.classes.api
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

/-- It suffices to evaluate the two intrinsic cotangent classes against the recovered
target differential. The sign choices can be made independently in degrees zero and one. -/
theorem stableMapCotangentComparisonRaw_of_intrinsic
    {S Y : Scheme.{0}} (y : Y ⟶ S) [Smooth y] {moduli : StackOver S}
    {B C : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom moduli.X B) (q : StackInGroupoids.Hom C B)
    (b : StackInGroupoids.Hom B (schemeStack S))
    (F : StackInGroupoids.Hom (twoFibreProductStack p q) (schemeStack Y))
    (hM : IsDeligneMumford moduli.X) (hB : IsAlgebraicStack B)
    (hU : IsDeligneMumford (twoFibreProductStack p q))
    (hp : HasSeparatedUnramifiedDiagonal p)
    (A : RelativeDmCotangentPresentation p)
    (E : Der moduli.X) (φ : E ⟶ A.cotangentObject hM hB)
    (TY : Modules (schemeStack Y))
    (t : SquareZeroLiftingTest p b)
    (model : StableMapCurveModel y p q F t.T t.g)
    (w : StableMapLiftWitness y p q b F hM hU TY t model)
    (e : DmObstructionGroupEquivalences (moduli := moduli)
      (TauCeti.Stack.twoFiberProduct.fst.{1, 0} p q) F hM hU (SDM Y) E TY)
    (neg : ℤ → Bool) (Ω : Modules (schemeStack Y))
    (hΩ : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor)) Ω)
    (hTY : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor)) TY)
    [pairY : ExactPairing ((DerivedCategory.singleFunctor (Modules (schemeStack Y)) 0).obj TY)
      ((DerivedCategory.singleFunctor (Modules (schemeStack Y)) 0).obj Ω)] :
    let U := twoFibreProductStack p q
    let πU : StackInGroupoids.Hom U moduli.X := TauCeti.Stack.twoFiberProduct.fst p q
    let L := dmStackDerivedPullback πU hM hU
    let N := (DerivedCategory.singleFunctor (Modules U) 0).obj (dmModulePullbackObj (SDM Y) hU F Ω)
    let K := A.cotangentObject hM hB
    ∀ (hc : hasAffineNodalSchemeCharts πU) (k : N ⟶ L.obj E) (s : N ⟶ L.obj K),
    k ≫ L.map φ = s →
    IsTraceKernelFamily moduli πU F hU hM (SDM Y) Ω TY E hΩ hTY hc k e →
    let P := twoFibreProductStack πU t.g.left
    let πP : StackInGroupoids.Hom P (schemeStack t.T.left) :=
       TauCeti.Stack.twoFiberProduct.snd.{1, 0} πU t.g.left
    let fP : StackInGroupoids.Hom P (schemeStack Y) :=
       (TauCeti.Stack.twoFiberProduct.fst.{1, 0} πU t.g.left).vcomp F
    let hP := dmStackFibreProduct_isDeligneMumford πU t.g.left hU hM (SDM t.T.left)
    let Z := twoFibreProductStack p t.h'
    let z : StackInGroupoids.Hom Z (schemeStack t.T') :=
       TauCeti.Stack.twoFiberProduct.snd.{1, 0} p t.h'
    let D := twoFibreProductStack z z
    let J := comparisonIdeal t.i
    let hf := model.hf.trans (congrArg (fun u => model.π ≫ AlgSpace.ofScheme.map u) t.hbT.symm)
    letI : HasExt.{1} (Sheaf (Et model.X) AddCommGrpCat.{1}) :=
       hasExt_of_enoughInjectives _
    let FModule := fixedSourceChartCoefficientModule t.i t.b' y model.X model.π model.f hf
    let FJ := (SheafOfModules.toSheaf (O model.X)).obj FModule
    let Lift := {k : w.X' ⟶ AlgSpace.ofScheme.obj Y //
       w.j ≫ k = model.f ∧ k ≫ AlgSpace.ofScheme.map y = w.π' ≫ AlgSpace.ofScheme.map t.b'}
    let coeff := (SheafOfModules.toSheaf (O model.X)).mapIso w.coeffModule
    let toH (i : ℕ) (x : dmExtGroup hM (SDM t.T.left) t.g.left K J i) :=
      dmCohomClassInFixedSource (SDM Y) (SDM t.T.left) hP fP πP model.X model.r TY J coeff i
        (dmTraceKernelClass moduli πU F hU hM (SDM Y) Ω TY K hΩ hTY hc s t.T t.g J i x)
    let ob := fixedSourceObstructionClass t.i t.hi t.b' y w.j model.π w.π' w.sq w.flat model.f hf
    let torsor (hne : Nonempty Lift) : AddTorsor (Sheaf.H FJ 0) Lift := w.liftTorsor hne
    (∀ (A' : RelativeDmCotangentPresentation (X := Z) (S := schemeStack t.T') z)
       (Bpres : RelativeDmCotangentPresentation (schemeStackMap t.i))
       (AΔ : RelativeDmCotangentPresentation (X := Z) (S := D)
         (relativeStackDiagonal.{0, 1} (C := Scheme.{0}) z)),
       let P₀ := squareZeroObstructionAndExtensions hM.isAlgebraicStack hB t.i t.hi p hp
         t.g.left t.h' t.γ A A' Bpres AΔ
       let ops := bfSquareZeroPulledClasses hM hB t.i t.hi p hp t.g.left t.h' t.γ A A' Bpres AΔ (𝟙 (A.cotangentObject hM hB))
       (if neg 1 then -(toH 1 ops.1) else toH 1 ops.1) = ob ∧
         ∀ x y : P₀.2.1,
           letI := torsor ⟨w.evaluate y⟩
           (if neg 0 then -(toH 0 (ops.2 x y)) else toH 0 (ops.2 x y)) +ᵥ w.evaluate y = w.evaluate x) →
    StableMapCotangentComparisonRaw y p q b F hM hB hU hp A E φ TY t model w (e.sign neg) := by
  intro U πU L N K hc k s hk he P πP fP hP Z z D J hf FModule FJ Lift coeff toH ob torsor h
  apply (stableMapCotangentComparisonRaw_sign_iff y p q b F hM hB hU hp A E φ TY t model w e neg).2
  dsimp only
  intro A' Bpres AΔ
  have H := IsTraceKernelFamily.bf_classes moduli πU F hU hM (SDM Y) Ω TY p b hB hp A E φ
    hΩ hTY hc k e he s hk t w.hJ A' Bpres AΔ
  constructor
  · rw [H.1]
    exact (h A' Bpres AΔ).1
  · intro x y'
    rw [H.2 x y']
    exact (h A' Bpres AΔ).2 x y'

end HodgeAtoms.Stack
