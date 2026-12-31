module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification_public.dmModulePullbackObj
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.SignFamily.defs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.Classes.classes
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.Classes.classes
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.SignFamily.defs.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.Vanishing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison_public.dmCohomClassInFixedSource.api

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

/-- `dmCohomClassInFixedSource` respects negation of its class according to a boolean. -/
theorem dmCohomClassInFixedSource_if_neg
    {Y T P : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
    (hT : IsDeligneMumford T) (hP : IsDeligneMumford P)
    (f : StackInGroupoids.Hom P Y) (π : StackInGroupoids.Hom P T)
    (X : AlgSpace.{u}) (v : StackInGroupoids.Hom (ofAlgSpace X) P)
    (A : DifferentialStackModules Y) (J : DifferentialStackModules T)
    {F : Sheaf (Et X) AddCommGrpCat.{u + 1}}
    (e : (SheafOfModules.toSheaf (O X)).obj
      (dmTensorCoefficientOnSchemeCharts hY hT hP f π X v A J) ≅ F)
    (n : ℕ) (b : Bool) (z : dmCohomGroup hY hT hP f π A J n) :
    dmCohomClassInFixedSource hY hT hP f π X v A J e n (if b then -z else z) =
      if b then -dmCohomClassInFixedSource hY hT hP f π X v A J e n z
      else dmCohomClassInFixedSource hY hT hP f π X v A J e n z := by
  cases b
  · simp
  · simp only [↓reduceIte]
    exact dmCohomClassInFixedSource_neg hY hT hP f π X v A J e n z

/-- The raw fixed-source class-comparison equations for `e`, with the degree-zero and
degree-one classes negated according to `neg 0` and `neg 1`. -/
theorem stableMapCotangentComparisonRaw_sign_iff
    {S Y : Scheme.{u}} (y : Y ⟶ S) [Smooth y] {moduli : StackOver S}
    {B C : StackInGroupoids.{u}}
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
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p q) F hM hU (SDM Y) E TY)
    (neg : ℤ → Bool) :
    StableMapCotangentComparisonRaw y p q b F hM hB hU hp A E φ TY t model w
      (e.sign neg) ↔
    (let U := twoFibreProductStack p q
     let πU : StackInGroupoids.Hom U moduli.X := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p q
     let P := twoFibreProductStack πU t.g.left
     let πP : StackInGroupoids.Hom P (schemeStack t.T.left) :=
       TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} πU t.g.left
     let fP : StackInGroupoids.Hom P (schemeStack Y) :=
       (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} πU t.g.left).vcomp F
     let hP := dmStackFibreProduct_isDeligneMumford πU t.g.left hU hM (SDM t.T.left)
     let Z := twoFibreProductStack p t.h'
     let z : StackInGroupoids.Hom Z (schemeStack t.T') :=
       TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p t.h'
     let D := twoFibreProductStack z z
     let J := comparisonIdeal t.i
     let hf := model.hf.trans (congrArg (fun u => model.π ≫ AlgSpace.ofScheme.map u) t.hbT.symm)
     letI : HasExt.{u + 1} (Sheaf (Et model.X) AddCommGrpCat.{u + 1}) :=
       hasExt_of_enoughInjectives _
     let FModule := fixedSourceChartCoefficientModule t.i t.b' y model.X model.π model.f hf
     let FJ := (SheafOfModules.toSheaf (O model.X)).obj FModule
     let Lift := {k : w.X' ⟶ AlgSpace.ofScheme.obj Y //
       w.j ≫ k = model.f ∧ k ≫ AlgSpace.ofScheme.map y = w.π' ≫ AlgSpace.ofScheme.map t.b'}
     let coeff := (SheafOfModules.toSheaf (O model.X)).mapIso w.coeffModule
     let toH₀ (x : dmExtGroup hM (SDM t.T.left) t.g.left E J 0) :=
       dmCohomClassInFixedSource (SDM Y) (SDM t.T.left) hP fP πP model.X model.r TY J coeff 0
         (e.equivAt t.T t.g J w.hJ 0 x)
     let toH₁ (x : dmExtGroup hM (SDM t.T.left) t.g.left E J 1) :=
       dmCohomClassInFixedSource (SDM Y) (SDM t.T.left) hP fP πP model.X model.r TY J coeff 1
         (e.equivAt t.T t.g J w.hJ 1 x)
     let ob := fixedSourceObstructionClass t.i t.hi t.b' y w.j model.π w.π' w.sq w.flat model.f hf
     let torsor (hne : Nonempty Lift) : AddTorsor (Sheaf.H FJ 0) Lift := w.liftTorsor hne
     ∀ (A' : RelativeDmCotangentPresentation (X := Z) (S := schemeStack t.T') z)
       (Bpres : RelativeDmCotangentPresentation (schemeStackMap t.i))
       (AΔ : RelativeDmCotangentPresentation (X := Z) (S := D)
         (relativeStackDiagonal.{u, u + 1} (C := Scheme.{u}) z)),
       let P₀ := squareZeroObstructionAndExtensions hM.isAlgebraicStack hB t.i t.hi p hp
         t.g.left t.h' t.γ A A' Bpres AΔ
       let ops := bfSquareZeroPulledClasses hM hB t.i t.hi p hp t.g.left t.h' t.γ A A' Bpres AΔ φ
       (if neg 1 then -(toH₁ ops.1) else toH₁ ops.1) = ob ∧
         ∀ x y : P₀.2.1,
           letI := torsor ⟨w.evaluate y⟩
           (if neg 0 then -(toH₀ (ops.2 x y)) else toH₀ (ops.2 x y)) +ᵥ w.evaluate y = w.evaluate x) := by
  let U := twoFibreProductStack p q
  let πU : StackInGroupoids.Hom U moduli.X := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p q
  let P := twoFibreProductStack πU t.g.left
  let πP : StackInGroupoids.Hom P (schemeStack t.T.left) :=
    TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} πU t.g.left
  let fP : StackInGroupoids.Hom P (schemeStack Y) :=
    (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} πU t.g.left).vcomp F
  let hP := dmStackFibreProduct_isDeligneMumford πU t.g.left hU hM (SDM t.T.left)
  let J := comparisonIdeal t.i
  let hf := model.hf.trans (congrArg (fun u => model.π ≫ AlgSpace.ofScheme.map u) t.hbT.symm)
  letI : HasExt.{u + 1} (Sheaf (Et model.X) AddCommGrpCat.{u + 1}) :=
    hasExt_of_enoughInjectives _
  constructor
  · intro hRaw
    unfold StableMapCotangentComparisonRaw at hRaw
    dsimp only at hRaw ⊢
    intro A' Bpres AΔ
    have h := hRaw A' Bpres AΔ
    simp only [← AddEquiv.toFun_eq_coe, DmObstructionGroupEquivalences.sign_equivAt] at h
    refine ⟨?_, ?_⟩
    · rw [← dmCohomClassInFixedSource_if_neg]
      exact h.1
    · intro x y
      rw [← dmCohomClassInFixedSource_if_neg]
      exact h.2 x y
  · intro hSigned
    dsimp only at hSigned
    unfold StableMapCotangentComparisonRaw
    dsimp only
    intro A' Bpres AΔ
    have h := hSigned A' Bpres AΔ
    simp only [← AddEquiv.toFun_eq_coe, DmObstructionGroupEquivalences.sign_equivAt]
    refine ⟨?_, ?_⟩
    · rw [dmCohomClassInFixedSource_if_neg]
      exact h.1
    · intro x y
      rw [dmCohomClassInFixedSource_if_neg]
      exact h.2 x y


end HodgeAtoms.Stack
