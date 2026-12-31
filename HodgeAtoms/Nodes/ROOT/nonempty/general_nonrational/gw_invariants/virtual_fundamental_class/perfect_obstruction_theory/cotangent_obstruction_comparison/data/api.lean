module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory AlgebraicGeometry MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local instance] _root_.Child1

local notation "SDM" T => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Modules" X => DifferentialStackModules X
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor
local notation "Der" X => DerivedCategory (Modules X)

set_option quotPrecheck false

local notation "Et" X => schemeObjectSite (ofAlgSpace X).toSchPseudofunctor
local notation "O" X => (⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩ :
  Sheaf (Et X) RingCat)

attribute [local instance] HasDerivedCategory.standard

/-- Unfolding characterization of `stableMapCotangentComparisonClasses`. -/
theorem stableMapCotangentComparisonClasses_iff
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
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p q) F hM hU (SDM Y) E TY) :
    stableMapCotangentComparisonClasses y p q b F hM hB hU hp A E φ TY t model w e ↔
      let U := twoFibreProductStack p q
      let πU : StackInGroupoids.Hom U moduli.X := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p q
      let P := twoFibreProductStack πU t.g.left
      let πP : StackInGroupoids.Hom P (schemeStack t.T.left) := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} πU t.g.left
      let fP : StackInGroupoids.Hom P (schemeStack Y) := (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} πU t.g.left).vcomp F
      let hP := dmStackFibreProduct_isDeligneMumford πU t.g.left hU hM (SDM t.T.left)
      let Z := twoFibreProductStack p t.h'
      let z : StackInGroupoids.Hom Z (schemeStack t.T') := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p t.h'
      let D := twoFibreProductStack z z
      let J := comparisonIdeal t.i
      let hf := model.hf.trans (congrArg (fun u => model.π ≫ AlgSpace.ofScheme.map u) t.hbT.symm)
      letI : HasExt.{u + 1} (Sheaf (Et model.X) AddCommGrpCat.{u + 1}) := hasExt_of_enoughInjectives _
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
      Function.Bijective toH₀ ∧ Function.Bijective toH₁ ∧
      (∀ hne : Nonempty Lift,
        fixedSourceGlobalLiftTorsorActionLaw t.i t.hi t.b' y w.j model.π w.π' w.sq
          model.f hf (w.liftTorsor hne)) ∧
      ∀ (A' : RelativeDmCotangentPresentation (X := Z) (S := schemeStack t.T') z)
        (Bpres : RelativeDmCotangentPresentation (schemeStackMap t.i))
        (AΔ : RelativeDmCotangentPresentation (X := Z) (S := D)
          (relativeStackDiagonal.{u, u + 1} (C := Scheme.{u}) z)),
        let P₀ := squareZeroObstructionAndExtensions hM.isAlgebraicStack hB t.i t.hi p hp
          t.g.left t.h' t.γ A A' Bpres AΔ
        let ops := bfSquareZeroPulledClasses hM hB t.i t.hi p hp t.g.left t.h' t.γ A A' Bpres AΔ φ
        (P₀.2.2.1 = 0 ↔ Nonempty P₀.2.1) ∧
        (∀ (hne : Nonempty P₀.2.1) (x y : P₀.2.1),
          let action := (P₀.2.2.2.2.1 hne).toAddAction.toAddSemigroupAction.toVAdd
          action.vadd (P₀.2.2.2.1 x y) y = x) ∧
        fixedSourceClassComparison ops.1 ops.2 toH₀ toH₁ ob w.evaluate torsor := by
  rfl

end HodgeAtoms.Stack
