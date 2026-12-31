module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.Chart.dmCohomClassInFixedSource_bijective.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.Chart.spaceRep_model_fiberwise.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.square_zero_lift_torsor_laws.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison_public.fixedSourceClassComparison.api

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local instance] _root_.Child1 derived_monoidal_structure derived_symmetric_monoidal_tensor

open CategoryTheory.Limits CategoryTheory.Abelian Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

set_option quotPrecheck false

attribute [local instance] HasDerivedCategory.standard

local notation "Et" X => schemeObjectSite (ofAlgSpace X).toSchPseudofunctor
local notation "O" X => (⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩ :
  Sheaf (Et X) RingCat)
local notation "SDM" T => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Modules" X => DifferentialStackModules X
local notation "Der" X => DerivedCategory (Modules X)

/-- The raw fixed-source class-comparison equations for a single square-zero lifting test:
the pulled-back obstruction maps to the fixed-source obstruction, and the pulled-back lift
differences act by translation on evaluated lifts. -/
def StableMapCotangentComparisonRaw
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
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p q) F hM hU (SDM Y) E TY) : Prop := by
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
  exact
    ∀ (A' : RelativeDmCotangentPresentation (X := Z) (S := schemeStack t.T') z)
      (Bpres : RelativeDmCotangentPresentation (schemeStackMap t.i))
      (AΔ : RelativeDmCotangentPresentation (X := Z) (S := D)
        (relativeStackDiagonal.{u, u + 1} (C := Scheme.{u}) z)),
      let P₀ := squareZeroObstructionAndExtensions hM.isAlgebraicStack hB t.i t.hi p hp
        t.g.left t.h' t.γ A A' Bpres AΔ
      let ops := bfSquareZeroPulledClasses hM hB t.i t.hi p hp t.g.left t.h' t.γ A A' Bpres AΔ φ
      toH₁ ops.1 = ob ∧
        ∀ x y : P₀.2.1,
          letI := torsor ⟨w.evaluate y⟩
          toH₀ (ops.2 x y) +ᵥ w.evaluate y = w.evaluate x

/-- The pointwise class comparison law follows from the raw fixed-source class equations:
bijectivity in degrees zero and one comes from the fiberwise curve model, the torsor action
from the witness, the vanishing and translation laws from the packaged square-zero
obstruction, and the comparison itself from the raw equations. -/
theorem stableMapCotangentComparisonClasses_of_raw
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
    (hraw : StableMapCotangentComparisonRaw y p q b F hM hB hU hp A E φ TY t model w e) :
    stableMapCotangentComparisonClasses y p q b F hM hB hU hp A E φ TY t model w e := by
  have hv : model.r.IsFiberwiseEquiv :=
    isFiberwiseEquiv_of_spaceRep_equivalence
      (E := twoFibreProductStack p q) (Base := moduli.X)
      (f := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p q)
      (T := t.T.left) (g := t.g.left) (R := model.R) (X := model.X)
      (hX := model.hX) (r := model.r) (hr := model.hr)
  let U := twoFibreProductStack p q
  let πU : StackInGroupoids.Hom U moduli.X := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p q
  let P := twoFibreProductStack πU t.g.left
  let πP : StackInGroupoids.Hom P (schemeStack t.T.left) :=
    TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} πU t.g.left
  let fP : StackInGroupoids.Hom P (schemeStack Y) :=
    (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} πU t.g.left).vcomp F
  let hP := dmStackFibreProduct_isDeligneMumford πU t.g.left hU hM (SDM t.T.left)
  let J := comparisonIdeal t.i
  let coeff := (SheafOfModules.toSheaf (O model.X)).mapIso w.coeffModule
  rw [stableMapCotangentComparisonClasses_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact dmCohomClassInFixedSource_comp_bijective (SDM Y) (SDM t.T.left) hM hP
      fP πP model.X model.r hv TY J E t.g.left coeff 0
      (e.equivAt t.T t.g J w.hJ 0)
  · exact dmCohomClassInFixedSource_comp_bijective (SDM Y) (SDM t.T.left) hM hP
      fP πP model.X model.r hv TY J E t.g.left coeff 1
      (e.equivAt t.T t.g J w.hJ 1)
  · intro hne
    exact w.liftTorsorAction hne
  · intro A' Bpres AΔ
    refine ⟨?_, ?_, ?_⟩
    · exact squareZeroObstructionAndExtensions_vanishing_iff hM.isAlgebraicStack hB
        t.i t.hi p hp t.g.left t.h' t.γ A A' Bpres AΔ
    · exact squareZeroObstructionAndExtensions_difference_vadd hM.isAlgebraicStack hB
        t.i t.hi p hp t.g.left t.h' t.γ A A' Bpres AΔ
    · exact (fixedSourceClassComparison_iff _ _ _ _ _ _ _).mpr (hraw A' Bpres AΔ)

end HodgeAtoms.Stack
