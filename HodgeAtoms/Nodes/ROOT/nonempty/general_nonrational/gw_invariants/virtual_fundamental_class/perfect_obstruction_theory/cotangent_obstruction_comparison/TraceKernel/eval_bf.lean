module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.eval_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.bf_square_zero_lift_naturality.api

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local instance] HasDerivedCategory.standard _root_.Child1 derived_monoidal_structure derived_symmetric_monoidal_tensor
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false


local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Der[" X "]" => DerivedCategory (DifferentialStackModules X)



open TauCeti.SheafOfModules (ringCatSheaf)

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

/-- On a square-zero test, both evaluations reduce to contractions of the intrinsic
classes against the recovered differential. -/
theorem IsTraceKernelFamily.bf_classes
    {S : Scheme.{0}} (moduli : StackOver S) {U Y' : StackInGroupoids.{0}}
    (π : StackInGroupoids.Hom U moduli.X) (F : StackInGroupoids.Hom U Y')
    (hU : IsDeligneMumford U) (hM : IsDeligneMumford moduli.X)
    (hY : IsDeligneMumford Y')
    (Ω TY : DifferentialStackModules Y') {B : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom moduli.X B) (b : StackInGroupoids.Hom B (schemeStack S))
    (hB : IsAlgebraicStack B) (hp : HasSeparatedUnramifiedDiagonal p)
    (I : RelativeDmCotangentPresentation p) (E : Der[moduli.X]) (φ : E ⟶ I.cotangentObject hM hB)
    (hΩ : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (Ret[Y'])) Ω)
    (hTY : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (Ret[Y'])) TY)
    [pairY : ExactPairing ((DerivedCategory.singleFunctor (DifferentialStackModules Y') 0).obj TY)
      ((DerivedCategory.singleFunctor (DifferentialStackModules Y') 0).obj Ω)]
    (hc : hasAffineNodalSchemeCharts π)
    (k : (DerivedCategory.singleFunctor (DifferentialStackModules U) 0).obj
      (dmModulePullbackObj hY hU F Ω) ⟶ (dmStackDerivedPullback π hM hU).obj E)
    (a : DmObstructionGroupEquivalences (moduli := moduli) π F hM hU hY E TY)
    (h : IsTraceKernelFamily moduli π F hU hM hY Ω TY E hΩ hTY hc k a)
    (s : (DerivedCategory.singleFunctor (DifferentialStackModules U) 0).obj
      (dmModulePullbackObj hY hU F Ω) ⟶ (dmStackDerivedPullback π hM hU).obj (I.cotangentObject hM hB))
    (hk : k ≫ (dmStackDerivedPullback π hM hU).map φ = s)
    (t : SquareZeroLiftingTest p b) (hJ : (comparisonIdeal t.i).IsQuasicoherent) :
    let Z := twoFibreProductStack p t.h'
    let z : StackInGroupoids.Hom Z (schemeStack t.T') :=
      TauCeti.Stack.twoFiberProduct.snd p t.h'
    let D := twoFibreProductStack z z
    ∀ (A' : RelativeDmCotangentPresentation (X := Z) (S := schemeStack t.T') z)
      (Bpres : RelativeDmCotangentPresentation (schemeStackMap t.i))
      (AΔ : RelativeDmCotangentPresentation (X := Z) (S := D)
        (relativeStackDiagonal.{0, 1} (C := Scheme.{0}) z)),
      let K := I.cotangentObject hM hB
      let ops := bfSquareZeroPulledClasses hM hB t.i t.hi p hp t.g.left t.h' t.γ I A' Bpres AΔ φ
      let raw := bfSquareZeroPulledClasses hM hB t.i t.hi p hp t.g.left t.h' t.γ I A' Bpres AΔ (𝟙 K)
      let J := comparisonIdeal t.i
      a.equivAt t.T t.g J hJ 1 ops.1 =
        dmTraceKernelClass moduli π F hU hM hY Ω TY K hΩ hTY hc s t.T t.g J 1 raw.1 ∧
      ∀ x y, a.equivAt t.T t.g J hJ 0 (ops.2 x y) =
        dmTraceKernelClass moduli π F hU hM hY Ω TY K hΩ hTY hc s t.T t.g J 0 (raw.2 x y) := by
  intro Z z D A' Bpres AΔ K ops raw J
  let G := dmStackDerivedPullback t.g.left hM (schemeStack_isDeligneMumford t.T.left)
  have hop : ops.1 = G.map φ ≫ raw.1 := by
    dsimp only [ops, raw]
    rw [bfSquareZeroPulledClasses_def, bfSquareZeroPulledClasses_def]
    simp only [G, K, CategoryTheory.Functor.map_id, Category.id_comp, Category.assoc]
  have hdiff : ∀ x y, ops.2 x y = G.map φ ≫ raw.2 x y := by
    intro x y
    dsimp only [ops, raw]
    rw [bfSquareZeroPulledClasses_def, bfSquareZeroPulledClasses_def]
    simp only [G, K, CategoryTheory.Functor.map_id, Category.id_comp, Category.assoc]
  have H := IsTraceKernelFamily.precomp moduli π F hU hM hY Ω TY E hΩ hTY hc k a h φ s hk
    t.T t.g J hJ
  constructor
  · rw [hop]
    exact H 1 raw.1
  · intro x y
    rw [hdiff]
    exact H 0 (raw.2 x y)

end HodgeAtoms.Stack
