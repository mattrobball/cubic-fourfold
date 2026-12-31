module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.bf_square_zero_lift_conditions
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.bf_square_zero_lift_conditions.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.derivedCotangentDifferenceTransport.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.dmSquareZeroCotangentMap.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.dmEtaleDiagonalHomologyIso.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.derivedPullbackTopHomologyMap.api

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.intrinsic_homology.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.bf_square_zero_lift_naturality.api
public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory AlgebraicGeometry MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local instance] _root_.Child1

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
set_option cleanup.letToHave false

local notation "SDM" T => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Modules" X => DifferentialStackModules X

/-- The degree zero BF difference at the identity cotangent map is computed
by the test diagonal, with the presentation change absorbed by base change. -/
theorem traceKernel_bf_homology_diff
    {X B : StackInGroupoids.{0}} (hM : IsDeligneMumford X) (hB : IsAlgebraicStack B)
    {T T' : Scheme.{0}} [IsAffine T] (i : T ⟶ T')
    (hi : HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening i)
    (p : X.toSchPseudofunctor ⟶ B.toSchPseudofunctor) (hp : HasSeparatedUnramifiedDiagonal p)
    (g : (schemeStack T).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (h' : (schemeStack T').toSchPseudofunctor ⟶ B.toSchPseudofunctor)
    (γ : g ≫ p ≅ schemeStackMap i ≫ h')
    (I : RelativeDmCotangentPresentation p)
    (C : RelativeDmCotangentPresentation
      (X := twoFibreProductStack p h') (S := schemeStack T')
      (TauCeti.Stack.twoFiberProduct.snd.{1, 0} p h'))
    (Bpres : RelativeDmCotangentPresentation (X := schemeStack T) (S := schemeStack T')
      (schemeStackMap i))
    (AΔ : RelativeDmCotangentPresentation
      (X := twoFibreProductStack p h')
      (S := twoFibreProductStack (X := twoFibreProductStack p h') (Y := schemeStack T')
        (Z := twoFibreProductStack p h') (TauCeti.Stack.twoFiberProduct.snd.{1, 0} p h')
        (TauCeti.Stack.twoFiberProduct.snd.{1, 0} p h'))
      (relativeStackDiagonal.{0, 1} (C := Scheme.{0}) (TauCeti.Stack.twoFiberProduct.snd.{1, 0} p h')))
    [HasDerivedCategory.{1} (Modules X)]
    [hY₀ : HasDerivedCategory.{1} (Modules (twoFibreProductStack p h'))]
    [hT₀ : HasDerivedCategory.{1} (Modules (schemeStack T))]
    {Z : DerivedCategory (Modules (schemeStack T))}
    (hZ : DerivedCategory.IsLE Z 0)
    (u : Z ⟶ (dmStackDerivedPullback g hM (SDM T)).obj (I.cotangentObject hM hB))
    (y x : isomorphismClasses.obj (squareZeroLiftCategory i p
      ((Pseudofunctor.StrongTrans.app g (.mk (Opposite.op T))).toFunctor.obj
        (ULift.up (Discrete.mk (𝟙 T))))
      ((Pseudofunctor.StrongTrans.app h' (.mk (Opposite.op T'))).toFunctor.obj
        (ULift.up (Discrete.mk (𝟙 T'))))
      (squareZeroFibreComparison i p g h' γ))) :
    ∃ hΔ : DerivedCategory.IsLE
      ((dmStackDerivedPullback (squareZeroBaseChangedPoint i p g h' γ).1
          (squareZeroBaseChange_isDeligneMumford hM.isAlgebraicStack hB p hp h').1 (SDM T)).obj
        (dmEtaleCotangentComplex (relativeStackDiagonal.{0, 1} (C := Scheme.{0})
          (TauCeti.Stack.twoFiberProduct.snd.{1, 0} p h'))
          (squareZeroBaseChange_isDeligneMumford hM.isAlgebraicStack hB p hp h').1
          (dmRelativeSelfProduct_isDeligneMumford
            (squareZeroBaseChange_isDeligneMumford hM.isAlgebraicStack hB p hp h').1 (SDM T')
            (TauCeti.Stack.twoFiberProduct.snd.{1, 0} p h')))) (-1),
    let Y := twoFibreProductStack p h'
    let q : StackInGroupoids.Hom Y (schemeStack T') := TauCeti.Stack.twoFiberProduct.snd.{1, 0} p h'
    let hY := (squareZeroBaseChange_isDeligneMumford hM.isAlgebraicStack hB p hp h').1
    let hq := (squareZeroBaseChange_isDeligneMumford hM.isAlgebraicStack hB p hp h').2
    let hD := dmRelativeSelfProduct_isDeligneMumford hY (SDM T') q
    let t := squareZeroBaseChangedPoint i p g h' γ
    let r : StackInGroupoids.Hom Y X := TauCeti.Stack.twoFiberProduct.fst.{1, 0} p h'
    let L := I.cotangentObject hM hB
    let θ := dmEtaleDerivedTwoMorphism (X := X) (Y := schemeStack T) hM (SDM T) t.2.1.symm ≪≫
      dmDerivedPullbackCompIso (X := X) (Y := Y) (Z := schemeStack T) r t.1 hM hY (SDM T)
    let bc := RelativeDmCotangentDescent hM hY hB (SDM T').isAlgebraicStack
      p q r h' (twoFibreProductComm p h') I C
    let m := (dmStackDerivedPullback (X := Y) (X' := schemeStack T) t.1 hY (SDM T)).map
      (bc.val ≫ (dmCotangentPresentationIso hY (SDM T') q C).inv)
    let ops := bfSquareZeroPulledClasses hM hB i hi p hp g h' γ I C Bpres AΔ (𝟙 L)
    let iM := inducedEtaleRingedToposMorphism (schemeStackMap i) (SDM T') (SDM T)
    let CoeffJ := cotangentKernelInQuotientRing.{1} iM.structureMap
    homologyToSingleAddEquiv Z 0 hZ CoeffJ
        (u ≫ ops.2 y x) =
      (DerivedCategory.homologyFunctor (Modules (schemeStack T)) 0).map (u ≫ θ.hom.app L ≫ m) ≫
        (dmEtaleTestDiagonalHomologyIso hY (SDM T') q hq hD t.1).hom ≫
        homologyToSingleAddEquiv _ (-1) hΔ CoeffJ
          (squareZeroBaseChangedDiagonalDifference hM.isAlgebraicStack hB i hi p hp g h' γ hD AΔ Bpres y x ≫
            ((DerivedCategory.singleFunctors (Modules (schemeStack T))).shiftIso 1 (-1) 0 (by simp)).hom.app CoeffJ) := by
  let e := bfSquareZeroCotangentModel hM hB i p hp g h' γ I C
  obtain ⟨hΔ, hh⟩ := traceKernel_intrinsic_homology_diff hM.isAlgebraicStack hB i hi p hp g h' γ
    I C Bpres AΔ hZ (u ≫ e.choose.hom) y x
  refine ⟨hΔ, ?_⟩
  intro Y q hY hq hD t r L θ bc m ops iM CoeffJ
  dsimp only [ops]
  rw [bfSquareZeroPulledClasses_def]
  dsimp only
  rw [CategoryTheory.Functor.map_id, Category.id_comp, ← Category.assoc u]
  dsimp only at hh
  rw [Category.assoc u e.choose.hom (squareZeroBaseChangedCotangent hM.isAlgebraicStack hB i p hp g h' γ I C).2, e.choose_spec] at hh
  exact hh

end HodgeAtoms.Stack
