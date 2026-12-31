module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.bf_square_zero_lift_conditions
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.bf_square_zero_lift_conditions.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.derivedCotangentDifferenceTransport.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.dmSquareZeroCotangentMap.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.dmEtaleDiagonalHomologyIso.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.derivedPullbackTopHomologyMap.api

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

/-- Intrinsic difference on the test diagonal, including the upper bound for
the pulled back diagonal complex. The homology computation follows
bfLiftChangeLocalization_homology_diff upstream of the comparison. -/
theorem traceKernel_intrinsic_homology_diff
    {X B : StackInGroupoids.{0}} (hM : IsAlgebraicStack X) (hB : IsAlgebraicStack B)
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
    [hY₀ : HasDerivedCategory.{1} (Modules (twoFibreProductStack p h'))]
    [hT₀ : HasDerivedCategory.{1} (Modules (schemeStack T))]
    {Z : DerivedCategory (Modules (schemeStack T))}
    (hZ : DerivedCategory.IsLE Z 0)
    (u : Z ⟶ (squareZeroBaseChangedCotangent hM hB i p hp g h' γ I C).1)
    (y x : isomorphismClasses.obj (squareZeroLiftCategory i p
      ((Pseudofunctor.StrongTrans.app g (.mk (Opposite.op T))).toFunctor.obj
        (ULift.up (Discrete.mk (𝟙 T))))
      ((Pseudofunctor.StrongTrans.app h' (.mk (Opposite.op T'))).toFunctor.obj
        (ULift.up (Discrete.mk (𝟙 T'))))
      (squareZeroFibreComparison i p g h' γ))) :
    ∃ hΔ : DerivedCategory.IsLE
      ((dmStackDerivedPullback (squareZeroBaseChangedPoint i p g h' γ).1
          (squareZeroBaseChange_isDeligneMumford hM hB p hp h').1 (SDM T)).obj
        (dmEtaleCotangentComplex (relativeStackDiagonal.{0, 1} (C := Scheme.{0})
          (TauCeti.Stack.twoFiberProduct.snd.{1, 0} p h'))
          (squareZeroBaseChange_isDeligneMumford hM hB p hp h').1
          (dmRelativeSelfProduct_isDeligneMumford
            (squareZeroBaseChange_isDeligneMumford hM hB p hp h').1 (SDM T')
            (TauCeti.Stack.twoFiberProduct.snd.{1, 0} p h')))) (-1),
    let Y := twoFibreProductStack p h'
    let q : StackInGroupoids.Hom Y (schemeStack T') := TauCeti.Stack.twoFiberProduct.snd.{1, 0} p h'
    let hY := (squareZeroBaseChange_isDeligneMumford hM hB p hp h').1
    let hq := (squareZeroBaseChange_isDeligneMumford hM hB p hp h').2
    let hD := dmRelativeSelfProduct_isDeligneMumford hY (SDM T') q
    let t := squareZeroBaseChangedPoint i p g h' γ
    let K := squareZeroBaseChangedCotangent hM hB i p hp g h' γ I C
    let iM := inducedEtaleRingedToposMorphism (schemeStackMap i) (SDM T') (SDM T)
    let CoeffJ := cotangentKernelInQuotientRing.{1} iM.structureMap
    homologyToSingleAddEquiv Z 0 hZ CoeffJ
        (u ≫ squareZeroBaseChangedDifference hM hB i hi p hp g h' γ hD AΔ Bpres I C y x) =
      (DerivedCategory.homologyFunctor (Modules (schemeStack T)) 0).map (u ≫ K.2) ≫
        (dmEtaleTestDiagonalHomologyIso hY (SDM T') q hq hD t.1).hom ≫
        homologyToSingleAddEquiv _ (-1) hΔ CoeffJ
          (squareZeroBaseChangedDiagonalDifference hM hB i hi p hp g h' γ hD AΔ Bpres y x ≫
            ((DerivedCategory.singleFunctors (Modules (schemeStack T))).shiftIso 1 (-1) 0 (by simp)).hom.app CoeffJ) := by
  let Y := twoFibreProductStack p h'
  let q : StackInGroupoids.Hom Y (schemeStack T') := TauCeti.Stack.twoFiberProduct.snd.{1, 0} p h'
  let hY := (squareZeroBaseChange_isDeligneMumford hM hB p hp h').1
  let hq := (squareZeroBaseChange_isDeligneMumford hM hB p hp h').2
  let hD := dmRelativeSelfProduct_isDeligneMumford hY (SDM T') q
  let t := squareZeroBaseChangedPoint i p g h' γ
  let tM := inducedEtaleRingedToposMorphism t.1 hY (SDM T)
  let D := twoFibreProductStack q q
  refine ⟨(derivedPullbackTopHomology_isIso tM
    (dmEtaleCotangentComplex (X := Y) (S := D) (relativeStackDiagonal.{0, 1} (C := Scheme.{0}) q) hY hD)
    (-1) (dmEtaleDiagonalCotangent_isLE hY q hq hD)).choose, ?_⟩
  intro _ _ _ _ _ _ K iM CoeffJ
  have hK_le : DerivedCategory.IsLE K.1 0 :=
    (squareZeroBaseChangedCotangent_top hM hB i p hp g h' γ I C).1
  have hsrc : homologyToSingleAddEquiv Z 0 hZ CoeffJ
      (u ≫ squareZeroBaseChangedDifference hM hB i hi p hp g h' γ hD AΔ Bpres I C y x) =
    (DerivedCategory.homologyFunctor (Modules (schemeStack T)) 0).map u ≫
      homologyToSingleAddEquiv K.1 0 hK_le CoeffJ
        (squareZeroBaseChangedDifference hM hB i hi p hp g h' γ hD AΔ Bpres I C y x) := by
    simp only [homologyToSingleAddEquiv, AddEquiv.ofBijective_apply, AddMonoidHom.coe_mk,
      ZeroHom.coe_mk, Functor.map_comp, Category.assoc]
  rw [hsrc]
  dsimp only [squareZeroBaseChangedDifference, squareZeroBaseChangedDifferenceTransport]
  rw [derivedCotangentDifferenceTransport_def]
  erw [AddEquiv.apply_symm_apply]
  dsimp only [squareZeroBaseChangedDiagonalHomologyIso, Iso.trans_hom, asIso_hom]
  simp only [Category.assoc]
  erw [← Functor.map_comp_assoc]

end HodgeAtoms.Stack
