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
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.bf_homology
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

/-- Precomposing the BF difference for two representatives with a nonpositive
test complex gives the derived difference of their reversed diagonal square. -/
theorem traceKernel_bf_difference_mk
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
    (y x : (squareZeroLiftCategory i p
      ((Pseudofunctor.StrongTrans.app g (.mk (Opposite.op T))).toFunctor.obj
        (ULift.up (Discrete.mk (𝟙 T))))
      ((Pseudofunctor.StrongTrans.app h' (.mk (Opposite.op T'))).toFunctor.obj
        (ULift.up (Discrete.mk (𝟙 T'))))
      (squareZeroFibreComparison i p g h' γ)).α) :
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
    let H := squareZeroBaseChangedLiftPairSquare_exists (X := X) (S := B) i p g h' γ x y
    let K := (dmStackDerivedPullback (X := Y) (X' := schemeStack T) t.1 hY (SDM T)).obj
      (dmEtaleCotangentComplex q hY (SDM T'))
    let KΔ := (dmStackDerivedPullback (X := Y) (X' := schemeStack T) t.1 hY (SDM T)).obj
      (dmEtaleCotangentComplex (X := Y) (S := twoFibreProductStack q q)
        (relativeStackDiagonal.{0,1} (C := Scheme.{0}) q) hY hD)
    ∀ (hK : K.IsLE 0) (hΔ : KΔ.IsLE (-1)),
      u ≫ ops.2 (Quotient.mk (isIsomorphicSetoid _) y) (Quotient.mk (isIsomorphicSetoid _) x) =
        (u ≫ θ.hom.app L ≫ m) ≫
          derivedCotangentDifferenceTransport K KΔ hK hΔ
            (dmEtaleTestDiagonalHomologyIso hY (SDM T') q hq hD t.1) CoeffJ
            (dmSquareZeroCotangentMap (X := Y) (S := twoFibreProductStack q q)
              hY hD i (relativeStackDiagonal.{0,1} (C := Scheme.{0}) q)
              t.1 H.choose H.choose_spec.choose AΔ Bpres ≫
            (DerivedCategory.TStructure.t.truncGEπ (-1)).app
              (dmEtaleCotangentComplex (schemeStackMap i) (SDM T) (SDM T')) ≫
            (cotangentSquareZeroQuotientTruncation iM.structureMap
              (squareZeroEtaleQuotient i hi).1 (squareZeroEtaleQuotient i hi).2).hom) := by
  intro Y q hY hq hD t r L θ bc m ops iM CoeffJ H K KΔ hK hΔ
  obtain ⟨_, hh⟩ := traceKernel_bf_homology_diff hM hB i hi p hp g h' γ I C Bpres AΔ hZ u
    (Quotient.mk (isIsomorphicSetoid _) y) (Quotient.mk (isIsomorphicSetoid _) x)
  apply (homologyToSingleAddEquiv Z 0 hZ CoeffJ).injective
  refine hh.trans ?_
  have hnat : ∀ (f : Z ⟶ K) (a : K ⟶ (DerivedCategory.singleFunctor _ 0).obj CoeffJ),
      homologyToSingleAddEquiv Z 0 hZ CoeffJ (f ≫ a) =
        (DerivedCategory.homologyFunctor (Modules (schemeStack T)) 0).map f ≫
          homologyToSingleAddEquiv K 0 hK CoeffJ a := by
    intros
    simp only [homologyToSingleAddEquiv, AddEquiv.ofBijective_apply, AddMonoidHom.coe_mk,
      ZeroHom.coe_mk, Functor.map_comp, Category.assoc]
  rw [hnat, derivedCotangentDifferenceTransport_def, AddEquiv.apply_symm_apply]
  rfl

end HodgeAtoms.Stack
