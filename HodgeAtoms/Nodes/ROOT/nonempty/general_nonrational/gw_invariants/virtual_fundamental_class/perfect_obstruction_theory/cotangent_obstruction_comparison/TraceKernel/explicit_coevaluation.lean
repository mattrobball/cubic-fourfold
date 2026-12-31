module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.class_coevaluation.api
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.eval_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.test_differential
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.test_single_coevaluation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.ordinary_section

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.eval_class.api
import StacksFrontier.CategoryTheory.Monoidal.RigidShortExact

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

local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "S₀[" X "]" => DerivedCategory.singleFunctor (DifferentialStackModules X) 0

/-- Trace coevaluation using the canonical composition comparisons on the test square. -/
theorem traceKernel_explicit_coevaluation
    {S : Scheme.{0}} (moduli : StackOver S) {U Y : StackInGroupoids.{0}}
    (π : StackInGroupoids.Hom U moduli.X) (F : StackInGroupoids.Hom U Y)
    (hU : IsDeligneMumford U) (hM : IsDeligneMumford moduli.X)
    (hY : IsDeligneMumford Y) (Ω : Modules Y) (K : Der moduli.X)
    (hΩ : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)) Ω) :
    let TY := (ihom Ω).obj (𝟙_ (Modules Y))
    ∀ (hTY : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)) TY)
      (hc : hasAffineNodalSchemeCharts π)
      (k : (DerivedCategory.singleFunctor (Modules U) 0).obj (dmModulePullbackObj hY hU F Ω) ⟶
        (dmStackDerivedPullback π hM hU).obj K)
      (T : Over S) (g : StackOver.Hom (schemeOverStack T) moduli)
      (J : Modules (schemeStack T.left)) (i : ℕ) (x : dmExtGroup hM (schemeStack_isDeligneMumford T.left) g.left K J i),
    let hT := schemeStack_isDeligneMumford T.left
    let P := twoFibreProductStack π g.left
    let hP := dmStackFibreProduct_isDeligneMumford π g.left hU hM hT
    let fP := (TauCeti.Stack.twoFiberProduct.fst π g.left).vcomp F
    let πP : StackInGroupoids.Hom P (schemeStack T.left) := TauCeti.Stack.twoFiberProduct.snd π g.left
    let pairY := (traceKernel_single_pairing (X := Y) Ω hΩ hTY).choose
    let W := dmModulePullbackObj hY hP fP TY
    let r : StackInGroupoids.Hom P U := TauCeti.Stack.twoFiberProduct.fst π g.left
    let eqP := (dmDerivedPullbackCompIso π r hM hU hP).inv.app K ≫
      (dmEtaleDerivedTwoMorphism hM hP (twoFibreProductComm π g.left)).hom.app K ≫
      (dmDerivedPullbackCompIso g.left πP hM hT hP).hom.app K
    let Lr := dmStackDerivedPullback r hU hP
    let β := Lr.map k ≫ eqP ≫ (dmStackDerivedPullback πP hT hP).map x
    let C := dmTraceKernel_tensorComparison (T' := schemeStack T.left) π F g.left hM hU hY hT TY hTY hc i
    let A := (S₀[U]).obj (dmModulePullbackObj hY hU F Ω)
    letI := (@traceKernel_test_pairing Y U P F r hY hU hP Ω TY hΩ hTY pairY).choose
    let j := ringedToposSinglePullbackComparison (inducedEtaleRingedToposMorphism πP hT hP) (-(i : ℤ)) J
    let c := (flatSingleTensorComparison (Ret[P]) W C.choose (-(i : ℤ))).choose_spec.choose
    @dmTraceKernelClass S moduli U Y π F hU hM hY Ω TY K hΩ hTY pairY hc k T g J i x =
      η_ ((S₀[P]).obj W) (Lr.obj A) ≫ ((S₀[P]).obj W) ◁ (β ≫ j) ≫
        c.hom.app (dmModulePullbackObj hT hP πP J) := by
  refine fun hTY hc k T g J i x => ?_
  have hz := dmTraceKernelClass_coevaluation moduli π F hU hM hY Ω K hΩ hTY hc k T g J i x
  have hcomp : ∀ {X Y Z : StackInGroupoids.{0}}
      (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z)
      (f : StackInGroupoids.Hom Y X) (g : StackInGroupoids.Hom Z Y),
      dmEtaleDerivedPullbackCoherence.{0}.choose_spec.choose hX hY hZ f g =
        dmDerivedPullbackCompIso f g hX hY hZ := by
    intro X Y Z hX hY hZ f g
    exact dmEtaleDerivedPullbackCoherence.{0}.choose_spec.choose_spec.2.2.2.2.2.2.2
      hX hY hZ f g
  simpa only [hcomp, Iso.trans_inv, Iso.symm_inv, NatTrans.comp_app, Category.assoc] using hz

end HodgeAtoms.Stack
