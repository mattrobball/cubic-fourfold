module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.eval_bf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.Classes.classes.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.single_pairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.cotangent_morphism_descent_on_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.cotangent_morphism_descent_on_square.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.square.target_differentials
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.chart_derivation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.test_differential
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.curve_action.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.chart_derivation.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.eval_class.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.pull_section.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.restrict_one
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



open HodgeAtoms.Nodes.«def».c.square_zero_thickening

/-- For any degree-zero test class and any algebraic space over the test fibre product, the signed trace class on each scheme chart is the signed value at one of the section representing the ordinary pulled-back differential, transported by the coefficient isomorphism. -/
@[blueprint "HodgeAtoms.Stack.stableMapTraceKernel_zero_chart"]
theorem stableMapTraceKernel_zero_chart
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
      (J : Modules (schemeStack T.left)) (x : dmExtGroup hM (SDM T.left) g.left K J 0),
    let hT := SDM T.left
    let P := twoFibreProductStack π g.left
    let hP := dmStackFibreProduct_isDeligneMumford π g.left hU hM hT
    let fP := (TauCeti.Stack.twoFiberProduct.fst π g.left).vcomp F
    let πP := TauCeti.Stack.twoFiberProduct.snd π g.left
    let pairY := (traceKernel_single_pairing (X := Y) Ω hΩ hTY).choose
    ∀ (X : AlgSpace.{0}) (r : StackInGroupoids.Hom (ofAlgSpace X) P)
      (N : Sheaf (Et X) AddCommGrpCat.{1})
      (e : (SheafOfModules.toSheaf (O X)).obj
        (dmTensorCoefficientOnSchemeCharts hY hT hP fP πP X r TY J) ≅ N)
      (sign : Bool) (V : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
        (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object)),
    letI : HasExt.{1} (Sheaf (Et X) AddCommGrpCat.{1}) := hasExt_of_enoughInjectives _
    let D := dmCohomClassInFixedSource hY hT hP fP πP X r TY J e 0
      (@dmTraceKernelClass S moduli U Y π F hU hM hY Ω TY K hΩ hTY pairY hc k T g J 0 x)
    let φ := dmTraceKernel_test_differential π F g.left hM hU hY hT Ω J K hΩ k x
    let G := modulePullback (structureSheafCommRing P.toSchPseudofunctor)
      (structureSheafCommRing (ofAlgSpace X).toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism r hP (algebraicSpace_isDeligneMumford X))
    let σ := dmTraceKernel_chart_derivation hY hT hP fP πP X r Ω J hΩ
      ((restrictModuleToSchemeCharts X).map (G.map φ))
    let v := e.hom.hom.app (op V) (σ.val.app (op V) (1 : (O X).obj.obj (op V)))
    N.ΓRes (op V) (AddCommGrpCat.uliftZMultiplesAddEquiv _
      ((constantSheafΓAdj (Et X) AddCommGrpCat.{1}).homEquiv _ N
        (Abelian.Ext.addEquiv₀ (if sign then -D else D)))) = if sign then -v else v := by
  refine fun hTY hc k T g J x X r N e sign V => ?_
  refine (dmTraceKernelClass_zero moduli π F hU hM hY Ω K hΩ hTY hc k T g J x).elim fun p hp => ?_
  refine (dmCohomClassInFixedSource_zero_section hY (SDM T.left)
    (dmStackFibreProduct_isDeligneMumford π g.left hU hM (SDM T.left))
    ((TauCeti.Stack.twoFiberProduct.fst π g.left).vcomp F)
    (TauCeti.Stack.twoFiberProduct.snd π g.left) X r _ J e _ _ hp.2 sign V).trans ?_
  dsimp only
  rw [dmTraceKernel_chart_derivation_one _ _ _ _ _ X r Ω J hΩ p hp.1 _ V]

end HodgeAtoms.Stack
