module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.lifted_chart_restriction

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.curve_action.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.chart_generator
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.curve_perturbation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.affine_perturbation.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.affine_chart_ext
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.chart_generator.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.pullback_generator
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.chart_curry_value
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.curve_chart_criterion
public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry
  TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
  HodgeAtoms.Nodes.«def».c.square_zero_thickening

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false

local notation "Et" X => schemeObjectSite (ofAlgSpace X).toSchPseudofunctor
local notation "O" X => (⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩ :
  Sheaf (Et X) RingCat)
local notation "Thickening" =>
  HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening



set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

open MonoidalCategory MonoidalClosed
open TauCeti.SheafOfModules (ringCatSheaf)

open scoped Bicategory Pseudofunctor.StrongTrans
local notation "SDM" T => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Modules" X => DifferentialStackModules X


local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g



/-- A pointwise difference formula for the twice pulled differential implies
the chart agreement on the fixed curve. -/
theorem traceKernel_curve_chart_endpoints
    {S Y T T' : Scheme.{0}} [IsAffine T] [IsAffine T']
    (z : Y ⟶ S) [Smooth z] (i : T ⟶ T') (hi : IsSquareZeroThickening i) (b' : T' ⟶ S)
    {P : StackInGroupoids.{0}} (hP : IsDeligneMumford P)
    (fP : StackInGroupoids.Hom P (schemeStack Y)) (πP : StackInGroupoids.Hom P (schemeStack T))
    {X X' : AlgSpace.{0}} (r : StackInGroupoids.Hom (ofAlgSpace X) P)
    (j : X ⟶ X') (π : X ⟶ AlgSpace.ofScheme.obj T) (π' : X' ⟶ AlgSpace.ofScheme.obj T')
    (sq : IsPullback j π π' (AlgSpace.ofScheme.map i))
    (f : X ⟶ AlgSpace.ofScheme.obj Y)
    (hf : f ≫ AlgSpace.ofScheme.map z = π ≫ AlgSpace.ofScheme.map (i ≫ b'))
    (ef : Cell(ofAlgSpace X, schemeStack Y; r.vcomp fP, algebraicSpaceStackMap f))
    (eπ : Cell(ofAlgSpace X, schemeStack T; r.vcomp πP, algebraicSpaceStackMap π)) :
    let Ω := (sheafDifferentialPair (inducedEtaleRingedToposMorphism
      (schemeStackMap z) (SDM S) (SDM Y)).structureMap).1
    let J := comparisonIdeal i
    let Lift := {k : X' ⟶ AlgSpace.ofScheme.obj Y //
      j ≫ k = f ∧ k ≫ AlgSpace.ofScheme.map z = π' ≫ AlgSpace.ofScheme.map b'}
    ∀ (_flat : HoldsViaSome @Flat π'.hom) (g k : Lift) (φ : dmModulePullbackObj (SDM Y) hP fP Ω ⟶ dmModulePullbackObj (SDM T) hP πP J),
      let ChartsX := InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
        (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object)
      let hj := squareZeroBaseChange_nilpotent i hi j π π' sq
      let invariance := exists_algebraic_space_etale_nilpotent_thickening_lift j hj
      let lift := invariance.choose
      let c := invariance.choose_spec.choose_spec.choose_spec.choose
      (∀ (A : ChartsX) (_aff : IsAffine A.U),
      let A' := lift.functor.obj A
      let jA := AlgSpace.ofScheme.preimage (A.chart.inv ≫ c.app A ≫ A'.chart.hom)
      let _πA := schemeChartToBase A (HodgeAtoms.Stack.ofPresheafHom π.hom)
      let _πA' := schemeChartToBase A' (HodgeAtoms.Stack.ofPresheafHom π'.hom)
      let fA := schemeChartToBase A (HodgeAtoms.Stack.ofPresheafHom f.hom)
      ∀ (gA kA : A'.U ⟶ Y),
        A'.toX.vcomp (algebraicSpaceStackMap g.val) = schemeStackMap gA →
        A'.toX.vcomp (algebraicSpaceStackMap k.val) = schemeStackMap kA →
        jA ≫ gA = fA → jA ≫ kA = fA → gA ≫ z = kA ≫ z →
      ∀ (U : Y.Opens) (x : Γ(Y,U)) (_h : ⊤ ≤ fA ⁻¹ᵁ U),
      ∀ (_hg : ⊤ ≤ gA ⁻¹ᵁ U) (_hk : ⊤ ≤ kA ⁻¹ᵁ U),
      let hs := localLift_chartCompatibility i hi b' z j π π' sq f hf A
      traceKernel_chart_point_formula z i hi hP fP πP r π f ef eπ φ A jA _πA' hs.1 hs.2.1 gA kA U x) →
      traceKernelCurveMapAgreement z i hi b' hP fP πP r j π π' sq f hf ef eπ g k φ := by
  refine fun flat g k φ H => ?_
  refine traceKernel_curve_chart_criterion z i hi b' hP fP πP r j π π' sq f hf ef eπ flat g k φ ?_
  refine fun A aff W x hfB hg hk => ?_
  have hc := (localLift_chartCompatibility i hi b' z j π π' sq f hf A).2.2.2.1
  have eg := traceKernel_lifted_chart_restriction i hi b' z j π π' sq f hf g A
  have ek := traceKernel_lifted_chart_restriction i hi b' z j π π' sq f hf k A
  refine H A aff _ _ eg ek ?_ ?_ ?_ W x hfB hg hk
  · exact (hc _).1
  · exact (hc _).1
  · exact (hc _).2.trans (hc _).2.symm

end HodgeAtoms.Stack
