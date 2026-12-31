module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.base_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.cotangent_morphism_descent_on_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.cotangent_morphism_descent_on_square.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.trace_duality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.trace_duality.pullback_bundles
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.square.atlas
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.square.comparison_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.square.nodal_cotangent_projection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.square.smooth_dual
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.square.charts_cartesian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.square.tensor_chart_presentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.square.etale_presentations
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_cotangent_morphism_base_change.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification.nodal_scheme_charts_proper_flat_fp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_affine

@[expose] public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor
set_option backward.isDefEq.respectTransparency false

/-- For the packaged universal stable-map comparison `D` (which records that `q` is flat
and representable by algebraic spaces and that the square over `B` is objectwise
2-cartesian), the universal differential, cotangent comparison, projection formula, and
trace satisfy atlas independence and arbitrary Cartesian base-change compatibility:
the full `CotangentMorphismDescentOnSquare` condition holds. -/
@[blueprint "universal_cotangent_morphism_descent_square"]
theorem universalCotangentMorphismDescentSquare
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {B C : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B)
    (q : StackInGroupoids.Hom C B)
    (h : StackInGroupoids.Hom C (schemeStack (Spec (.of ℂ))))
    (iU : (tautologicalCurve Y n β).1 ⟶
      (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp
        (sliceExtension (tautologicalCurve Y n β).1))
    (eAbs : sliceExtension (tautologicalCurve Y n β).1 ⟶
      (TauCeti.Stack.twoFiberProduct p q).comp catULift.{1})
    (D : UniversalCotangentMorphismDescentBaseData Y n β p q h iU eAbs) :
    let U := twoFibreProductStack p q
    let π : StackInGroupoids.Hom U (stableMapDMRealization Y n β).X :=
      TauCeti.Stack.twoFiberProduct.fst p q
    let p' : StackInGroupoids.Hom U C := TauCeti.Stack.twoFiberProduct.snd p q
    CotangentMorphismDescentOnSquare Y.structureMap p q π p'
      (twoFibreProductComm p q) D.hM D.hU D.hB D.hC D.hY D.hS D.hp' h D.F D.eF
      D.system D.hc := by
  intro U π p'
  apply (cotangentMorphismDescentOnSquare_iff Y.structureMap p q π p'
    (twoFibreProductComm p q) D.hM D.hU D.hB D.hC D.hY D.hS D.hp' h D.F D.eF
    D.system D.hc).mpr
  intro y N P R Ω FΩ A H trace I I' K K' c γ d
  have hrep : IsRepresentableWith (fun _ _ _ => True) π :=
    ⟨D.flat.1, D.flat.2.1, fun T t => (D.flat.2.2 T t).elim fun R _ => ⟨R, trivial⟩⟩
  have := N.invertible
  have hbc : ∀ a a', IsIso (c a a') :=
    fun a a' => universalCotangentSquareComparisonIso Y n β p q h iU eAbs D (I a) (I' a')
  have hproj : ∀ a, IsIso (γ a) :=
    fun a => nodalCotangentProjectionIso π D.hU D.hM hrep D.hc N.line D.hB (I a)
  refine ⟨?_, hbc, hproj, fun a => relativeDmCotangent_hasAffineRestrictions (I a) D.hM D.hB, ?_⟩
  · exact etaleSingleDualComparison_of_smooth π D.hU D.hM D.hc D.system Y.structureMap D.F
      (universalCotangentMorphismDescentTraceDuality Y n β p q h iU eAbs D)
  intro φ
  refine ⟨?_, universalCotangentComposite_atlas Y p q π p' (twoFibreProductComm p q)
    D.hM D.hU D.hB D.hC D.hY D.hS D.hp' h D.F D.eF D.system D.hc hbc hproj⟩
  intro a a' b
  refine universalCotangentMorphismBaseChange_of_comparison Y n β p q h iU eAbs D
    (I a) (I' a') A (d b a') (hbc a a') (hproj a) ?_
  intro T V g k π' sq hT hV
  have hc' : hasAffineNodalSchemeCharts π' :=
    hasAffineNodalSchemeCharts_of_isTwoCartesian (π := π) (g := g) (k := k)
      ⟨sq.square, sq.apex_eq, sq.fst_heq, sq.snd_heq⟩
      (D.system.closed π g D.hU D.hM hT D.hc).2
  have hr := (nodalSchemeCharts_proper_flat_fp π' hV hT hc').2
  have hrep' : IsRepresentableWith (fun _ _ _ => True) π' :=
    ⟨hr.1, hr.2.1, fun W m => (hr.2.2 W m).elim fun R _ => ⟨R, trivial⟩⟩
  refine nodalCartesianDerivedComparison_isIso_of_etalePresentations sq
    D.hU D.hM hV hT hrep D.hc hrep' hc' _ ?_
  intro Z _
  exact nodalTensor_chartPresentation D.hU FΩ N.line
    (isFiniteLocallyFree_pullback_sheafDifferentialPair Y D.hU D.F).1
    ⟨inferInstance, inferInstance⟩ Z.toCurve

end HodgeAtoms.Stack
