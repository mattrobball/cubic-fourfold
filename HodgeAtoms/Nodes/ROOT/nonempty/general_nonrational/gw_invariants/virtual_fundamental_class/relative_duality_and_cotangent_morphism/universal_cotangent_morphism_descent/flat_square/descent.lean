module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.CategoryTheory.TwoFibreProduct.SquareComparisonPaste
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.cotangent_morphism_descent_on_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.cotangent_morphism_descent_on_square.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.trace_duality.descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.pullback_cotangent_trace_duality.smooth.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.square.target_differentials
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.two_term_index_complex.generating
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.flat_square.atlas
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.flat_square.comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.square.nodal_cotangent_projection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.square.smooth_dual
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.square.charts_cartesian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.square.tensor_chart_presentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.square.etale_presentations
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.flat_square.base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification.nodal_scheme_charts_proper_flat_fp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_affine

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Opposite Stacks.CategoryTheory.Limits.CategoricalPullback
open scoped Bicategory Pseudofunctor.StrongTrans

local notation "fib[" f "," b "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f b)
local notation "cell[" e "," b "]" => Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e b)

attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor
set_option backward.isDefEq.respectTransparency false

/-- Let `y₀` be smooth and let `π : U ⟶ M` be a family with affine nodal charts in a Cartesian
square over a flat representable map `q : C ⟶ B`, with `M` over the complex numbers. For a map
`F` from `U` to the target, the composite cotangent morphism is independent of the atlases and
commutes with every Cartesian base change. -/
theorem cotangentMorphismDescentOnSquare_of_cartesian
    {Y S : Scheme.{0}} (y₀ : Y ⟶ S) [Smooth y₀]
    {M U B C : StackInGroupoids.{0}}
    (hM : IsDeligneMumford M) (hU : IsDeligneMumford U)
    (hB : IsAlgebraicStack B) (hC : IsAlgebraicStack C)
    (p : StackInGroupoids.Hom M B) (q : StackInGroupoids.Hom C B)
    (π : StackInGroupoids.Hom U M) (p' : StackInGroupoids.Hom U C)
    (e : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := U.toSchPseudofunctor) (G := B.toSchPseudofunctor)) (π.vcomp p) (p'.vcomp q))
    (hq : IsRepresentableWith (HoldsViaSome @Flat) q)
    (hcart : ∀ Z : Scheme.{0},
      (squareComparison fib[π,⟨op Z⟩] fib[p',⟨op Z⟩] fib[p,⟨op Z⟩] fib[q,⟨op Z⟩]
        cell[e,⟨op Z⟩]).IsEquivalence)
    (hY : IsDeligneMumford (schemeStack Y)) (hS : IsDeligneMumford (schemeStack S))
    (hp' : IsRepresentableWith (fun _ _ _ => True) p')
    (h : StackInGroupoids.Hom C (schemeStack S))
    (F : StackInGroupoids.Hom U (schemeStack Y))
    (eF : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := U.toSchPseudofunctor) (G := (schemeStack S).toSchPseudofunctor))
      (F.vcomp (schemeStackMap y₀)) (p'.vcomp h))
    {tr : SchemeNodalTraceFamily.{0}} (system : NodalTraceDescentSystem tr)
    (hc : hasAffineNodalSchemeCharts π) (htr : IsNormalizedSchemeTraceFamily tr)
    (s : StackInGroupoids.Hom M (schemeStack (Spec (CommRingCat.of ℂ)))) :
    CotangentMorphismDescentOnSquare y₀ p q π p' e hM hU hB hC hY hS hp' h F eF system hc := by
  apply (cotangentMorphismDescentOnSquare_iff y₀ p q π p' e hM hU hB hC hY hS hp' h F eF
    system hc).mpr
  intro y N P R Ω FΩ A H trace I I' K K' c γ d
  have hgeo := nodalSchemeCharts_proper_flat_fp π hU hM hc
  have hrep : IsRepresentableWith (fun _ _ _ => True) π :=
    ⟨hgeo.2.1, hgeo.2.2.1, fun T t => (hgeo.2.2.2 T t).elim fun R _ => ⟨R, trivial⟩⟩
  have hflat : IsRepresentableWith (HoldsViaSome @Flat) π :=
    ⟨hgeo.2.1, hgeo.2.2.1, fun T t => (hgeo.2.2.2 T t).elim fun R hR =>
      ⟨R, (holdsViaSome_iff_exists _).mpr
        (((holdsViaSome_iff_exists _).mp hR).imp fun _ hx => hx.1)⟩⟩
  have hfp : IsRepresentableWith (HoldsViaSome @LocallyOfFinitePresentation) π :=
    ⟨hgeo.2.1, hgeo.2.2.1, fun T t => (hgeo.2.2.2 T t).elim fun R hR =>
      ⟨R, (holdsViaSome_iff_exists _).mpr
        (((holdsViaSome_iff_exists _).mp hR).imp fun _ hx => hx.2)⟩⟩
  have := N.invertible
  have hbc : ∀ a a', IsIso (c a a') := fun a a' =>
    cotangentDescent_isIso_of_flatSquare hM hU hB hC p q π p' e hq hcart (I a) (I' a')
  have hproj : ∀ a, IsIso (γ a) :=
    fun a => nodalCotangentProjectionIso π hU hM hrep hc N.line hB (I a)
  have hdual : pullbackCotangentTraceDuality π hU hM hc system y₀ F :=
    pullbackCotangentTraceDuality_of_smooth π hU hM hc system y₀ F
      (fun V hV => nodalSingleTrace_isIso_of_affineCharts π s hU hM hgeo.1 hflat hfp hc _ htr
        system V hV)
  refine ⟨etaleSingleDualComparison_of_smooth π hU hM hc system y₀ F hdual, hbc, hproj,
    fun a => relativeDmCotangent_hasAffineRestrictions (I a) hM hB, ?_⟩
  intro φ
  refine ⟨?_, cotangentComposite_atlas_of_smooth y₀ p q π p' e hM hU hB hC hY hS hp' h F eF
    system hc hbc hproj⟩
  intro a a' b
  refine cotangentMorphismBaseChange_of_flatSquare hM hU hB hC p q π p' e hq hcart system hc
    (I a) (I' a') A (d b a') (hbc a a') (hproj a) ?_
  intro T V g k π' sq hT hV
  have hc' : hasAffineNodalSchemeCharts π' :=
    hasAffineNodalSchemeCharts_of_isTwoCartesian (π := π) (g := g) (k := k)
      ⟨sq.square, sq.apex_eq, sq.fst_heq, sq.snd_heq⟩ (system.closed π g hU hM hT hc).2
  have hr := (nodalSchemeCharts_proper_flat_fp π' hV hT hc').2
  have hrep' : IsRepresentableWith (fun _ _ _ => True) π' :=
    ⟨hr.1, hr.2.1, fun W m => (hr.2.2 W m).elim fun R _ => ⟨R, trivial⟩⟩
  refine nodalCartesianDerivedComparison_isIso_of_etalePresentations sq
    hU hM hV hT hrep hc hrep' hc' _ ?_
  intro Z _
  have hΩ := etaleNodalTargetDifferentials_isFiniteLocallyFree y₀ hY hS
  exact nodalTensor_chartPresentation hU FΩ N.line
    (isFiniteLocallyFree_modulePullback_of_isFiniteLocallyFree _ _
      (inducedEtaleRingedToposMorphism F hY hU) hΩ)
    ⟨inferInstance, inferInstance⟩ Z.toCurve

end HodgeAtoms.Stack
