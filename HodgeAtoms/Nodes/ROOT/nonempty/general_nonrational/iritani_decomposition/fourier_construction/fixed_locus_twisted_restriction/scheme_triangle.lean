module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.target_triangle
public import HodgeAtoms.Nodes.Concepts.etale_module_pullback_has_rank
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.trace_duality.pullback_bundles

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.total_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.descended_triangle.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.evaluation_transitivity
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.composite_descent
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.smooth_projection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_public.ofSmoothAtlas.api

public section
namespace HodgeAtoms
open HodgeAtoms.Stack CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces CategoryTheory.Pretriangulated
open scoped Bicategory Pseudofunctor.StrongTrans
attribute [local instance] smallEtaleHasDerivedCategory cechSiteHasDerivedCategory _root_.Child1
set_option quotPrecheck false
local notation "SDM" X:arg => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X)
local notation "S₀" => Spec (.of ℂ)

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- Descent for a composite through a scheme, with first arrow the actual
cotangent pullback along the specified square. -/
theorem bigJFixed_scheme_triangle
    {X : StackInGroupoids.{0}} {Y S : Scheme.{0}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford (schemeStack Y))
    (hS : IsAlgebraicStack (schemeStack S))
    (g : X.toSchPseudofunctor ⟶ (schemeStack Y).toSchPseudofunctor)
    (h : (schemeStack Y).toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor)
    (e : g ≫ h ≅ g.vcomp h ≫ 𝟙 _) :
    let P := RelativeDmCotangentPresentation.ofSmoothAtlas (f := g) hX
      hY.isAlgebraicStack (schemeStackSmoothAtlas Y)
    ∃ (A : RelativeDmCotangentPresentation h) (L : RelativeDmCotangentPresentation (g.vcomp h))
      (m : L.cotangentObject hX hS ⟶ P.cotangentObject hX hY.isAlgebraicStack), ∃ r,
      Triangle.mk (RelativeDmCotangentDescent hY hX hS hS h (g.vcomp h) g (𝟙 _) e A L).val
        m r ∈ distTriang _ := by
  obtain ⟨L,hL,⟨t⟩⟩ := bigJFixed_evaluation_transitivity hX hY.isAlgebraicStack hS g h
    (schemeStackSmoothAtlas Y)
  let P := RelativeDmCotangentPresentation.ofSmoothAtlas (f := g) hX hY.isAlgebraicStack
    (schemeStackSmoothAtlas Y)
  have hP := RelativeDmCotangentPresentation.ofSmoothAtlas_base (f := g) hX
    hY.isAlgebraicStack (schemeStackSmoothAtlas Y)
  have hM := dmCotangentToCechComposite_isIso hX hY.isAlgebraicStack hS P L
    t.chartComparison t.atlasLift
  have hR := smoothPullbackToCotangentPullback_isIso hX hY.isAlgebraicStack hS P L
    t.chartComparison t.atlasLift
  have cmp := bigJFixed_total_comparison hX hY hS g h P L hL hP t e hM
  obtain ⟨a, ha⟩ := cmp
  have des := bigJFixed_descended_triangle hX hY hS g h P L L hL hP t e hR hM
  obtain ⟨r, hr⟩ := des a ha
  exact ⟨_, L, _, r, hr⟩

end HodgeAtoms
