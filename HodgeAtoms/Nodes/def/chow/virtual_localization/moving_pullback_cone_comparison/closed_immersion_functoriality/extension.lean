module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.truncated_equivariant_obstruction_theory
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_dual
public import HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.bounded_finite_locally_free_cochain_comparison_iso
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension.of_triangle
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension.theory
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension.map_iso
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.stage_reduction.split_ranks
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_open_restriction_cone_witness.geometry
import Mathlib.Algebra.Homology.DerivedCategory.Basic
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_hypotheses_of_ranks
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.relativeBehrendFantechiConePresentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.grr_etale_frames
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_perfect_pullback_chart_model
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.index_class_independence.flf_extension
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.base_bundle
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.rank_stabilization.padded_rank.of_rank

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Pretriangulated
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option autoImplicit false
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- **A two-term resolution of a cone by a bundle.** Let `E` and `E'` be obstruction theories of `M` and
`W` over `B`, and suppose the restriction of `E` to `W` maps to `E'` with cone the shift of a bundle
`P`. Then `E'` has a resolution `E''` whose term in degree `0` is the restriction of the one of `E`,
whose term in degree `-1` is an extension of `P` by the restriction of the one of `E`, and for which
the map from the restriction of `E` is the inclusion of the terms. -/
theorem exists_obstructionTheory_extension
    {k : Type} [Field k] {W M B : StackOver (Spec (CommRingCat.of k))} {b : ℤ}
    (hW : IsSeparatedDMFiniteType W) (hM : IsSeparatedDMFiniteType M)
    (hB : SmoothAlgebraicStackOfDimension B b)
    (w : StackOver.Hom W M) (p : StackOver.Hom M B) (q : StackOver.Hom W B)
    {r₁ r₀ c : ℕ}
    (E : RelativePerfectObstructionTheory p.left hM.1 hB.1)
    (hE : BehrendFantechiConeWitness hM hB p E r₁ r₀)
    (E' : RelativePerfectObstructionTheory q.left hW.1 hB.1)
    (N : StackFiniteLocallyFreeModule W.X)
    (hN : ∀ (x : W.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (N.pullback x).rank t = c)
    (P : DifferentialStackModules W.X)
    (ε : (SheafOfModules.restrictScalars (structureSheafComparison W.X).hom).obj
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_dual N)) ≅ P)
    (δ : dmDegreeZero P ⟶
      (dmStackDerivedPullback w.left hM.1 hW.1).obj (DerivedCategory.Q.obj E.resolution))
    (j : (dmStackDerivedPullback w.left hM.1 hW.1).obj (DerivedCategory.Q.obj E.resolution) ⟶
      DerivedCategory.Q.obj E'.resolution)
    (d : DerivedCategory.Q.obj E'.resolution ⟶ (dmDegreeZero P)⟦(1 : ℤ)⟧)
    (triangle : Triangle.mk δ j d ∈ distTriang _) :
    letI : (Sheaf.modulePullback (structureSheafCommRing M.X.toSchPseudofunctor)
      (structureSheafCommRing W.X.toSchPseudofunctor) (inducedEtaleRingedToposMorphism w.left hM.1 hW.1)).Additive :=
      (Sheaf.modulePullback_preserves_kflat_and_quasi_iso (structureSheafCommRing M.X.toSchPseudofunctor)
        (structureSheafCommRing W.X.toSchPseudofunctor) (inducedEtaleRingedToposMorphism w.left hM.1 hW.1)).choose
    ∃ (E'' : RelativePerfectObstructionTheory q.left hW.1 hB.1)
      (hp : E''.presentation = E'.presentation)
      (_ : BehrendFantechiConeWitness hW hB q E'' (r₁ + c) r₀)
      (θ : DerivedCategory.Q.obj E''.resolution ≅ DerivedCategory.Q.obj E'.resolution)
      (f : ((Sheaf.modulePullback (structureSheafCommRing M.X.toSchPseudofunctor)
      (structureSheafCommRing W.X.toSchPseudofunctor) (inducedEtaleRingedToposMorphism w.left hM.1 hW.1)).mapHomologicalComplex (ComplexShape.up ℤ)).obj E.resolution ⟶ E''.resolution)
      (g : E''.resolution.X (-1) ⟶ P) (zero : f.f (-1) ≫ g = 0),
      E''.morphism = θ.hom ≫ E'.morphism ≫
        eqToHom (congrArg (fun R => R.cotangentObject hW.1 hB.1) hp.symm) ∧
      j ≫ θ.inv = (Sheaf.ringedToposPullbackCochainComparison (structureSheafCommRing M.X.toSchPseudofunctor)
        (structureSheafCommRing W.X.toSchPseudofunctor) (inducedEtaleRingedToposMorphism w.left hM.1 hW.1)).app E.resolution ≫
        DerivedCategory.Q.map f ∧
      IsIso (f.f 0) ∧ (ShortComplex.mk (f.f (-1)) g zero).ShortExact := by
  have hadd : (Sheaf.modulePullback (structureSheafCommRing M.X.toSchPseudofunctor)
    (structureSheafCommRing W.X.toSchPseudofunctor)
    (inducedEtaleRingedToposMorphism w.left hM.1 hW.1)).Additive :=
    (Sheaf.modulePullback_preserves_kflat_and_quasi_iso (structureSheafCommRing M.X.toSchPseudofunctor)
      (structureSheafCommRing W.X.toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism w.left hM.1 hW.1)).choose
  obtain ⟨hBge, hBle⟩ := isStrictly_bounds_mapHomologicalComplex
    (Sheaf.modulePullback (structureSheafCommRing M.X.toSchPseudofunctor)
      (structureSheafCommRing W.X.toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism w.left hM.1 hW.1)) E.resolution E.boundedBelow E.boundedAbove
  have hcomp : IsIso ((Sheaf.ringedToposPullbackCochainComparison
      (structureSheafCommRing M.X.toSchPseudofunctor) (structureSheafCommRing W.X.toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism w.left hM.1 hW.1)).app E.resolution) := by
    refine boundedFiniteLocallyFreeCochainComparisonIso _ _ _ _ (-1) 0 ?_ ?_
    · intro n hn
      rcases hn with h | h
      · exact (CochainComplex.isStrictlyGE_iff E.resolution (-1)).mp E.boundedBelow n h
      · exact (CochainComplex.isStrictlyLE_iff E.resolution 0).mp E.boundedAbove n h
    · intro n hn1 hn2
      interval_cases n
      · exact E.finiteLocallyFreeMinusOne
      · exact E.finiteLocallyFreeZero
  -- the two-term complex of the cone
  obtain ⟨T, θ, f, g, zero, hTge, hTle, hjθ, hf0, hses⟩ :=
    exists_twoTerm_of_triangle hBge hBle (@asIso _ _ _ _ _ hcomp) δ j d triangle
  -- the theory with this resolution
  obtain ⟨E'', hp, hE'', θ', f', g', zero', hm, hf, hf0', hses'⟩ :=
    exists_obstructionTheory_of_twoTerm (hadd := hadd) hW hM hB w p q E hE E' N hN P ε T hTge hTle θ f g
      zero hf0 hses
  refine ⟨E'', hp, hE'', θ', f', g', zero', hm, ?_, hf0', hses'⟩
  rw [Iso.comp_inv_eq] at hjθ ⊢
  rw [hjθ, Category.assoc, Category.assoc]
  exact congrArg _ hf.symm

end HodgeAtoms
