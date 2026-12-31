module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.truncated_equivariant_obstruction_theory
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_dual
public import HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.bounded_finite_locally_free_cochain_comparison_iso
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension.ranks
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
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option autoImplicit false
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

/-- Let `T` be a complex in degrees `-1` and `0` representing the resolution of an obstruction theory
`E'` of `W`, whose degree `0` term is the pullback of the one of an obstruction theory `E` of `M`, and
whose degree `-1` term is an extension of the dual of a bundle `N` by the pullback of the one of `E`.
Then `E'` has a cone witness with resolution `T`. -/
theorem exists_obstructionTheory_of_twoTerm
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
    [hadd : (Sheaf.modulePullback (structureSheafCommRing M.X.toSchPseudofunctor)
      (structureSheafCommRing W.X.toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism w.left hM.1 hW.1)).Additive]
    (T : CochainComplex (DifferentialStackModules W.X) ℤ)
    (hTge : T.IsStrictlyGE (-1)) (hTle : T.IsStrictlyLE 0)
    (θ : DerivedCategory.Q.obj T ≅ DerivedCategory.Q.obj E'.resolution)
    (f : ((Sheaf.modulePullback (structureSheafCommRing M.X.toSchPseudofunctor)
      (structureSheafCommRing W.X.toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism w.left hM.1 hW.1)).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj E.resolution ⟶ T)
    (g : T.X (-1) ⟶ P) (zero : f.f (-1) ≫ g = 0) (hf0 : IsIso (f.f 0))
    (hses : (ShortComplex.mk (f.f (-1)) g zero).ShortExact) :
    ∃ (E'' : RelativePerfectObstructionTheory q.left hW.1 hB.1)
      (hp : E''.presentation = E'.presentation)
      (_ : BehrendFantechiConeWitness hW hB q E'' (r₁ + c) r₀)
      (θ' : DerivedCategory.Q.obj E''.resolution ≅ DerivedCategory.Q.obj E'.resolution)
      (f' : ((Sheaf.modulePullback (structureSheafCommRing M.X.toSchPseudofunctor)
        (structureSheafCommRing W.X.toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism w.left hM.1 hW.1)).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj E.resolution ⟶ E''.resolution)
      (g' : E''.resolution.X (-1) ⟶ P) (zero' : f'.f (-1) ≫ g' = 0),
      E''.morphism = θ'.hom ≫ E'.morphism ≫
        eqToHom (congrArg (fun R => R.cotangentObject hW.1 hB.1) hp.symm) ∧
      DerivedCategory.Q.map f' ≫ θ'.hom = DerivedCategory.Q.map f ≫ θ.hom ∧
      IsIso (f'.f 0) ∧ (ShortComplex.mk (f'.f (-1)) g' zero').ShortExact := by
  let : CategoryTheory.Limits.HasPullbacks (AlgebraicSpaceEtaleObject W.X.toSchPseudofunctor) :=
    etaleSite_hasPullbacks W.X.toSchPseudofunctor
  -- its terms are finite locally free
  have hPrank : EtaleModuleHasRank
      ((SheafOfModules.restrictScalars (structureSheafComparison W.X).inv).obj P) c :=
    etaleModuleHasRank_of_iso
      ((SheafOfModules.restrictScalars (structureSheafComparison W.X).inv).mapIso ε)
      (etaleModuleHasRank_restrictScalars_toEtale hW.1 (stackFiniteLocallyFree_dual N) c
        (stackFiniteLocallyFree_dual_rank N c hN))
  have hT1 : SheafOfModules.isFiniteLocallyFree
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing W.X.toSchPseudofunctor))
      (T.X (-1)) :=
    isFiniteLocallyFree_of_shortExact (structureSheafCommRing W.X.toSchPseudofunctor) hses
      (isFiniteLocallyFree_modulePullback_term hM.1 hW.1 w E.resolution (-1)
        E.finiteLocallyFreeMinusOne)
      (isFiniteLocallyFree_of_etaleModuleHasRank P c hPrank)
  have hT0 : SheafOfModules.isFiniteLocallyFree
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing W.X.toSchPseudofunctor))
      (T.X 0) :=
    ObjectProperty.IsClosedUnderIsomorphisms.of_iso (asIso (f.f 0))
      (isFiniteLocallyFree_modulePullback_term hM.1 hW.1 w E.resolution 0
        E.finiteLocallyFreeZero)
  let E'' : RelativePerfectObstructionTheory q.left hW.1 hB.1 :=
    { presentation := E'.presentation
      resolution := T
      boundedBelow := hTge
      boundedAbove := hTle
      finiteLocallyFreeMinusOne := hT1
      finiteLocallyFreeZero := hT0
      morphism := θ.hom ≫ E'.morphism
      isoH0 := isIso_map_iso_hom_comp _ θ _ E'.isoH0
      epiHMinus1 := epi_map_iso_hom_comp _ θ _ E'.epiHMinus1 }
  have hRanks : E''.HasRanks (r₁ + c) r₀ :=
    hasRanks_of_pullback_extension (hadd := hadd) w E hE.geometry.ranks E'' P hPrank f g zero hf0 hses
  have hE'' : BehrendFantechiConeWitness hW hB q E'' (r₁ + c) r₀ :=
    (relativeBehrendFantechiConePresentation hW hB q E''
      (E''.coneHypotheses_of_hasRanks hW hB q hRanks)).some
  exact ⟨E'', rfl, hE'', θ, f, g, zero,
    (congrArg (fun z => θ.hom ≫ z) (Category.comp_id E'.morphism)).symm, rfl, hf0, hses⟩

end HodgeAtoms
