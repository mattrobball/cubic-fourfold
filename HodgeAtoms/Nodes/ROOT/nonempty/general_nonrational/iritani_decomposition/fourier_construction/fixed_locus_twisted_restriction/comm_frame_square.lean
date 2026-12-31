module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_morphism.api
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.frame_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.comm_frame_duals
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.comm_frame_values

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.relative_obstruction_base_change_compatibility
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.BehrendFantechiConeWitness
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.quotientPart
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_pullbackMap
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.conormal_frame
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_point_sieve.chart_square
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.f_side_presentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.conormal_frame.api
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.frame_values
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.frame_duals
public section

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces MonoidalCategory
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)
open HomologicalComplex

namespace HodgeAtoms.Stack

set_option quotPrecheck false in
local notation "Mod(" X ")" => SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing X))

attribute [local instance] smallEtaleHasDerivedCategory etaleSite_hasPullbacks

variable {X S : StackInGroupoids.{0}} {p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
  {X' S' : StackInGroupoids.{0}} {p' : X'.toSchPseudofunctor ⟶ S'.toSchPseudofunctor}
  {g : X'.toSchPseudofunctor ⟶ X.toSchPseudofunctor} {i : S'.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
  {e : g ≫ p ≅ p' ≫ i}

/-- Given a square of relative embedding charts for maps from Deligne–Mumford stacks to algebraic stacks, take a globally two-term presented derived arrow to the lower relative cotangent complex and a module identifying with the dual negative term. A conormal frame pulls back along the chart square to a conormal frame for the derived pullback arrow followed by cotangent descent, with the induced dual identification. Its sections are the conormal images and the restrictions along the chart point map. -/
theorem IsConormalFrame.map_morphism (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (hS : IsAlgebraicStack S) (hS' : IsAlgebraicStack S')
    (A : RelativeDmCotangentPresentation p) (A' : RelativeDmCotangentPresentation p')
    {K : DerivedCategory Mod(X.toSchPseudofunctor)} (P : GlobalTwoTermPresentation X hX K)
    (m : K ⟶ A.cotangentObject hX hS)
    (N : StackFiniteLocallyFreeModule X)
    (dualIso : (SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj
      (stackFiniteLocallyFree_toEtale N) ≅ P.neg.dual)
    {W : RelativeConeEmbeddingChart p} {W' : RelativeConeEmbeddingChart p'}
    (sq : EmbeddingChartMorphism (g := g) (i := i) e W W') {n : ℕ}
    (w : letI := W.isClosedImmersion; Fin n → Γ(W.i.conormal.obj, ⊤)) (s : Fin n → N.carrier.val.obj (op W.point))
    (h : IsConormalFrame hX hS A P.differential (P.iso.hom ≫ m) N dualIso W w s) :
    IsConormalFrame hX' hS' A' ((Sheaf.modulePullback _ _ (inducedEtaleRingedToposMorphism g hX hX')).map P.differential)
      ((pullbackPresentationIso g hX hX' P).hom ≫ (dmStackDerivedPullback g hX hX').map m ≫
        (RelativeDmCotangentDescent hX hX' hS hS' p p' g i e A A').val)
      (stackFiniteLocallyFree_pullback g N) (dualTermIso hX hX' g N P.neg P.neg_locallyFree dualIso) W'
      (fun k => sq.conormalSection (w k)) (fun k => N.carrier.val.map sq.pointMap.op (s k)) := by
  obtain ⟨y, hv, hd⟩ :=
    (IsConormalFrame.parts hX hS A P.differential (P.iso.hom ≫ m) N dualIso W w s) h
  let Z₁ := (normalSheafChartEtaleObject W).object
  let Z₂ := (normalSheafChartEtaleObject W').object
  let u : (sectionPairPresheaf g Z₁ hX hX').obj (op Z₂) :=
    ⟨AlgSpace.ofScheme.map sq.h, Bicategory.whiskerRightIso (B := SchPseudofunctor.{0})
      (eqToIso (schemeStackMap_def sq.h).symm) W.toSource ≪≫ sq.c₁.symm⟩
  let y' := fun k => etaleSectionPullbackPub g hX hX' P.neg Z₁ Z₂ u (y k)
  refine (isConormalFrame_of_parts _ _ _ _ _ _ _ _ _ _) ⟨y', ?_, ?_⟩
  · exact EmbeddingChartMorphism.conormalValues_map_square hX hX' hS hS' A A' P m sq w y hv
  · exact EmbeddingChartMorphism.dualFrame_map_square hX hX' P N dualIso sq s y hd

end HodgeAtoms.Stack
