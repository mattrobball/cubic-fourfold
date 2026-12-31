module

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
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.conormal_frame.api
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.cone_point_sieve
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.embedding_chart_cover
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.free_refinement
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.representative_neighborhood
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.ring_lift_extension.affine_etale_thickening
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.affine_neighborhood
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

/-- Both terms split on an affine refinement through the specified point,
with an actual conormal frame for the negative term. -/
theorem regularSpecialization_splitFrame (hX : IsDeligneMumford X) (hS : IsAlgebraicStack S)
    (A : RelativeDmCotangentPresentation p)
    {K : DerivedCategory Mod(X.toSchPseudofunctor)} (P : GlobalTwoTermPresentation X hX K)
    (m : K ⟶ A.cotangentObject hX hS) (N : StackFiniteLocallyFreeModule X)
    (dualIso : (SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj
      (stackFiniteLocallyFree_toEtale N) ≅ P.neg.dual) (c : RelativeConeEmbeddingChart p) (x : c.U) :
    ∃ (b : RelativeConeEmbeddingChart p) (θ : b.point ⟶ c.point),
      IsAffine b.U ∧ IsAffine b.P ∧ Etale θ.base ∧ x ∈ Set.range θ.base ∧
      (∃ (n : ℕ) (w : letI := b.isClosedImmersion; Fin n → Γ(b.i.conormal.obj, ⊤))
          (s : Fin n → N.carrier.val.obj (op b.point)),
        IsConormalFrame hX hS A P.differential (P.iso.hom ≫ m) N dualIso b w s) ∧
      let Z := (normalSheafChartEtaleObject b).object
      let R := structureSheafCommRing X.toSchPseudofunctor
      ∃ (k : ℕ)
        (ι : Fin k → (SheafOfModules.unit ((ringCatSheaf R).over Z) ⟶ P.zero.over Z))
        (π : Fin k → (P.zero.over Z ⟶ SheafOfModules.unit ((ringCatSheaf R).over Z))),
        ∑ i, π i ≫ ι i = 𝟙 _ := by
  obtain ⟨a, f, hf, ⟨y, hy⟩, ha⟩ := exists_chartFrameRefinement hX P c x
  obtain ⟨b, g, hu, hp, hg, ⟨z, hz⟩, ⟨u⟩, M, r, I, j, γ, ht, hγ⟩ :=
    regularSpecialization_affineNeighborhood hX hS A P m a y ha
  obtain ⟨n, ι, π, hsplit⟩ := exists_etaleFrameSplitting (X := X) u P.neg ha.1
  have rep := (hasConormalRepresentative_iff hX hS A P.differential (P.iso.hom ≫ m) b).mpr
    ⟨M, r, I, j, γ, n, ι, π, ht, hγ, hsplit⟩
  refine ⟨b, g ≫ f, hu, hp, show Etale (g.base ≫ f.base) by infer_instance, ⟨z, ?_⟩,
    exists_conormalFrameSections hX hS A P.differential (P.iso.hom ≫ m) N dualIso b rep,
    exists_etaleFrameSplitting (X := X) u P.zero ha.2⟩
  exact (congrArg f.base hz).trans hy

end HodgeAtoms.Stack
