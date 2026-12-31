module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_map_realization_properties
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent_public.PresentationSquare
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition_public.CochainPresentationCompatSquare
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_action_public.TorusStableMapPostcompositionAction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_complex
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_mixed_quotient

public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors_public.moduleWeightProjector

public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.spanning
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.finite
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_upper_bound.finite_affine_chart_cover
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks.api
import StacksFrontier.CategoryTheory.Sites.QuasiCompact.ModuleFilteredColimitSections
import StacksFrontier.Topology.Sheaves.Cohomology.LocallyConcentratedFormality
import TauCeti.CategoryTheory.Sites.Over.Basic

public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.support
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.tests
import TauCeti.CategoryTheory.Sites.Sieves.Basic
public noncomputable section

open Stacks.Sheaves.LocalGeneration TauCeti.AlgebraicGeometry.Spaces

open Opposite CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory

open CategoryTheory.Limits

set_option backward.isDefEq.respectTransparency false in
/-- Affine étale charts are quasi-compact objects of the small étale site. -/
theorem quasiCompact_affineEtaleChart {X : StackInGroupoids.{0}} (hX : IsDeligneMumford X)
    (U : AffineEtaleChart X) :
    Stacks.CategoryTheory.GrothendieckTopology.IsQuasiCompactObject
      (etaleTopology X.toSchPseudofunctor) U.object := by
  classical
  intro V hv
  let J := etaleTopology X.toSchPseudofunctor
  let T := Over.mk (𝟙 U.object)
  have ha : IsAffineEtaleObject U.object := (isAffineEtaleObject_iff _).2
    ⟨Spec U.A,inferInstance,⟨U.chart ≪≫ AlgSpace.ofScheme.mapIso U.specIso⟩⟩
  obtain ⟨n,W,j,hw,_,hj⟩ := affineSlice_finiteAffineSubcover X hX U.object ha
    ((Sieve.overEquiv T).symm V.sieve₀) (J.overEquiv_symm_mem_over T V.sieve₀ hv)
  have h (k : Fin n) : ∃ (i : V.I₀) (g : (W k).left ⟶ V.X i), g ≫ V.f i = (j k).left := by
    have hh : V.sieve₀ (j k).left := hj k
    obtain ⟨_, g, _, ⟨i⟩, e⟩ := hh
    exact ⟨i,g,e⟩
  choose i g hg using h
  let D : PreZeroHypercover.{1} U.object :=
    ⟨ULift.{1} (Fin n),fun k => (W k.down).left,fun k => (j k.down).left⟩
  let φ : D.Hom V := ⟨fun k => i k.down,fun k => g k.down,fun k => hg k.down⟩
  refine ⟨D,φ,J.superset_covering ?_ ((J.ofArrows_mem_over_iff W j).mp hw),Set.finite_range _⟩
  exact Sieve.ofArrows_le_iff.mpr (fun k => D.sieve₀_f ⟨k⟩)

set_option backward.isDefEq.respectTransparency false in
/-- Maps out of a finite type module on a finite type complex DM stack into a direct
sum have a global finite coordinate expansion. -/
theorem finiteSupport_of_finiteType_dm {X : StackOver (Spec (CommRingCat.of ℂ))}
    (hX : IsDeligneMumford X.X) (hft : dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    {B : DifferentialStackModules X.X} [B.IsFiniteType]
    {I : Type 1} [DecidableEq I] (F : I → DifferentialStackModules X.X)
    (f : B ⟶ ∐ F) :
    ∃ s : Finset I, f = ∑ i ∈ s, (f ≫ Sigma.π F i) ≫ Sigma.ι F i := by
  classical
  let R := ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor)
  obtain ⟨K,hK,U,hcov,h⟩ := finiteAffineLiftCover hX hft (𝟙 B)
  choose n x hx using h
  have H (z : Σ k, Fin (n k)) := finiteSupport_of_quasiCompact_section
    (R := R) F _ (quasiCompact_affineEtaleChart hX (U z.1))
    (f.val.app (op (U z.1).object) (x z.1 z.2))
  choose s hs using H
  let t := Finset.univ.biUnion s
  refine ⟨t,?_⟩
  have eq : f ≫ (∑ i ∈ t, Sigma.π F i ≫ Sigma.ι F i) = f := by
    apply Stacks.SheafOfModules.hom_ext_of_coversTop (R := R) hcov
    intro k
    apply hom_ext_of_locallySpans (R:=R) _ (hx k)
    intro j
    exact hs ⟨k,j⟩ t (Finset.subset_biUnion_of_mem s (Finset.mem_univ _))
  simpa only [Preadditive.comp_sum, Category.assoc] using eq.symm

end HodgeAtoms
