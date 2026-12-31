module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.smoothing_local
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_etale_local_frame.atlas_open_charts_coversTop
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.etale_base_change.etale_module_pullback_exactness
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.global_curve_index_resolution.derived_pullback_homology_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.global_curve_index_resolution.chart_h1_vanishing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.smoothing_atlas
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.representable_nodal_duality_descent.etale_perfect_of_scheme_cover_realization.atlasChartEq.api
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "dm" X:arg => schemeStack_isDeligneMumford X

/-- The relative cotangent complex of the node map is concentrated in degree
minus one on the entire node stack. -/
theorem bigJFixed_smoothing_degree {C M : StackOver S} {π : StackOver.Hom C M}
    (A : GWSmoothingAmbient π)
    (E : RelativeDmCotangentPresentation (A.inc.left.vcomp A.family.left)) :
    let K := E.cotangentObject A.nodesDM.1 A.baseDM.1.isAlgebraicStack
    K.IsGE (-1) ∧ K.IsLE (-1) := by
  intro K
  obtain ⟨hs,h⟩ := bigJFixed_smoothing_local A E
  choose X Y a b i p h using h
  let T := fun j : ULift.{1} A.locus => X j.down
  let t := fun j : ULift.{1} A.locus => (schemeStackMap (a j.down)).vcomp A.toNodes
  have ht (j : ULift.{1} A.locus) : IsRepresentableWith (HoldsViaSome @Etale) (t j) :=
    (h j.down).2.2.2.2.2.2.2.2.2.1
  have cov := atlas_open_charts_coversTop A.nodesDM.1 A.locus A.toNodes
    (bigJFixed_smoothing_atlas A).1 hs _ T (fun j => a j.down)
    (fun j => (h j.down).2.2.1) (fun x => ⟨⟨x⟩, (h x).2.2.2.1⟩)
  suffices hz : ∀ k : ℤ, k ≠ -1 → Limits.IsZero ((DerivedCategory.homologyFunctor _ k).obj K) from
    ⟨(DerivedCategory.isGE_iff K _).mpr fun k hk => hz k hk.ne,
     (DerivedCategory.isLE_iff K _).mpr fun k hk => hz k hk.ne'⟩
  intro k hk
  refine isZero_of_etaleSchemeCover_modulePullback A.nodesDM.1 _ T t ht ?_ ?_
  · refine Eq.mp (congrArg (etaleTopology A.nodes.X.toSchPseudofunctor).CoversTop ?_) cov
    funext j
    exact atlasOpenChart_eq_schemeStackMap _ _ _ _ _ _ (ht j)
  intro j
  have hex := etaleModulePullback_exact_and_kInjective (t j) A.nodesDM.1 (dm (T j)) (ht j)
  have := hex.1
  have := hex.2.1
  let c := (exact_pullback_homology_comparison
    (inducedEtaleRingedToposMorphism (t j) A.nodesDM.1 (dm (T j))) k).choose
  let e := (h j.down).2.2.2.2.2.2.2.2.2.2.some
  let D := DifferentialStackModules (schemeStack (X j.down))
  refine (c.app K).isZero_iff.mpr ?_
  refine ((DerivedCategory.homologyFunctor D k).mapIso e).isZero_iff.mpr ?_
  let τ := DerivedCategory.TStructure.t (C := D)
  let L := (DerivedCategory.singleFunctor D 0).obj
    (dmConormalModule (schemeStackMap (i j.down)) (dm (Y j.down)) (dm (X j.down)))
  rcases lt_or_gt_of_ne hk with hlt | hgt
  · have : τ.IsGE L 0 := inferInstanceAs (L.IsGE 0)
    have := τ.isGE_shift L 0 1 (-1)
    exact DerivedCategory.isZero_of_isGE (L⟦(1 : ℤ)⟧) (-1) k hlt
  · have : τ.IsLE L 0 := inferInstanceAs (L.IsLE 0)
    have := τ.isLE_shift L 0 1 (-1)
    exact DerivedCategory.isZero_of_isLE (L⟦(1 : ℤ)⟧) (-1) k hgt

end HodgeAtoms.Stack
