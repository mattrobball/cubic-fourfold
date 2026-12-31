module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.smoothing_local
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_etale_local_frame.atlas_open_charts_coversTop
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.etale_base_change.etale_module_pullback_exactness
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.global_curve_index_resolution.derived_pullback_homology_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.global_curve_index_resolution.finite_locally_free_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.smoothing_atlas
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.representable_nodal_duality_descent.etale_perfect_of_scheme_cover_realization.atlasChartEq.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.conormal_bundle
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "dm" X:arg => schemeStack_isDeligneMumford X

open TauCeti.SheafOfModules

/-- Minus-first homology of the smoothing complex is a vector bundle
on the node stack, without an ordering of the branches. -/
theorem bigJFixed_smoothing_sheaf {C M : StackOver S} {π : StackOver.Hom C M}
    (A : GWSmoothingAmbient π)
    (E : RelativeDmCotangentPresentation (A.inc.left.vcomp A.family.left)) :
    let K := E.cotangentObject A.nodesDM.1 A.baseDM.1.isAlgebraicStack
    SheafOfModules.isFiniteLocallyFree (ringCatSheaf (structureSheafCommRing
      A.nodes.X.toSchPseudofunctor)) ((DerivedCategory.homologyFunctor _ (-1)).obj K) := by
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
  refine isFiniteLocallyFree_of_etaleSchemeCover_modulePullback A.nodesDM.1 _ X
    (fun x => t ⟨x⟩) (fun x => ht ⟨x⟩) ?_ ?_
  · intro V
    refine (etaleTopology A.nodes.X.toSchPseudofunctor).superset_covering ?_ (cov V)
    intro U g hg
    obtain ⟨j, l⟩ := hg
    refine ⟨j.down, ?_⟩
    dsimp only [T] at l
    rw [atlasOpenChart_eq_schemeStackMap _ _ _ _ _ _ (ht j)] at l
    exact l
  intro x
  let j : ULift.{1} A.locus := ⟨x⟩
  have hex := etaleModulePullback_exact_and_kInjective (t j) A.nodesDM.1 (dm (T j)) (ht j)
  have := hex.1
  have := hex.2.1
  let c := (exact_pullback_homology_comparison
    (inducedEtaleRingedToposMorphism (t j) A.nodesDM.1 (dm (T j))) (-1)).choose
  let e := (h j.down).2.2.2.2.2.2.2.2.2.2.some
  let D := DifferentialStackModules (schemeStack (X j.down))
  let H := DerivedCategory.homologyFunctor D 0
  let N := dmConormalModule (schemeStackMap (i x)) (dm (Y x)) (dm (X x))
  let L := (DerivedCategory.singleFunctor D 0).obj N
  let a₁ := (H.shiftIso (1 : ℤ) (-1) 0 (by decide)).app L
  let a₂ := (DerivedCategory.singleFunctorCompHomologyFunctorIso D 0).app N
  have : AlgebraicGeometry.IsClosedImmersion (i x) := (h x).2.2.2.2.2.1
  have : Smooth (p x) := (h x).2.2.2.2.2.2.1
  have : Smooth (i x ≫ p x) := (h x).2.2.2.2.2.2.2.1
  let r := (c.app K) ≪≫ (DerivedCategory.homologyFunctor D (-1)).mapIso e ≪≫ a₁ ≪≫ a₂
  exact (SheafOfModules.isFiniteLocallyFree (ringCatSheaf (structureSheafCommRing
    (schemeStack (X x)).toSchPseudofunctor))).prop_of_iso r.symm (bigJFixed_conormal_bundle (i x) (p x))

end HodgeAtoms.Stack
