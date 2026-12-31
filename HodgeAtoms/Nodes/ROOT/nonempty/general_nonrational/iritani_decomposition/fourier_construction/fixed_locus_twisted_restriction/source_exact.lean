module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.Vanishing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.parallel_path
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.path_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.parallel_pair
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.restrict_pair
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.path_boundary
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_bundle_stack_splitting.torsor_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.derived_pullback_structures
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.tower_endpoint
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.projector_difference
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.source_bound
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.source_amplitude
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_le
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image.triangulatedness
import Mathlib.CategoryTheory.Triangulated.Adjunction
public section
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open SimplicialSpaceEtaleSite
attribute [local instance] smallEtaleHasDerivedCategory cechSiteHasDerivedCategory _root_.Child1
open CategoryTheory.Pretriangulated DerivedCategory
set_option cleanup.letToHave false in
/-- Pull the absolute obstruction triangle with the adjunction shift
and identify its boundary and its nonnegative comparison. -/
theorem bigJFixed_source_exact
    {X B S : StackInGroupoids.{0}}
    {g : StackInGroupoids.Hom X B} {h : StackInGroupoids.Hom B S}
    {f : StackInGroupoids.Hom X S} {hf : f = g.vcomp h}
    {hX : IsDeligneMumford X} {hB : IsAlgebraicStack B} {hS : IsAlgebraicStack S}
    {rel : RelativePerfectObstructionTheory g hX hB}
    {pF : RelativeDmCotangentPresentation f}
    {trans : StackCotangentTransitivityForComposite g h hX hB hS
      rel.presentation (hf ▸ pF)}
    (A : StableMapAbsoluteObstructionTheory g h f hf hX hB hS rel pF trans)
    {W : DerivedCategory (SheafOfModules.{1}
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))}
    (j : W ≅ A.homotopyFiber.fiber)
    (a : W ⟶ (hf ▸ pF : RelativeDmCotangentPresentation (g.vcomp h)).cotangentObject hX hS)
    (ha : a = j.hom ≫ A.morphism)
    (hw : PerfectAmplitudeComplex X hX W)
    {Q : StackInGroupoids.{0}} (hQ : IsDeligneMumford Q) (τ : StackInGroupoids.Hom Q X) :
    let i := j.hom ≫ A.homotopyFiber.inclusion
    let δ := A.homotopyFiber.out ≫ j.inv⟦(1 : ℤ)⟧'
    let F := dmStackDerivedPullback τ hX hQ
    let p := inducedEtaleRingedToposMorphism τ hX hQ
    letI := unboundedTotalDirectImageCommShift p
    letI : F.CommShift ℤ := (derivedPullbackDirectImageAdjunction _ _ p).derivedAdj.leftAdjointCommShift ℤ
    let c := F.map δ ≫ (F.commShiftIso (1 : ℤ)).hom.app W
    Triangle.mk (F.map i) (F.map rel.morphism ≫ F.map trans.transitivity) c ∈ distTriang _ ∧
      c ≫ (F.map a)⟦(1 : ℤ)⟧' = F.map trans.middle ≫ (F.commShiftIso 1).hom.app _ ∧
      ∀ n : ℤ, 0 ≤ n → IsIso ((homologyFunctor _ n).map (F.map a)) := by
  intro i δ F p
  let := unboundedTotalDirectImageCommShift p
  let adj := (derivedPullbackDirectImageAdjunction _ _ p).derivedAdj
  let := adj.leftAdjointCommShift ℤ
  intro c
  obtain ⟨_, _, htri⟩ := unboundedTotalDirectImage_isTriangulated p
  let : (unboundedTotalDirectImage p).IsTriangulated := htri
  let : adj.CommShift ℤ := adj.commShift_of_rightAdjoint ℤ
  let : F.CommShift ℤ := adj.leftAdjointCommShift ℤ
  let : F.IsTriangulated := adj.isTriangulated_leftAdjoint
  obtain ⟨ht, _, hm⟩ := bigJFixed_source_triangle A j a ha
  refine ⟨?_, ?_, ?_⟩
  · rw [← F.map_comp]
    exact F.map_distinguished _ ht
  · unfold c
    rw [Category.assoc, ← F.commShiftIso_hom_naturality, ← Category.assoc, ← F.map_comp]
    exact congrArg (fun m => F.map m ≫ _) hm
  · apply bigJFixed_source_bound F (dmStackDerivedPullback_isTriangulated_isLE τ hX hQ).2 a
      (perfectAmplitudeComplex_isLE_zero hX W hw) (relativeDmCotangent_isLE _ hX hS)
    · rw [ha, Functor.map_comp]
      have := A.isoH0
      infer_instance
    · rw [ha, Functor.map_comp]
      have := A.epiHMinus1
      infer_instance

end HodgeAtoms.Stack
