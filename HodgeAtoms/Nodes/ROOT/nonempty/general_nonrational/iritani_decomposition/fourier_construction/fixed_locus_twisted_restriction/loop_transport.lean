module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.graph_comparison
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.truncated_restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.scheme_stack_two_cell
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.value_base_change

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.triangle_expand
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.unit_triangle
public section
open CategoryTheory CategoryTheory.Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
local notation "St" => StackInGroupoids.toSchPseudofunctor

/-- Transport the two pasted comparisons to the original test map.
Only the ordinary identity pullback on the intermediate object remains. -/
theorem bigJFixed_loop_transport {M Q : StackInGroupoids.{0}}
    (hM : IsDeligneMumford M) (hQ : IsDeligneMumford Q)
    {k : St M ⟶ St M} {τ : St Q ⟶ St M} (b : τ ≫ k ≅ τ)
    {T T' : DerivedCategory (DifferentialStackModules M)}
    {W V : DerivedCategory (DifferentialStackModules Q)}
    (r : (dmStackDerivedPullback k hM hM).obj T ⟶ T')
    (s : (dmStackDerivedPullback τ hM hQ).obj T' ⟶ W)
    (z : (dmStackDerivedPullback (Pseudofunctor.StrongTrans.id (St Q)) hQ hQ).obj W ⟶ V) :
    let J := 𝟙 (St Q)
    let α := whiskerLeftIso J b ≪≫ (λ_ τ)
    let H := dmStackDerivedPullback τ hM hQ
    let I := dmStackDerivedPullback J hQ hQ
    let u := (dmDerivedPullbackCompIso k τ hM hM hQ).hom.app T ≫ H.map r ≫ s
    (dmEtaleDerivedTwoMorphism hM hQ α).inv.app T ≫
      (dmDerivedPullbackCompIso (τ ≫ k) J hM hQ hQ).hom.app T ≫ I.map u ≫ z =
    (dmEtaleDerivedTriangleComparison k τ τ b hM hM hQ).inv.app T ≫ H.map r ≫ s ≫
      (dmDerivedPullbackIdentityIso Q hQ).inv.app W ≫ z := by
  intro J α H I u
  have he : α = (λ_ (τ ≫ k)) ≪≫ b := by
    apply Iso.ext
    simp [α,J]
  have hu := bigJFixed_unit_triangle hM hQ (τ ≫ k) T
  have hn := (dmDerivedPullbackIdentityIso Q hQ).inv.naturality u
  simp only [Functor.id_map] at hn
  rw [dmEtaleDerivedTriangleComparison_eq] at hu ⊢
  simp only [dmEtaleDerivedPullbackCoherence.{0}.choose_spec.choose_spec.2.2.2.2.2.2.2,
    Iso.trans_inv, Iso.symm_inv, NatTrans.comp_app] at hu ⊢
  rw [he, ← dmEtaleDerivedTwoMorphism_symm_hom_app, show ((λ_ (τ ≫ k)) ≪≫ b).symm = b.symm ≪≫ (λ_ (τ ≫ k)).symm from rfl,
    dmEtaleDerivedTwoMorphism_trans_app, dmEtaleDerivedTwoMorphism_symm_hom_app,
    dmEtaleDerivedTwoMorphism_symm_hom_app, Category.assoc, ← Category.assoc _ _ (I.map u ≫ z)]
  erw [hu,← Category.assoc _ (I.map u),← hn]
  simp only [u, Category.assoc]

end HodgeAtoms.Stack
