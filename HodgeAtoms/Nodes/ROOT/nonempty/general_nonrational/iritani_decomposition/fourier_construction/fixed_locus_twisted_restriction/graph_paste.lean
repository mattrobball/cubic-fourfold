module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.graph_comparison
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.truncated_restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.scheme_stack_two_cell
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.value_base_change

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
attribute [local instance] smallEtaleHasDerivedCategory
local notation "St" => StackInGroupoids.toSchPseudofunctor

/-- Pasting the two cotangent differentials over a scheme uses the
inverse comparison of the specified composite. -/
theorem bigJFixed_graph_paste {X L F : StackInGroupoids.{0}} {S : Scheme.{0}}
  (hX : IsDeligneMumford X) (hL : IsDeligneMumford L) (hF : IsDeligneMumford F)
  (hS : IsAlgebraicStack (schemeStack S))
  {x : St X ⟶ St (schemeStack S)} {l : St L ⟶ St (schemeStack S)} {f : St F ⟶ St (schemeStack S)}
  (j : St F ⟶ St L) (i : St L ⟶ St X) (m : St F ⟶ St X)
  (c : j ≫ i ≅ m)
  (ci : i ≫ x ≅ l ≫ 𝟙 (St (schemeStack S))) (cj : j ≫ l ≅ f ≫ 𝟙 (St (schemeStack S)))
  (cm : m ≫ x ≅ f ≫ 𝟙 (St (schemeStack S)))
  (A : RelativeDmCotangentPresentation x) (B : RelativeDmCotangentPresentation l)
  (C : RelativeDmCotangentPresentation f) :

    (dmEtaleDerivedTriangleComparison (X := L) (S := X) (T := F) i j m c hL hX hF).inv.app (A.cotangentObject hX hS) ≫
        (dmStackDerivedPullback j hL hF).map
          (RelativeDmCotangentDescent hX hL hS hS x l i (𝟙 _) ci A B).val ≫
          (RelativeDmCotangentDescent hL hF hS hS l f j (𝟙 _) cj B C).val =
      (RelativeDmCotangentDescent hX hF hS hS x f m (𝟙 _) cm A C).val := by
  rw [bigJFixed_graph_comparison, ← dmEtaleDerivedTwoMorphism_symm_hom_app, Category.assoc]
  exact relativeDmCotangentDescent_comp_of_iso hX hL hF hS j i m c.symm ci cj cm
    (Iso.ext (schemeStack_twoCell_eq _ _ _ _ _)) A B C
end HodgeAtoms
