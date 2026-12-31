module
public import HodgeAtoms.Nodes.def.stack_layer.relative_perfect_obstruction_theory_public.RelativePerfectObstructionTheory
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.graph_comparison
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.truncated_restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.scheme_stack_two_cell
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.value_base_change

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
local notation "St" => StackInGroupoids.toSchPseudofunctor

set_option cleanup.letToHave false in
/-- The relative obstruction arrow commutes with the chart projection
for every cotangent presentation of the chart over the same base. -/
theorem bigJFixed_chart_arrow {M W U B : StackInGroupoids.{0}}
    (hM : IsDeligneMumford M) (hW : IsDeligneMumford W) (hU : IsDeligneMumford U)
    (hB : IsAlgebraicStack B)
    (g : St M ⟶ St B) (p : St W ⟶ St B) (f : St U ⟶ St B)
    (τ : St W ⟶ St M) (w : St U ⟶ St W) (r : St U ⟶ St M)
    (b : τ ≫ g ≅ p ≫ 𝟙 (St B)) (a : w ≫ p ≅ f ≫ 𝟙 (St B))
    (c : w ≫ τ ≅ r)
    (A : RelativePerfectObstructionTheory g hM hB)
    (E : RelativePerfectObstructionTheory p hW hB)
    (q : (dmStackDerivedPullback τ hM hW).obj (DerivedCategory.Q.obj A.resolution) ⟶
      DerivedCategory.Q.obj E.resolution)
    (hq : (dmStackDerivedPullback τ hM hW).map A.morphism ≫
      (RelativeDmCotangentDescent hM hW hB hB g p τ (𝟙 _) b A.presentation E.presentation).val =
      q ≫ E.morphism) :
    let L := dmStackDerivedPullback w hW hU
    let cmp := dmEtaleDerivedTriangleComparison (X := W) (S := M) (T := U) τ w r c hW hM hU
    ∃ d : r ≫ g ≅ f ≫ 𝟙 (St B), ∀ J : RelativeDmCotangentPresentation f,
      (dmStackDerivedPullback r hM hU).map A.morphism ≫
        (RelativeDmCotangentDescent hM hU hB hB g f r (𝟙 _) d A.presentation J).val =
      (cmp.inv.app (DerivedCategory.Q.obj A.resolution) ≫ L.map q) ≫ L.map E.morphism ≫
        (RelativeDmCotangentDescent hW hU hB hB p f w (𝟙 _) a E.presentation J).val := by
  intro L cmp
  let d : r ≫ g ≅ f ≫ 𝟙 (St B) :=
    Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) c.symm g ≪≫
      ((Bicategory.associator (B := SchPseudofunctor.{0}) w τ g ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) w b ≪≫
        (Bicategory.associator (B := SchPseudofunctor.{0}) w p (𝟙 (St B))).symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) a (𝟙 (St B)) ≪≫
        Bicategory.associator (B := SchPseudofunctor.{0}) f (𝟙 (St B)) (𝟙 (St B))) ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) f (Bicategory.leftUnitor (𝟙 (St B))))
  refine ⟨d, fun J => ?_⟩
  have he := relativeDmCotangentDescent_comp_of_iso hM hW hU hB w τ r c.symm b a d rfl
    A.presentation E.presentation J
  rw [dmEtaleDerivedTwoMorphism_symm_hom_app, ← Category.assoc,
    ← bigJFixed_graph_comparison] at he
  rw [← he, ← Category.assoc, cmp.inv.naturality]
  simp only [Functor.comp_map, Category.assoc]
  rw [← Functor.map_comp_assoc, hq, Functor.map_comp, Category.assoc]
end HodgeAtoms.Stack
