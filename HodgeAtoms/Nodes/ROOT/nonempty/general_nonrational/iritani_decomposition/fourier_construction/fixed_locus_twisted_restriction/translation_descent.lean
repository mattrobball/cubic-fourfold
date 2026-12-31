module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.translation_arrows
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.bfExtensionCriterionAffineLocalHomology.descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.descent_raised
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_triangle_comparison.api

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory

set_option backward.isDefEq.respectTransparency false

/-- Pulling a face differential along a section followed by the section
differential gives the differential of the specified translation. -/
theorem bigJFixed_translation_descent {S : Scheme.{0}} {X Z T : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X) (hZ : IsDeligneMumford Z)
    (hS : IsAlgebraicStack (schemeStack S)) (hT : IsAlgebraicStack T)
    {x : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    {t : Z.toSchPseudofunctor ⟶ T.toSchPseudofunctor}
    {p : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {k : T.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    {w : X.toSchPseudofunctor ⟶ Z.toSchPseudofunctor}
    {v : (schemeStack S).toSchPseudofunctor ⟶ T.toSchPseudofunctor}
    {u : X.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    (c : p ≫ x ≅ t ≫ k) (d : w ≫ t ≅ x ≫ v)
    (a : w ≫ p ≅ u) (b : v ≫ k ≅ 𝟙 _) (e : u ≫ x ≅ x ≫ 𝟙 _)
    (J : RelativeDmCotangentPresentation x) (R : RelativeDmCotangentPresentation t) :
    (dmStackDerivedPullback w hZ hX).map
      (RelativeDmCotangentDescent hX hZ hS hT x t p k c J R).val ≫
      (RelativeDmCotangentDescent hZ hX hT hS t x w v d R J).val =
    (dmEtaleDerivedTriangleComparison (X := Z) (S := X) (T := X) p w u a hZ hX hX).hom.app
      (J.cotangentObject hX hS) ≫
      (RelativeDmCotangentDescent hX hX hS hS x x u (𝟙 _) e J J).val := by
  have step (s : (w ≫ p) ≫ x ≅ x ≫ v ≫ k) :
      (RelativeDmCotangentDescent hX hX hS hS x x (w ≫ p) (v ≫ k) s J J).val =
      (dmEtaleDerivedTwoMorphism hX hX a).hom.app (J.cotangentObject hX hS) ≫
        (RelativeDmCotangentDescent hX hX hS hS x x u (𝟙 _) e J J).val := by
    rw [relativeDmCotangentDescent_val_transport hX hX hS hS (e₁ := s) (e₂ := e)
      a b (schemeStack_cell_eq (X := X) (S := S) _ _), Iso.hom_inv_id_app_assoc]
  have h := (relativeDmCotangent_pasting hX hZ hX hS hT hS p k w v c d J R J).2.1
  have hh := (step _).symm.trans h
  rw [dmEtaleDerivedTriangleComparison_eq,
    dmEtaleDerivedPullbackCoherence.choose_spec.choose_spec.2.2.2.2.2.2.2,
    Iso.trans_hom, NatTrans.comp_app, Iso.symm_hom, Category.assoc, hh,
    Iso.inv_hom_id_app_assoc]
end HodgeAtoms.Stack
