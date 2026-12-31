module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arm_associator
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.series_active
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_triangle_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.dm_pullback_laws
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.bfExtensionCriterionAffineLocalHomology.descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.scheme_stack_two_cell

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1

/-- An endomorphism of a pullback, pulled back once more and transported to the pullback along the
composite, is the same for the composition isomorphism and for the comparison of the trivial cell. -/
theorem bigJFixed_projector_comparison {X Y Z : StackInGroupoids.{0}}
    (f : StackInGroupoids.Hom Y X) (g : StackInGroupoids.Hom Z Y)
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z)
    (K : DerivedCategory (DifferentialStackModules X))
    (p : (dmStackDerivedPullback f hX hY).obj K ⟶ (dmStackDerivedPullback f hX hY).obj K) :
    ((dmDerivedPullbackCompIso f g hX hY hZ).app K).hom ≫ (dmStackDerivedPullback g hY hZ).map p ≫
        ((dmDerivedPullbackCompIso f g hX hY hZ).app K).inv =
      ((dmEtaleDerivedTriangleComparison f g (g.vcomp f)
          (@Iso.refl _ Pseudofunctor.StrongTrans.homCategory (g.vcomp f)) hY hX hZ).app K).inv ≫
        (dmStackDerivedPullback g hY hZ).map p ≫
        ((dmEtaleDerivedTriangleComparison f g (g.vcomp f)
          (@Iso.refl _ Pseudofunctor.StrongTrans.homCategory (g.vcomp f)) hY hX hZ).app K).hom := by
  have e : (dmEtaleDerivedTriangleComparison f g (g.vcomp f)
      (@Iso.refl _ Pseudofunctor.StrongTrans.homCategory (g.vcomp f)) hY hX hZ).app K =
      ((dmDerivedPullbackCompIso f g hX hY hZ).app K).symm := by
    apply Iso.ext
    obtain ⟨-, -, -, -, -, -, -, hc⟩ := dmEtaleDerivedPullbackCoherence.{0}.choose_spec.choose_spec
    rw [dmEtaleDerivedTriangleComparison_eq,hc]
    exact (congrArg (fun q => ((dmDerivedPullbackCompIso f g hX hY hZ).app K).inv ≫ q)
      (dmEtaleDerivedTwoMorphism_refl_app hX hZ (g.vcomp f) K)).trans (Category.comp_id _)
  rw [e]
  rfl

local notation "St" => StackInGroupoids.toSchPseudofunctor
local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)

/-- A direct summand of the pullback along a composite, cut out by a pulled back endomorphism, is
carried by a two-cell to a direct summand of the pullback along the target of the two-cell. -/
theorem bigJFixed_retract_along {X Y Z : StackInGroupoids.{0}}
    (f : St Y ⟶ St X) (g : St Z ⟶ St Y) (k : St Z ⟶ St X) (a : g ≫ f ≅ k)
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z) (K : D[X])
    (p : (dmStackDerivedPullback f hX hY).obj K ⟶ (dmStackDerivedPullback f hX hY).obj K)
    {A : D[Z]} (R : Retract A ((dmStackDerivedPullback (g ≫ f) hX hZ).obj K))
    (hR : R.r ≫ R.i = ((dmDerivedPullbackCompIso f g hX hY hZ).app K).hom ≫
      (dmStackDerivedPullback g hY hZ).map p ≫ ((dmDerivedPullbackCompIso f g hX hY hZ).app K).inv) :
    ∃ R' : Retract A ((dmStackDerivedPullback k hX hZ).obj K),
      R'.r ≫ R'.i = ((dmEtaleDerivedTriangleComparison f g k a hY hX hZ).app K).inv ≫
        (dmStackDerivedPullback g hY hZ).map p ≫
        ((dmEtaleDerivedTriangleComparison f g k a hY hX hZ).app K).hom ∧
      R'.i = R.i ≫ (dmEtaleDerivedTwoMorphism hX hZ a).hom.app K := by
  have e : (dmEtaleDerivedTriangleComparison f g k a hY hX hZ).app K =
      ((dmDerivedPullbackCompIso f g hX hY hZ).app K).symm ≪≫
        (dmEtaleDerivedTwoMorphism hX hZ a).app K := by
    apply Iso.ext
    obtain ⟨-, -, -, -, -, -, -, hc⟩ := dmEtaleDerivedPullbackCoherence.{0}.choose_spec.choose_spec
    rw [dmEtaleDerivedTriangleComparison_eq,hc]
    rfl
  refine ⟨R.trans (Retract.ofIso ((dmEtaleDerivedTwoMorphism hX hZ a).app K)),?_,rfl⟩
  rw [e]
  change (_ ≫ R.r) ≫ R.i ≫ _ = _
  simp only [Iso.trans_inv,Iso.trans_hom,Iso.symm_inv,Iso.symm_hom,Category.assoc]
  exact congrArg (fun q => _ ≫ q) ((Category.assoc _ _ _).symm.trans
    ((congrArg (fun q => q ≫ _) hR).trans (by simp only [Category.assoc]; rfl)))

/-- The map from a pulled back complex to the cotangent complex is unchanged when the map of
stacks is replaced along a two-cell. -/
theorem bigJFixed_descent_along {X Z : StackInGroupoids.{0}} {S : Scheme.{0}}
    (hX : IsDeligneMumford X) (hZ : IsDeligneMumford Z) (hS : IsAlgebraicStack (schemeStack S))
    {x : St X ⟶ St (schemeStack S)} {z : St Z ⟶ St (schemeStack S)} {h k : St Z ⟶ St X} (a : h ≅ k)
    (A : RelativeDmCotangentPresentation x) (C : RelativeDmCotangentPresentation z)
    (t : h ≫ x ≅ z ≫ 𝟙 _) (t' : k ≫ x ≅ z ≫ 𝟙 _) {N : D[X]} (φ : N ⟶ A.cotangentObject hX hS) :
    (dmStackDerivedPullback h hX hZ).map φ ≫
        (RelativeDmCotangentDescent hX hZ hS hS x z h (𝟙 _) t A C).val =
      (dmEtaleDerivedTwoMorphism hX hZ a).hom.app N ≫ (dmStackDerivedPullback k hX hZ).map φ ≫
        (RelativeDmCotangentDescent hX hZ hS hS x z k (𝟙 _) t' A C).val := by
  rw [relativeDmCotangentDescent_val_transport hX hZ hS hS a (Iso.refl _)
    (Iso.ext (schemeStack_twoCell_eq _ _ _ _ _)) (e₁ := t),← NatTrans.naturality_assoc,
    Iso.hom_inv_id_app_assoc]

end HodgeAtoms.Stack
