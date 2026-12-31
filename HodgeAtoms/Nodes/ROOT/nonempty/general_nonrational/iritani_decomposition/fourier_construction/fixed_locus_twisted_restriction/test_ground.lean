module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_square.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.cotangent_descent_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.dm_pullback_laws
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.test_boundary_pull
import HodgeAtoms.Nodes.def.chow.virtual_localization.coherent_fixed_conormal_existence.two_fibre_action_squares
public section
namespace HodgeAtoms.Stack
open AlgebraicGeometry CategoryTheory Limits Pretriangulated DerivedCategory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
attribute [local instance] smallEtaleHasDerivedCategory
local notation "St" X:arg => StackInGroupoids.toSchPseudofunctor X

open Bicategory

/-- Restrict the relative and ground comparisons using one projection isomorphism. -/
theorem bigJFixed_test_ground {Q W A D : StackInGroupoids.{0}}
    (hQ : IsDeligneMumford Q) (hW : IsDeligneMumford W)
    (hA : IsAlgebraicStack A) (hD : IsAlgebraicStack D)
    (x : St W ⟶ St Q) (δ : St Q ⟶ St W) (u : St D ⟶ St A)
    (p : St Q ⟶ St A) (m : St W ⟶ St D) (k : St Q ⟶ St D)
    (a : x ≫ p ≅ m ≫ u) (c : δ ≫ m ≅ k ≫ 𝟙 _) (e : 𝟙 _ ≫ p ≅ k ≫ u)
    (θ : δ ≫ x ≅ 𝟙 _ ≫ 𝟙 _) (β : 𝟙 _ ≫ u ≅ u ≫ 𝟙 _)
    (hc : whiskerRightIso θ p ≪≫ (α_ (𝟙 (St Q)) (𝟙 (St Q)) p ≪≫
        whiskerLeftIso (𝟙 (St Q)) (λ_ p ≪≫ (ρ_ p).symm) ≪≫
        (α_ (𝟙 (St Q)) p (𝟙 (St A))).symm ≪≫ whiskerRightIso e (𝟙 (St A)) ≪≫
        α_ k u (𝟙 (St A))) =
      (α_ δ x p ≪≫ whiskerLeftIso δ a ≪≫ (α_ δ m u).symm ≪≫
        whiskerRightIso c u ≪≫ α_ k (𝟙 (St D)) u) ≪≫ whiskerLeftIso k β)
    (P : RelativeDmCotangentPresentation p) (R : RelativeDmCotangentPresentation m)
    (L : RelativeDmCotangentPresentation k)
    {S : Scheme.{0}} (hS : IsAlgebraicStack (schemeStack S))
    {p₀ : St Q ⟶ St (schemeStack S)} {m₀ : St W ⟶ St (schemeStack S)}
    {k₀ : St Q ⟶ St (schemeStack S)}
    (a₀ : x ≫ p₀ ≅ m₀ ≫ 𝟙 _) (c₀ : δ ≫ m₀ ≅ k₀ ≫ 𝟙 _) (e₀ : 𝟙 _ ≫ p₀ ≅ k₀ ≫ 𝟙 _)
    (P₀ : RelativeDmCotangentPresentation p₀) (R₀ : RelativeDmCotangentPresentation m₀)
    (L₀ : RelativeDmCotangentPresentation k₀) :
    let F := dmStackDerivedPullback x hQ hW
    let H := dmStackDerivedPullback δ hW hQ
    ∃ i : F ⋙ H ≅ 𝟭 _,
      H.map (RelativeDmCotangentDescent hQ hW hA hD p m x u a P R).val ≫
        (RelativeDmCotangentDescent hW hQ hD hD m k δ (𝟙 _) c R L).val =
      i.hom.app (P.cotangentObject hQ hA) ≫ bigJFixed_loop_map hQ hA hD u e P L ∧
      H.map (RelativeDmCotangentDescent hQ hW hS hS p₀ m₀ x (𝟙 _) a₀ P₀ R₀).val ≫
        (RelativeDmCotangentDescent hW hQ hS hS m₀ k₀ δ (𝟙 _) c₀ R₀ L₀).val =
      i.hom.app (P₀.cotangentObject hQ hS) ≫ bigJFixed_loop_map hQ hS hS (𝟙 _) e₀ P₀ L₀ := by
  intro F H
  obtain ⟨i,hi⟩ := bigJFixed_test_boundary_pull hQ hW x δ θ
  refine ⟨i,hi hA hD u p m k a c e β hc P R L,hi hS hS _ _ _ _ a₀ c₀ e₀ (Iso.refl _) ?_ P₀ R₀ L₀⟩
  apply Iso.ext
  apply Pseudofunctor.StrongTrans.homCategory.ext
  intro T
  apply Cat.Hom₂.ext
  apply NatTrans.ext
  funext y
  exact HodgeAtoms.schemeStack_hom_subsingleton (S := S) T _ _

end HodgeAtoms.Stack
