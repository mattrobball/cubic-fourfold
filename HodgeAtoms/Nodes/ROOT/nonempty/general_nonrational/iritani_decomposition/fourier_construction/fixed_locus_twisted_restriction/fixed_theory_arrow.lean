module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmDerivedPullbackIdentityIso
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.RelativePerfectObstructionTheory
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_retract
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixed_theory_vertex
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.bfExtensionCriterionAffineLocalHomology.descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.scheme_stack_two_cell
import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.descent_is_iso

public section
open CategoryTheory CategoryTheory.Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
local notation "St" => StackInGroupoids.toSchPseudofunctor

/-- A cotangent comparison over a scheme followed by the comparison of two presentations of
two isomorphic structure maps of the target is the cotangent comparison to the second
presentation. -/
theorem bigJFixed_descent_change {X Y : StackInGroupoids.{0}} {S : Scheme.{0}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hS : IsAlgebraicStack (schemeStack S))
    {x : St X ⟶ St (schemeStack S)} {y y' : St Y ⟶ St (schemeStack S)} (τ : St Y ⟶ St X)
    (A : RelativeDmCotangentPresentation x) (C : RelativeDmCotangentPresentation y)
    (D : RelativeDmCotangentPresentation y')
    (w : τ ≫ x ≅ y ≫ 𝟙 _) (wq : 𝟙 _ ≫ y ≅ y' ≫ 𝟙 _) (w' : τ ≫ x ≅ y' ≫ 𝟙 _) :
    (RelativeDmCotangentDescent hX hY hS hS x y τ (𝟙 _) w A C).val ≫
      (dmDerivedPullbackIdentityIso Y hY).inv.app (C.cotangentObject hY hS) ≫
      (RelativeDmCotangentDescent hY hY hS hS y y' (𝟙 _) (𝟙 _) wq C D).val =
    (RelativeDmCotangentDescent hX hY hS hS x y' τ (𝟙 _) w' A D).val := by
  refine (relativeDmCotangentDescent_comp_rightId hX hY hS hS hS).trans ?_
  exact (relativeDmCotangentDescent_val_transport hX hY hS hS (Bicategory.leftUnitor τ)
    (Bicategory.leftUnitor (𝟙 _)) (Iso.ext (schemeStack_twoCell_eq _ _ _ _ _))).symm

/-- **The fixed absolute comparison is an obstruction theory.** Let `τ` be a map of
Deligne-Mumford stacks from `Y` to `X` over a scheme, `r'` a map from a complex `N₀` on `X`
to the cotangent object of a presentation of `X`, and `d` an operator on the pullback of
`N₀`. Let `F` be a relative perfect obstruction theory of `Y` whose complex is the summand of a
character retract `R` of the pullback of `N₀` for `d`, and whose map is the inclusion of `R`
followed by the pullback of `r'` and the cotangent comparison along `τ` to the presentation
of `F`. Then for every character retract `J` of the pullback of `N₀` for `d` and every
presentation `H` of a structure map of `Y` isomorphic to that of `F`, the summand of `J` is
isomorphic to the complex of `F`, and the inclusion of `J` followed by the pullback of `r'`
and the cotangent comparison along `τ` to `H` is an isomorphism on cohomology in degree `0`
and an epimorphism on cohomology in degree `-1`. -/
theorem bigJFixed_fixed_theory_arrow {X Y : StackInGroupoids.{0}} {S : Scheme.{0}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hS : IsAlgebraicStack (schemeStack S))
    {z : St X ⟶ St (schemeStack S)} {p y : St Y ⟶ St (schemeStack S)} (τ : St Y ⟶ St X)
    (J₀ : RelativeDmCotangentPresentation z) (F : RelativePerfectObstructionTheory p hY hS)
    (H : RelativeDmCotangentPresentation y)
    {N₀ : DerivedCategory (DifferentialStackModules X)} (r' : N₀ ⟶ J₀.cotangentObject hX hS)
    {A : DerivedCategory (DifferentialStackModules Y)}
    {d : (dmStackDerivedPullback τ hX hY).obj N₀ ⟶ (dmStackDerivedPullback τ hX hY).obj N₀}
    {J : Retract A ((dmStackDerivedPullback τ hX hY).obj N₀)}
    {R : Retract (DerivedCategory.Q.obj F.resolution) ((dmStackDerivedPullback τ hX hY).obj N₀)}
    (hJ : bigJFixed_spectral_retract d J) (hR : bigJFixed_spectral_retract d R)
    (wF : τ ≫ z ≅ p ≫ 𝟙 _) (wH : τ ≫ z ≅ y ≫ 𝟙 _)
    (hF : F.morphism = R.i ≫ (dmStackDerivedPullback τ hX hY).map r' ≫
      (RelativeDmCotangentDescent hX hY hS hS z p τ (𝟙 _) wF J₀ F.presentation).val) :
    ∃ eA : A ≅ DerivedCategory.Q.obj F.resolution, eA.hom = J.i ≫ R.r ∧
      IsIso ((DerivedCategory.homologyFunctor _ 0).map
        (J.i ≫ (dmStackDerivedPullback τ hX hY).map r' ≫
          (RelativeDmCotangentDescent hX hY hS hS z y τ (𝟙 _) wH J₀ H).val)) ∧
      Epi ((DerivedCategory.homologyFunctor _ (-1)).map
        (J.i ≫ (dmStackDerivedPullback τ hX hY).map r' ≫
          (RelativeDmCotangentDescent hX hY hS hS z y τ (𝟙 _) wH J₀ H).val)) := by
  let wq : 𝟙 _ ≫ p ≅ y ≫ 𝟙 _ := λ_ p ≪≫ (ρ_ p).symm ≪≫ wF.symm ≪≫ wH
  have hd : IsIso (RelativeDmCotangentDescent hY hY hS hS p y (𝟙 _) (𝟙 _) wq F.presentation H).val :=
    isIso_relativeDmCotangentDescent_of_equiv hY hY hS hS p y (𝟙 (St Y))
      (StackInGroupoids.Hom.isFiberwiseEquiv_id Y) (𝟙 (St (schemeStack S)))
      (StackInGroupoids.Hom.isFiberwiseEquiv_id (schemeStack S)) wq F.presentation H
  have hκ : IsIso ((dmDerivedPullbackIdentityIso Y hY).inv.app
      (F.presentation.cotangentObject hY hS) ≫
      (RelativeDmCotangentDescent hY hY hS hS p y (𝟙 _) (𝟙 _) wq F.presentation H).val) :=
    inferInstance
  have hch := bigJFixed_descent_change hX hY hS τ J₀ F.presentation H wF wq wH
  have hκF : F.morphism ≫ (asIso ((dmDerivedPullbackIdentityIso Y hY).inv.app
      (F.presentation.cotangentObject hY hS) ≫
      (RelativeDmCotangentDescent hY hY hS hS p y (𝟙 _) (𝟙 _) wq F.presentation H).val)).hom =
      R.i ≫ (dmStackDerivedPullback τ hX hY).map r' ≫
        (RelativeDmCotangentDescent hX hY hS hS z y τ (𝟙 _) wH J₀ H).val := by
    rw [asIso_hom, hF, Category.assoc, Category.assoc, hch]
  obtain ⟨eA, he, -, h₀, h₁⟩ := bigJFixed_fixed_theory_vertex F hJ hR _ _ hκF
  exact ⟨eA, he, h₀, h₁⟩

end HodgeAtoms.Stack
