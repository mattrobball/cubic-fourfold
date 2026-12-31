module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.Pullback
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.HasRanks
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.base_change
import HodgeAtoms.Nodes.Concepts.relative_obstruction_flat_pullback
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.trivial_truncated.pasted_arrow
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.scheme_stack_two_cell
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_public.ofSmoothAtlas

/-!
# A common pullback of two pullbacks of one obstruction theory
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

/-- Two theories pulled back from one theory over a scheme have a common pullback on every stack
which is flat Cartesian over both of them and on which the two maps to the original stack agree. -/
theorem exists_commonPullback_of_pullbacks {S : Scheme.{u}}
    {X X₁ X₂ Z B₁ B₂ D : StackInGroupoids.{u}}
    {f : StackInGroupoids.Hom X (schemeStack S)}
    {f₁ : StackInGroupoids.Hom X₁ B₁} {f₂ : StackInGroupoids.Hom X₂ B₂}
    (t : StackInGroupoids.Hom Z D)
    {hX : IsDeligneMumford X} {hX₁ : IsDeligneMumford X₁} {hX₂ : IsDeligneMumford X₂}
    (hZ : IsDeligneMumford Z) {hS : IsAlgebraicStack (schemeStack S)}
    {hB₁ : IsAlgebraicStack B₁} {hB₂ : IsAlgebraicStack B₂} (hD : IsAlgebraicStack D)
    (E : RelativePerfectObstructionTheory f hX hS)
    (E₁ : RelativePerfectObstructionTheory f₁ hX₁ hB₁)
    (E₂ : RelativePerfectObstructionTheory f₂ hX₂ hB₂)
    {g₁ : StackInGroupoids.Hom X₁ X} {h₁ : StackInGroupoids.Hom B₁ (schemeStack S)}
    {e₁ : (g₁ ≫ f : X₁.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor) ≅ f₁ ≫ h₁}
    (b₁ : E.Pullback E₁ g₁ h₁ e₁)
    {g₂ : StackInGroupoids.Hom X₂ X} {h₂ : StackInGroupoids.Hom B₂ (schemeStack S)}
    {e₂ : (g₂ ≫ f : X₂.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor) ≅ f₂ ≫ h₂}
    (b₂ : E.Pullback E₂ g₂ h₂ e₂)
    (k₁ : StackInGroupoids.Hom Z X₁) (l₁ : StackInGroupoids.Hom D B₁)
    (d₁ : (k₁ ≫ f₁ : Z.toSchPseudofunctor ⟶ B₁.toSchPseudofunctor) ≅ t ≫ l₁)
    (k₂ : StackInGroupoids.Hom Z X₂) (l₂ : StackInGroupoids.Hom D B₂)
    (d₂ : (k₂ ≫ f₂ : Z.toSchPseudofunctor ⟶ B₂.toSchPseudofunctor) ≅ t ≫ l₂)
    (θ : @Iso (Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (k₁.vcomp g₁) (k₂.vcomp g₂))
    (β : @Iso (D.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (l₁.vcomp h₁) (l₂.vcomp h₂))
    (sq₁ : TwoCartesianSquare f₁ l₁) (apex₁ : sq₁.apex = Z.toSchPseudofunctor)
    (fst₁ : HEq sq₁.fst k₁) (snd₁ : HEq sq₁.snd t) (comm₁ : HEq sq₁.comm d₁)
    (flat₁ : IsRepresentableWith (HoldsViaSome @Flat) l₁)
    (sq₂ : TwoCartesianSquare f₂ l₂) (apex₂ : sq₂.apex = Z.toSchPseudofunctor)
    (fst₂ : HEq sq₂.fst k₂) (snd₂ : HEq sq₂.snd t) (comm₂ : HEq sq₂.comm d₂)
    (flat₂ : IsRepresentableWith (HoldsViaSome @Flat) l₂) :
    ∃ G : RelativePerfectObstructionTheory t hZ hD,
      Nonempty (E₁.Pullback G k₁ l₁ d₁) ∧ Nonempty (E₂.Pullback G k₂ l₂ d₂) ∧
      ∀ s₁ s₀ : ℕ, E₁.HasRanks s₁ s₀ → G.HasRanks s₁ s₀ := by
  obtain ⟨G, b, -, hr, -⟩ := E₁.exists_presentedPullback (hX' := hZ) (hB' := hD) k₁ l₁ d₁
    sq₁ apex₁ fst₁ snd₁ comm₁ flat₁
    (RelativeDmCotangentPresentation.ofSmoothAtlas hZ hD (Classical.choice hD.nonempty_smoothAtlas))
  let e' : ((k₁.vcomp g₁) ≫ f : Z.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor) ≅
      t ≫ (l₂.vcomp h₂) :=
    (Bicategory.associator (B := SchPseudofunctor.{u}) k₁ g₁ f ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) k₁ e₁ ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{u}) k₁ f₁ h₁).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) d₁ h₁ ≪≫
      Bicategory.associator (B := SchPseudofunctor.{u}) t l₁ h₁) ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) t β
  have H₁ := pulledBackArrow_comp t hZ hD E E₁ b₁ k₁ l₁ d₁ (k₁.vcomp g₁) (l₂.vcomp h₂) e'
    (Iso.refl _) β (Iso.ext (schemeStack_twoCell_eq _ _ _ _ _)) G.presentation
  have H₂ := pulledBackArrow_comp t hZ hD E E₂ b₂ k₂ l₂ d₂ (k₁.vcomp g₁) (l₂.vcomp h₂) e'
    θ (Iso.refl _) (Iso.ext (schemeStack_twoCell_eq _ _ _ _ _)) G.presentation
  let M₁ := pulledBackMarking k₁ g₁ (k₁.vcomp g₁) hX hX₁ hZ (Iso.refl _) b₁.comparison.symm
  let M₂ := pulledBackMarking k₂ g₂ (k₁.vcomp g₁) hX hX₂ hZ θ b₂.comparison.symm
  have H : (M₂ ≪≫ M₁.symm ≪≫ b.comparison).hom ≫ G.morphism =
      (dmStackDerivedPullback k₂ hX₂ hZ).map E₂.morphism ≫
        (RelativeDmCotangentDescent hX₂ hZ hB₂ hD f₂ t k₂ l₂ d₂ E₂.presentation
          G.presentation).val := by
    rw [H₂]
    simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
    rw [b.commutes, H₁, Iso.inv_hom_id_assoc]
  exact ⟨G, ⟨b⟩, E₂.nonempty_pullback_of_flat G k₂ l₂ d₂ sq₂ apex₂ fst₂ snd₂ comm₂ flat₂
    ⟨M₂ ≪≫ M₁.symm ≪≫ b.comparison, H⟩, hr⟩

end HodgeAtoms
