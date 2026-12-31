module

public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public import HodgeAtoms.Nodes.Concepts.relative_dm_cotangent_change_base_map
public import HodgeAtoms.Nodes.Concepts.stack_cotangent_transitivity_for_composite
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory
public import HodgeAtoms.Nodes.Concepts.relative_obstruction_base_change_compatibility
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_over
public import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.absolute_theory_iso_aux
public import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.change_base_map_square
public import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.descent_is_iso

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "St" => StackInGroupoids.toSchPseudofunctor

/-- P3: the absolute theories correspond when the relative ones do. -/
theorem exists_stableMapAbsoluteObstructionTheory_flat_iso
    {B : Scheme.{0}} {X C : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X) (hC : IsAlgebraicStack C) (hB : IsAlgebraicStack (schemeStack B))
    (f : StackInGroupoids.Hom X (schemeStack B)) (g₁ g₂ : StackInGroupoids.Hom X C)
    (h : StackInGroupoids.Hom C (schemeStack B)) (hSm : IsSmoothOver ⟨C, h⟩)
    (hf₁ : f = g₁.vcomp h) (hf₂ : f = g₂.vcomp h)
    (τ : StackInGroupoids.Hom X X) (hτ : τ.IsFiberwiseEquiv)
    (i : StackInGroupoids.Hom C C) (hiE : i.IsFiberwiseEquiv)
    (hi : (i ≫ h : St C ⟶ St (schemeStack B)) ≅ h)
    (e : (τ ≫ g₁ : St X ⟶ St C) ≅ g₂ ≫ i)
    (t : (τ ≫ f : St X ⟶ St (schemeStack B)) ≅ f ≫ 𝟙 (St (schemeStack B)))
    (R₁ : RelativePerfectObstructionTheory g₁ hX hC)
    (R₂ : RelativePerfectObstructionTheory g₂ hX hC)
    (compat : R₁.IsBaseChangeCompatible R₂ τ i e)
    (P₁ P₂ : RelativeDmCotangentPresentation f)
    (T₁ : StackCotangentTransitivityForComposite g₁ h hX hC hB R₁.presentation (hf₁ ▸ P₁))
    (T₂ : StackCotangentTransitivityForComposite g₂ h hX hC hB R₂.presentation (hf₂ ▸ P₂))
    (A₁ : StableMapAbsoluteObstructionTheory g₁ h f hf₁ hX hC hB R₁ P₁ T₁)
    (A₂ : StableMapAbsoluteObstructionTheory g₂ h f hf₂ hX hC hB R₂ P₂ T₂)
    (hamp₁ : ∀ k : ℤ, k ≠ 0 → k ≠ -1 → IsZero ((DerivedCategory.homologyFunctor _ k).obj
      ((dmStackDerivedPullback τ hX hX).obj A₁.homotopyFiber.fiber)))
    (hamp₂ : ∀ k : ℤ, k ≠ 0 → k ≠ -1 →
      IsZero ((DerivedCategory.homologyFunctor _ k).obj A₂.homotopyFiber.fiber))
    (d₁ : (hf₁ ▸ P₁ : RelativeDmCotangentPresentation (g₁.vcomp h)).cotangentObject hX hB =
      P₁.cotangentObject hX hB)
    (d₂ : (hf₂ ▸ P₂ : RelativeDmCotangentPresentation (g₂.vcomp h)).cotangentObject hX hB =
      P₂.cotangentObject hX hB) :
    ∃ θ : (dmStackDerivedPullback τ hX hX).obj A₁.homotopyFiber.fiber ≅ A₂.homotopyFiber.fiber,
      θ.hom ≫ A₂.morphism ≫ eqToHom d₂ =
        (dmStackDerivedPullback τ hX hX).map (A₁.morphism ≫ eqToHom d₁) ≫
          (RelativeDmCotangentDescent hX hX hB hB f f τ (𝟙 (St (schemeStack B))) t P₁ P₂).val := by
  exact exists_stableMapAbsoluteObstructionTheory_flat_iso_aux
    hX hC hB f g₁ g₂ h hSm hf₁ hf₂ τ hτ i hiE hi e t R₁ R₂ compat P₁ P₂ T₁ T₂ A₁ A₂
    hamp₁ hamp₂ d₁ d₂ relativeDmCotangentChangeBaseMap_flat_square
    (chartComparison_transport hX hC hB h hf₁ R₁ P₁ T₁ d₁)
    (chartComparison_transport hX hC hB h hf₂ R₂ P₂ T₂ d₂)
    (isIso_relativeDmCotangentDescent_of_equiv hX hX hC hC g₁ g₂ τ hτ i hiE e
      R₁.presentation R₂.presentation)
    (isIso_relativeDmCotangentDescent_of_equiv hX hX hB hB f f τ hτ (𝟙 (St (schemeStack B)))
      (StackInGroupoids.Hom.isFiberwiseEquiv_id (schemeStack B)) t P₁ P₂)

end HodgeAtoms.Stack
