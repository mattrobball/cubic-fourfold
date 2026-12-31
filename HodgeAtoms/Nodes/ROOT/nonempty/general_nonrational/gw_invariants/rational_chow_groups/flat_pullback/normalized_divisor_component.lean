module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.divisorial_order
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_component
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.stack_function_field_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.normalized_divisor_component_image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.normalized_divisor_component_horizontal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.normalized_divisor_component_vertical

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The local divisor calculation for one reduced inverse-image component. -/
@[blueprint "flat_pullback_normalized_divisor_component"]
theorem flat_pullback_normalized_divisor_component
    (K : Type u) [Field K] {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (f : StackOver.Hom X Y) (hf : IsFlatMorphismDMStacks f.left)
    (n : ℕ) (hn : IsPureRelativeDimensionDMStacks f.left n)
    (k : ℤ) (hk : 0 ≤ k) (W : IntegralClosedSubstack Y)
    (hW : W.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (ν : normalizationDatum Y W) (r : (substackFunctionField Y W)ˣ)
    (Z : IntegralClosedSubstack X)
    (hZ : IsInverseImageComponent f W Z)
    (N : normalizationDatum X Z)
    (hd : Z.dimension = if 0 ≤ k + (n : ℤ) + 1 then ((k + (n : ℤ) + 1).toNat : WithBot ℕ∞) else ⊥)
    (g : StackOver.Hom N.source (ν.sourceWhole.W.toStackOver ν.source))
    (hg : Nonempty
      ((g.left ≫ (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left ≫ ν.nu.left ≫ (ClosedSubstack.inclusionOver Y W.W).left :
          N.source.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor) ≅
        N.nu.left ≫ (ClosedSubstack.inclusionOver X Z.W).left ≫ f.left))
    (ψ : substackFunctionField ν.source ν.sourceWhole →+*
      substackFunctionField N.source N.sourceWhole)
    (hψ : StackFunctionFieldPullback ν.source N.source ν.sourceWhole N.sourceWhole g ψ) :
    let φ : substackFunctionField Y W →+* substackFunctionField X Z :=
      (N.fieldIso.symm.toRingHom.comp ψ).comp ν.fieldIso.toRingHom
    ∃ (s : (substackFunctionField X Z)ˣ), s = Units.map φ.toMonoidHom r ∧
      ∀ (E : IntegralClosedSubstack N.source)
        (hE : E.dimension = if 0 ≤ k + (n : ℤ) then ((k + (n : ℤ)).toNat : WithBot ℕ∞) else ⊥),
        (∀ (u : (substackFunctionField Y W)ˣ),
          divisorialOrder K X Z (k + (n : ℤ)) hd N E hE
            (Additive.ofMul (Units.map φ.toMonoidHom u)) = 0)
        ∨ ∃ (D : IntegralClosedSubstack ν.source)
            (hD : D.dimension = if 0 ≤ k then (k.toNat : WithBot ℕ∞) else ⊥)
            (e : ℕ), e ≠ 0 ∧
            (∀ (u : (substackFunctionField Y W)ˣ),
              divisorialOrder K X Z (k + (n : ℤ)) hd N E hE
                (Additive.ofMul (Units.map φ.toMonoidHom u)) =
                (e : ℤ) * divisorialOrder K Y W k hW ν D hD (Additive.ofMul u)) ∧
            divisorialOrder K X Z (k + (n : ℤ)) hd N E hE (Additive.ofMul s) =
              (e : ℤ) * divisorialOrder K Y W k hW ν D hD (Additive.ofMul r) := by
  classical
  refine ⟨Units.map
    (((N.fieldIso.symm.toRingHom.comp ψ).comp ν.fieldIso.toRingHom).toMonoidHom) r, rfl,
    fun E hE => ?_⟩
  rcases flat_pullback_normalized_divisor_component_image K hX hY f hf n hn k hk W hW ν Z hZ N hd
      g hg E hE with hHoriz | ⟨D, hD, hcont, hmin⟩
  · exact Or.inl (flat_pullback_normalized_divisor_component_horizontal K hX hY f hf n hn k hk
      W hW ν Z hZ N hd g hg ψ hψ E hE hHoriz)
  · obtain ⟨e, he, hscale⟩ :=
      flat_pullback_normalized_divisor_component_vertical K hX hY f hf n hn k hk W hW ν Z hZ N hd
        g hg ψ hψ E hE D hD hcont hmin
    exact Or.inr ⟨D, hD, e, he, hscale, hscale r⟩

end HodgeAtoms.Stack
