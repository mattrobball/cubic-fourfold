module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.divisorial_order
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_component
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.stack_function_field_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.normalized_divisor_local_orders_lift_psi_ff_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.normalized_divisor_local_orders_lift_psi_coarse_key

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Common dominant chart for the two normalization sources: pulling the three chart
equations (for `ν`, for `φ`, and for `N`) back to a common integral scheme gives the
equation for the composite field map `ψ`, with the two maps compatible over the coarse
spaces via the coarse morphism induced by `g`. This is the common-chart step of
`flat_pullback_normalized_divisor_local_orders_lift_psi`. -/
@[blueprint "flat_pullback_normalized_divisor_local_orders_lift_psi_common_chart"]
theorem flat_pullback_normalized_divisor_local_orders_lift_psi_common_chart
    (K : Type u) [Field K] {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (f : StackOver.Hom X Y) (hf : IsFlatMorphismDMStacks f.left)
    (n : ℕ) (hn : IsPureRelativeDimensionDMStacks f.left n)
    (k : ℤ) (hk : 0 ≤ k) (W : IntegralClosedSubstack Y)
    (hW : W.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (ν : normalizationDatum Y W)
    (Z : IntegralClosedSubstack X)
    (hZ : IsInverseImageComponent f W Z)
    (N : normalizationDatum X Z)
    (hd : Z.dimension = if 0 ≤ k + (n : ℤ) + 1 then ((k + (n : ℤ) + 1).toNat : WithBot ℕ∞) else ⊥)
    (φ : substackFunctionField Y W →+* substackFunctionField X Z)
    (hPull :
      let AW := selectedCoarseDenseAffineOpen Y W
      let AZ := selectedCoarseDenseAffineOpen X Z
      letI : AlgebraicGeometry.IsIntegral AW.2.2.1 := (selectedCoarseDenseAffineOpen_properties Y W).2.2
      letI : AlgebraicGeometry.IsIntegral AZ.2.2.1 := (selectedCoarseDenseAffineOpen_properties X Z).2.2
      ∃ (fZ : StackOver.Hom (Z.W.toStackOver X) (W.W.toStackOver Y))
        (c : AZ.1 ⟶ AW.1)
        (U : Scheme.{u}) (i : U ⟶ AZ.2.2.1) (j : U ⟶ AW.2.2.1),
        Nonempty (Pseudofunctor.StrongTrans.Modification
          (fZ.left.vcomp (ClosedSubstack.inclusionOver Y W.W).left)
          ((ClosedSubstack.inclusionOver X Z.W).left.vcomp f.left)) ∧
        Nonempty (Pseudofunctor.StrongTrans.Modification
          (AZ.2.1.left.vcomp (HodgeAtoms.Stack.ofPresheafHom c.left.hom))
          (fZ.left.vcomp AW.2.1.left)) ∧
        yoneda.map i ≫ AZ.2.2.2.1 ≫ c.left.hom = yoneda.map j ≫ AW.2.2.2.1 ∧
        IsOpenImmersion i ∧ DenseRange i ∧ AlgebraicGeometry.IsIntegral U ∧ IsDominant i ∧ IsDominant j ∧
        ∀ [AlgebraicGeometry.IsIntegral U] [IsDominant i] [IsDominant j] (x : substackFunctionField Y W),
          (AlgebraicGeometry.Scheme.Hom.functionFieldMap i) (φ x) =
            (AlgebraicGeometry.Scheme.Hom.functionFieldMap j) x)
    (g : StackOver.Hom N.source (ν.sourceWhole.W.toStackOver ν.source))
    (hg : Nonempty
      ((g.left ≫ (ClosedSubstack.inclusionOver ν.source ν.sourceWhole.W).left ≫ ν.nu.left ≫
          (ClosedSubstack.inclusionOver Y W.W).left :
          N.source.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor) ≅
        N.nu.left ≫ (ClosedSubstack.inclusionOver X Z.W).left ≫ f.left))
    (c : (selectedCoarseDenseAffineOpen N.source N.sourceWhole).1 ⟶
        (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).1)
    (hc : Nonempty (Pseudofunctor.StrongTrans.Modification
        ((selectedCoarseDenseAffineOpen N.source N.sourceWhole).2.1.left.vcomp
          (HodgeAtoms.Stack.ofPresheafHom c.left.hom))
        (((ClosedSubstack.inclusionOver N.source N.sourceWhole.W).left.vcomp g.left).vcomp
          (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.1.left))) :
    letI : AlgebraicGeometry.IsIntegral (selectedCoarseDenseAffineOpen N.source N.sourceWhole).2.2.1 :=
      (selectedCoarseDenseAffineOpen_properties N.source N.sourceWhole).2.2
    letI : AlgebraicGeometry.IsIntegral (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.1 :=
      (selectedCoarseDenseAffineOpen_properties ν.source ν.sourceWhole).2.2
    ∃ (Ω : Scheme.{u}) (_hΩ : AlgebraicGeometry.IsIntegral Ω)
        (α : Ω ⟶ (selectedCoarseDenseAffineOpen N.source N.sourceWhole).2.2.1)
        (β : Ω ⟶ (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.1)
        (_hα : IsDominant α) (_hβ : IsDominant β),
      yoneda.map α ≫ (selectedCoarseDenseAffineOpen N.source N.sourceWhole).2.2.2.1 ≫
          c.left.hom =
        yoneda.map β ≫ (selectedCoarseDenseAffineOpen ν.source ν.sourceWhole).2.2.2.1 ∧
      (∀ [AlgebraicGeometry.IsIntegral Ω] [IsDominant α] [IsDominant β]
        (x : substackFunctionField ν.source ν.sourceWhole),
        (AlgebraicGeometry.Scheme.Hom.functionFieldMap α)
            ((N.fieldIso.toRingHom.comp (φ.comp ν.fieldIso.symm.toRingHom)) x) =
          (AlgebraicGeometry.Scheme.Hom.functionFieldMap β) x) := by
  have hA := flat_pullback_normalized_divisor_local_orders_lift_psi_ff_chart K hX hY f hf n
    hn k hk W hW ν Z hZ N hd φ hPull
  exact flat_pullback_normalized_divisor_local_orders_lift_psi_coarse_key K hX hY f hf n hn
    k hk W hW ν Z hZ N hd φ hA g hg c hc

end HodgeAtoms.Stack
