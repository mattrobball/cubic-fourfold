module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.dimension_over_field
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.cycle_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_pushforward_proper
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.divisorial_order
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.substack_function_field_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change_public.twoFibreProductFst
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_components_finite
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_length_exists
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_principal_divisor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.fiber_cycle_cartier_equality_length_principal_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.fiber_cycle_cartier_equality_length_principal_grouping
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_length_unique

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Principal-divisor length step for
`flat_pullback_normalized_divisor_fiber_cycle_cartier_equality_length`: at a reduced
inverse-image component `T` of `D` along the first projection, the order of a rational
function `u` along `D` times the generic length along `T` equals the `m_Z`-weighted sum
of the coefficients at `T` of the proper pushforwards along `h_Z` of the principal
divisors of the pulled-back functions on the normalizations of the components `Z`. -/
@[blueprint "flat_pullback_normalized_divisor_fiber_cycle_cartier_equality_length_principal"]
theorem flat_pullback_normalized_divisor_fiber_cycle_cartier_equality_length_principal
    (K : Type u) [Field K] {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (f : StackOver.Hom X Y) (hf : IsFlatMorphismDMStacks f.left)
    (n : ℕ) (hn : IsPureRelativeDimensionDMStacks f.left n)
    (k : ℤ) (hk : 0 ≤ k) (W : IntegralClosedSubstack Y)
    (hW : W.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (ν : normalizationDatum Y W) :
    let C := {Z : IntegralClosedSubstack X // IsInverseImageComponent f W Z}
    letI : Finite C := inverse_image_components_finite hX hY f hf W
    letI : Fintype C := Fintype.ofFinite C
    let IW := {D : IntegralClosedSubstack ν.source //
      D.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k}
    ∀ (N : ∀ Z : C, normalizationDatum X Z.1)
      (m : C → ℚ)
      (hd : ∀ Z : C, Z.1.dimension =
        if 0 ≤ k + (n : ℤ) + 1 then ((k + (n : ℤ) + 1).toNat : WithBot ℕ∞) else ⊥)
      (hlen : ∀ Z, HasFlatPullbackLength f W Z.1 (m Z))
      (φ : ∀ Z : C, substackFunctionField Y W →+* substackFunctionField X Z.1)
      (img : ∀ Z : C,
        {E : IntegralClosedSubstack (N Z).source //
          E.dimension = WithBot.some (Int.toNat (k + (n : ℤ)) : ℕ∞) ∧ 0 ≤ k + (n : ℤ)} →
        Option IW)
      (ram : ∀ Z : C,
        {E : IntegralClosedSubstack (N Z).source //
          E.dimension = WithBot.some (Int.toNat (k + (n : ℤ)) : ℕ∞) ∧ 0 ≤ k + (n : ℤ)} →
        ℕ)
      (hPull : ∀ Z : C,
        ∃ fZ : StackOver.Hom (Z.1.W.toStackOver X) (W.W.toStackOver Y),
          Nonempty (Pseudofunctor.StrongTrans.Modification
            (fZ.left.vcomp (ClosedSubstack.inclusionOver Y W.W).left)
            ((ClosedSubstack.inclusionOver X Z.1.W).left.vcomp f.left)) ∧
          SubstackFunctionFieldPullback Y X W Z.1 fZ (φ Z))
      (hVal : ∀ (Z : C)
        (E : {E : IntegralClosedSubstack (N Z).source //
          E.dimension = WithBot.some (Int.toNat (k + (n : ℤ)) : ℕ∞) ∧ 0 ≤ k + (n : ℤ)}),
        (img Z E = none →
          ∀ u : (substackFunctionField Y W)ˣ,
            divisorialOrder K X Z.1 (k + (n : ℤ)) (hd Z) (N Z) E.1
              (by simpa [E.2.2] using E.2.1)
              (Additive.ofMul (Units.map (φ Z).toMonoidHom u)) = 0) ∧
        (∀ D : IW, img Z E = some D →
          ram Z E ≠ 0 ∧
          ∀ u : (substackFunctionField Y W)ˣ,
            divisorialOrder K X Z.1 (k + (n : ℤ)) (hd Z) (N Z) E.1
              (by simpa [E.2.2] using E.2.1)
              (Additive.ofMul (Units.map (φ Z).toMonoidHom u)) =
            (ram Z E : ℤ) *
              divisorialOrder K Y W k hW ν D.1
                (by simpa [D.2.2] using D.2.1) (Additive.ofMul u)))
      (D : IW)
      (hFin : ∀ Z : C,
        Finite {E : {E : IntegralClosedSubstack (N Z).source //
          E.dimension = WithBot.some (Int.toNat (k + (n : ℤ)) : ℕ∞) ∧ 0 ≤ k + (n : ℤ)} //
          img Z E = some D})
      (hQ : IsDeligneMumford
          (StackOver.twoFibreProduct
            (show ν.source.toOver ⟶ Y.toOver from ν.nu ≫ ClosedSubstack.inclusionOver Y W.W)
            f).X ∧
        dmFiniteTypeProperStacks.IsSeparatedStack
          (StackOver.twoFibreProduct
            (show ν.source.toOver ⟶ Y.toOver from ν.nu ≫ ClosedSubstack.inclusionOver Y W.W)
            f) ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack
          (StackOver.twoFibreProduct
            (show ν.source.toOver ⟶ Y.toOver from ν.nu ≫ ClosedSubstack.inclusionOver Y W.W)
            f))
      (hf' : IsFlatMorphismDMStacks
        (StackOver.twoFibreProductFst
          (show ν.source.toOver ⟶ Y.toOver from ν.nu ≫ ClosedSubstack.inclusionOver Y W.W)
          f).left)
      (hn' : IsPureRelativeDimensionDMStacks
        (StackOver.twoFibreProductFst
          (show ν.source.toOver ⟶ Y.toOver from ν.nu ≫ ClosedSubstack.inclusionOver Y W.W)
          f).left n)
      (hZ : ∀ Z : C, StackOver.Hom (N Z).source
          (StackOver.twoFibreProduct
            (show ν.source.toOver ⟶ Y.toOver from ν.nu ≫ ClosedSubstack.inclusionOver Y W.W)
            f))
        (hhZ : ∀ Z : C, IsProperMorphismDMStacks
          ⟨(N Z).sourceWhole.isDeligneMumford, (N Z).sourceWhole.isSeparated,
            (N Z).sourceWhole.isFiniteType⟩ hQ (hZ Z))
        (hcompat : ∀ Z : C, Nonempty
          (((show (N Z).source.X.toSchPseudofunctor ⟶
              (StackOver.twoFibreProduct
                (show ν.source.toOver ⟶ Y.toOver from ν.nu ≫ ClosedSubstack.inclusionOver Y W.W)
                f).X.toSchPseudofunctor from (hZ Z).left) ≫
            (show (StackOver.twoFibreProduct
                (show ν.source.toOver ⟶ Y.toOver from ν.nu ≫ ClosedSubstack.inclusionOver Y W.W)
                f).X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from
              (StackOver.twoFibreProductSnd
                (show ν.source.toOver ⟶ Y.toOver from ν.nu ≫ ClosedSubstack.inclusionOver Y W.W)
                f).left)) ≅
            (((show (N Z).source.X.toSchPseudofunctor ⟶
                (Z.1.W.toStackOver X).X.toSchPseudofunctor from ((N Z).nu).left) ≫
              (show (Z.1.W.toStackOver X).X.toSchPseudofunctor ⟶
                X.X.toSchPseudofunctor from (ClosedSubstack.inclusionOver X Z.1.W).left)) ≫
              (𝟙 X.X.toSchPseudofunctor)))),
        ∀ (u : (substackFunctionField Y W)ˣ)
          (T : {T : IntegralClosedSubstack
              (StackOver.twoFibreProduct
                (show ν.source.toOver ⟶ Y.toOver from ν.nu ≫ ClosedSubstack.inclusionOver Y W.W)
                f) //
              T.dimension = WithBot.some (Int.toNat (k + (n : ℤ)) : ℕ∞) ∧ 0 ≤ k + (n : ℤ)}),
          ∀ (hT : IsInverseImageComponent
            (StackOver.twoFibreProductFst
              (show ν.source.toOver ⟶ Y.toOver from ν.nu ≫ ClosedSubstack.inclusionOver Y W.W)
              f) D.1 T.1),
            (divisorialOrder K Y W k hW ν D.1 (by simpa [D.2.2] using D.2.1)
                (Additive.ofMul u) : ℚ) *
              Classical.choose (inverse_image_length_exists hQ
                ⟨ν.sourceWhole.isDeligneMumford, ν.sourceWhole.isSeparated,
                  ν.sourceWhole.isFiniteType⟩
                (StackOver.twoFibreProductFst
                  (show ν.source.toOver ⟶ Y.toOver from ν.nu ≫ ClosedSubstack.inclusionOver Y W.W)
                  f) D.1 T.1 hT) =
            ∑ Z : C, m Z *
              (cyclePushforward
                ⟨(N Z).sourceWhole.isDeligneMumford, (N Z).sourceWhole.isSeparated,
                  (N Z).sourceWhole.isFiniteType⟩ hQ (hZ Z) (hhZ Z)
                (k + (n : ℤ))
                (principalDivisor K X (k + (n : ℤ)) Z.1 (hd Z) (N Z)
                  (Units.map (φ Z).toMonoidHom u))) T := by
  classical
  intro C IW N m hd hlen φ img ram hPull hVal D hFin hQ hf' hn' hZ hhZ hcompat u T hT
  obtain ⟨B, A, g, hgA, hng, hBint, hAnoeth, hBnoeth, rB, hrB, rA, hrA, hcomp, a,
    haT, hgaD, ρ, hord, hlenChart⟩ :=
    flat_pullback_normalized_divisor_fiber_cycle_cartier_equality_length_principal_chart
      K hX hY f hf n hn k hk W hW ν N m hd hlen φ img ram hPull hVal D hFin hQ hf' hn'
      hZ hhZ hcompat u T hT
  have hchoose : HasFlatPullbackLength
      (StackOver.twoFibreProductFst
        (show ν.source.toOver ⟶ Y.toOver from ν.nu ≫ ClosedSubstack.inclusionOver Y W.W)
        f) D.1 T.1
      (Classical.choose (inverse_image_length_exists hQ
        ⟨ν.sourceWhole.isDeligneMumford, ν.sourceWhole.isSeparated,
          ν.sourceWhole.isFiniteType⟩
        (StackOver.twoFibreProductFst
        (show ν.source.toOver ⟶ Y.toOver from ν.nu ≫ ClosedSubstack.inclusionOver Y W.W)
        f) D.1 T.1 hT)) :=
    Classical.choose_spec (inverse_image_length_exists hQ
      ⟨ν.sourceWhole.isDeligneMumford, ν.sourceWhole.isSeparated,
        ν.sourceWhole.isFiniteType⟩
      (StackOver.twoFibreProductFst
        (show ν.source.toOver ⟶ Y.toOver from ν.nu ≫ ClosedSubstack.inclusionOver Y W.W)
        f) D.1 T.1 hT)
  have hlenEq := inverse_image_length_unique
    (StackOver.twoFibreProductFst
        (show ν.source.toOver ⟶ Y.toOver from ν.nu ≫ ClosedSubstack.inclusionOver Y W.W)
        f) D.1 T.1 hchoose hlenChart
  rw [hlenEq]
  exact flat_pullback_normalized_divisor_fiber_cycle_cartier_equality_length_principal_grouping
    K hX hY f hf n hn k hk W hW ν N m hd hlen φ img ram hPull hVal D hFin hQ hf' hn'
    hZ hhZ hcompat u T hT B A g hgA hng hBint hAnoeth hBnoeth rB hrB rA hrA hcomp a
    haT hgaD ρ hord hlenChart

end HodgeAtoms.Stack
