module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.dimension_over_field
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.cycle_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_pushforward_proper
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.divisorial_order
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.substack_function_field_pullback
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.NumberTheory.NumberField.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.fiber_cycle_finite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.fiber_cycle_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.fiber_cycle_cartier
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.cycle_pushforward_of_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_identity_public.dmStackProperIdentity

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- For a single divisor `D` on the normalization of `W`, given the geometric function-field
pullbacks and valuation-pinned divisor classifications and ramification indices on the
normalizations of the reduced inverse-image components, the fiber over `D` on each component
is finite and the flat pullback of the pushed basis cycle `[D]` equals the weighted sum of
the pushed basis cycles `[E]` over the vertical divisors `E` lying over `D`. -/
@[blueprint "flat_pullback_normalized_divisor_fiber_cycle"]
theorem flat_pullback_normalized_divisor_fiber_cycle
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
      (D : IW),
      ∃ (hFin : ∀ Z : C,
        Finite {E : {E : IntegralClosedSubstack (N Z).source //
          E.dimension = WithBot.some (Int.toNat (k + (n : ℤ)) : ℕ∞) ∧ 0 ≤ k + (n : ℤ)} //
          img Z E = some D}),
        (flatPullbackCycleMap hX hY f hf n hn
          (flat_pullback_dimension_over_field K hX hY f hf n hn) k)
          (cyclePushforward
            ⟨ν.sourceWhole.isDeligneMumford, ν.sourceWhole.isSeparated,
              ν.sourceWhole.isFiniteType⟩ hY
            (show ν.source.toOver ⟶ Y.toOver from ν.nu ≫ ClosedSubstack.inclusionOver Y W.W)
            (normalization_pushforward_proper Y W ν)
            k (Finsupp.single D 1)) =
          ∑ Z : C, m Z •
            letI : Finite {E : {E : IntegralClosedSubstack (N Z).source //
              E.dimension = WithBot.some (Int.toNat (k + (n : ℤ)) : ℕ∞) ∧ 0 ≤ k + (n : ℤ)} //
              img Z E = some D} := hFin Z
            letI : Fintype {E : {E : IntegralClosedSubstack (N Z).source //
              E.dimension = WithBot.some (Int.toNat (k + (n : ℤ)) : ℕ∞) ∧ 0 ≤ k + (n : ℤ)} //
              img Z E = some D} := Fintype.ofFinite _
            ∑ E : {E : {E : IntegralClosedSubstack (N Z).source //
              E.dimension = WithBot.some (Int.toNat (k + (n : ℤ)) : ℕ∞) ∧ 0 ≤ k + (n : ℤ)} //
              img Z E = some D},
              (ram Z E.1 : ℚ) •
                cyclePushforward
                  ⟨(N Z).sourceWhole.isDeligneMumford, (N Z).sourceWhole.isSeparated,
                    (N Z).sourceWhole.isFiniteType⟩ hX
                  (show (N Z).source.toOver ⟶ X.toOver from
                    (N Z).nu ≫ ClosedSubstack.inclusionOver X Z.1.W)
                  (normalization_pushforward_proper X Z.1 (N Z))
                  (k + (n : ℤ)) (Finsupp.single E.1 1) := by
  classical
  intro C IW N m hd hlen φ img ram hPull hVal D
  have _ : Finite C := inverse_image_components_finite hX hY f hf W
  let _ : Fintype C := Fintype.ofFinite C
  have hFin := fun Z =>
    flat_pullback_normalized_divisor_fiber_cycle_finite K hX hY f hf n hn k hk W hW ν
      N hd φ img ram hVal D Z
  obtain ⟨hQ, hp', hf', hn', hBC⟩ :=
    flat_pullback_normalized_divisor_fiber_cycle_base_change K hX hY f hf n hn k hk W hW ν D
  obtain ⟨hZ, hhZ, hcompat, hCart⟩ :=
    flat_pullback_normalized_divisor_fiber_cycle_cartier K hX hY f hf n hn k hk W hW ν
      N m hd hlen φ img ram hPull hVal D hFin hQ hf' hn'
  refine ⟨hFin, ?_⟩
  rw [hBC, hCart, map_sum]
  refine Finset.sum_congr rfl fun Z _ => ?_
  rw [map_smul]
  congr 1
  rw [map_sum]
  refine Finset.sum_congr rfl fun E _ => ?_
  rw [map_smul]
  congr 1
  have hcomp := LinearMap.congr_fun
    (cyclePushforward_comp_eq_of_iso
      ⟨(N Z).sourceWhole.isDeligneMumford, (N Z).sourceWhole.isSeparated,
        (N Z).sourceWhole.isFiniteType⟩ hQ hX hX (hZ Z)
      (StackOver.twoFibreProductSnd
        (show ν.source.toOver ⟶ Y.toOver from ν.nu ≫ ClosedSubstack.inclusionOver Y W.W) f)
      (show (N Z).source.toOver ⟶ X.toOver from
        (N Z).nu ≫ ClosedSubstack.inclusionOver X Z.1.W)
      (𝟙 X.toOver)
      (hhZ Z) hp' (normalization_pushforward_proper X Z.1 (N Z))
      (dmStackProperIdentity X hX) (hcompat Z) (k + (n : ℤ)))
    (Finsupp.single E.1 1)
  have hid := (properCyclePushforwardFunctoriality X hX (k + (n : ℤ))).1
    (dmStackProperIdentity X hX)
  simp only [LinearMap.comp_apply, hid, LinearMap.id_apply] at hcomp
  exact hcomp

end HodgeAtoms.Stack
