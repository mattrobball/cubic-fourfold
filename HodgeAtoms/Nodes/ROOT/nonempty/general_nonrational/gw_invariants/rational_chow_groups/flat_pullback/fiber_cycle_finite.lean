module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.dimension_over_field
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_components_finite
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.divisorial_order
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.fiber_cycle_nonzero_order
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.divisorial_order_finite_support

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Finiteness of a fiber over one divisor: every divisor `E` on the normalization of a
component `Z` lying over `D` has nonzero order for the pullback of a unit of nonzero order
along `D`, so such `E` lie in the finite support of one divisorial order. -/
@[blueprint "flat_pullback_normalized_divisor_fiber_cycle_finite"]
theorem flat_pullback_normalized_divisor_fiber_cycle_finite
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
      (hd : ∀ Z : C, Z.1.dimension =
        if 0 ≤ k + (n : ℤ) + 1 then ((k + (n : ℤ) + 1).toNat : WithBot ℕ∞) else ⊥)
      (φ : ∀ Z : C, substackFunctionField Y W →+* substackFunctionField X Z.1)
      (img : ∀ Z : C,
        {E : IntegralClosedSubstack (N Z).source //
          E.dimension = WithBot.some (Int.toNat (k + (n : ℤ)) : ℕ∞) ∧ 0 ≤ k + (n : ℤ)} →
        Option IW)
      (ram : ∀ Z : C,
        {E : IntegralClosedSubstack (N Z).source //
          E.dimension = WithBot.some (Int.toNat (k + (n : ℤ)) : ℕ∞) ∧ 0 ≤ k + (n : ℤ)} →
        ℕ)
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
      (D : IW) (Z : C),
      Finite {E : {E : IntegralClosedSubstack (N Z).source //
        E.dimension = WithBot.some (Int.toNat (k + (n : ℤ)) : ℕ∞) ∧ 0 ≤ k + (n : ℤ)} //
        img Z E = some D} := by
  classical
  intro C IW N hd φ img ram hVal D Z
  have _ : Finite C := inverse_image_components_finite hX hY f hf W
  let _ : Fintype C := Fintype.ofFinite C
  obtain ⟨u0, hu0⟩ := divisorialOrder_exists_ne_zero K W k hk hW ν D.1
    (by simpa [D.2.2] using D.2.1)
  have hfin := divisorialOrder_finite_support K X Z.1 (k + (n : ℤ)) (hd Z) (N Z)
    (Additive.ofMul (Units.map (φ Z).toMonoidHom u0))
  letI : Fintype {E : IntegralClosedSubstack (N Z).source |
      ∃ hE : E.dimension = (if 0 ≤ k + (n : ℤ) then ((k + (n : ℤ)).toNat : WithBot ℕ∞)
        else ⊥),
        divisorialOrder K X Z.1 (k + (n : ℤ)) (hd Z) (N Z) E hE
          (Additive.ofMul (Units.map (φ Z).toMonoidHom u0)) ≠ 0} := hfin.fintype
  have hmem : ∀ E : {E : {E : IntegralClosedSubstack (N Z).source //
        E.dimension = WithBot.some (Int.toNat (k + (n : ℤ)) : ℕ∞) ∧ 0 ≤ k + (n : ℤ)} //
      img Z E = some D},
      E.1.1 ∈ {E : IntegralClosedSubstack (N Z).source |
        ∃ hE : E.dimension = (if 0 ≤ k + (n : ℤ) then ((k + (n : ℤ)).toNat : WithBot ℕ∞)
          else ⊥),
          divisorialOrder K X Z.1 (k + (n : ℤ)) (hd Z) (N Z) E hE
            (Additive.ofMul (Units.map (φ Z).toMonoidHom u0)) ≠ 0} := by
    intro E
    obtain ⟨hram, hord⟩ := (hVal Z E.1).2 D E.2
    refine ⟨by simpa [E.1.2.2] using E.1.2.1, ?_⟩
    rw [hord u0]
    exact mul_ne_zero (by exact_mod_cast hram) hu0
  exact Finite.of_injective (fun E => (⟨E.1.1, hmem E⟩ :
    {E : IntegralClosedSubstack (N Z).source |
      ∃ hE : E.dimension = (if 0 ≤ k + (n : ℤ) then ((k + (n : ℤ)).toNat : WithBot ℕ∞)
        else ⊥),
        divisorialOrder K X Z.1 (k + (n : ℤ)) (hd Z) (N Z) E hE
          (Additive.ofMul (Units.map (φ Z).toMonoidHom u0)) ≠ 0}))
    (by
      intro E₁ E₂ h
      have h1 := congrArg (fun x => x.1) h
      exact Subtype.ext (Subtype.ext h1))

end HodgeAtoms.Stack
