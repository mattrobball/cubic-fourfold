module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_open_complement
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.cycle_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.dimension_over_field
public import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.rational_equivalence_subspace
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_component
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.has_flat_pullback_length
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.substack_function_field_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.stack_function_field_pullback
public import Mathlib.AlgebraicGeometry.QuasiAffine
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.normalized_divisor_component
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.normalized_divisor_fiber_cycle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.normalized_divisor_equality
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at.api
public import Mathlib.NumberTheory.NumberField.Basic
public import TauCeti.RingTheory.Nagata

public noncomputable section

open CategoryTheory AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Restrict the proper pushforward of the principal divisor on the normalization
of the closure along the open complement. The normalization and its rational function
restrict to the given ones via the two Cartesian squares and field pullbacks. -/
@[blueprint "localization_generator_pullback"]
theorem localizationGeneratorPullback
    {K : Type u} [Field K] (X : StackOver (Spec (CommRingCat.of K))) (Z₀ : ClosedSubstack X.X)
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hU : IsDeligneMumford (Z₀.openComplement X).1.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (Z₀.openComplement X).1 ∧
        dmFiniteTypeProperStacks.IsFiniteTypeStack (Z₀.openComplement X).1)
    (hj : IsFlatMorphismDMStacks (Z₀.openComplement X).2.left)
    (hjdim : IsPureRelativeDimensionDMStacks (Z₀.openComplement X).2.left 0)
    (k : ℤ) (W : IntegralClosedSubstack (Z₀.openComplement X).1)
    (hW : W.dimension = if 0 ≤ k + 0 + 1 then ((k + 0 + 1).toNat : WithBot ℕ∞) else ⊥)
    (ν : normalizationDatum (Z₀.openComplement X).1 W)
    (f : (substackFunctionField (Z₀.openComplement X).1 W)ˣ)
    (Wbar : IntegralClosedSubstack X)
    (hWbar : Wbar.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (νbar : normalizationDatum X Wbar) (fbar : (substackFunctionField X Wbar)ˣ)
    (r : StackOver.Hom (W.W.toStackOver (Z₀.openComplement X).1) (Wbar.W.toStackOver X))
    (i : StackOver.Hom ν.source (νbar.sourceWhole.W.toStackOver νbar.source))
    (e : substackFunctionField X Wbar ≃+* substackFunctionField (Z₀.openComplement X).1 W)
    (hWsq : Nonempty (TwoCartesianSquareAt (Wbar.W.inclusionOver X).left (Z₀.openComplement X).2.left
      r.left (W.W.inclusionOver (Z₀.openComplement X).1).left))
    (hSsq : Nonempty (TwoCartesianSquareAt νbar.nu.left r.left
      (i.left.vcomp (νbar.sourceWhole.W.inclusionOver νbar.source).left) ν.nu.left))
    (he : SubstackFunctionFieldPullback X (Z₀.openComplement X).1 Wbar W r e.toRingHom)
    (heS : StackFunctionFieldPullback νbar.source ν.source νbar.sourceWhole ν.sourceWhole i
      (νbar.fieldIso.symm.trans (e.trans ν.fieldIso)).toRingHom)
    (hfield : e (fbar : substackFunctionField X Wbar) =
      (f : substackFunctionField (Z₀.openComplement X).1 W))
    (hlen : HasFlatPullbackLength (Z₀.openComplement X).2 Wbar W 1)
    (hcomp : IsInverseImageComponent (Z₀.openComplement X).2 Wbar W)
    (huniq : ∀ Z : IntegralClosedSubstack (Z₀.openComplement X).1,
        IsInverseImageComponent (Z₀.openComplement X).2 Wbar Z → Z = W) :
    flatPullbackCycleMap hU hX (Z₀.openComplement X).2 hj 0 hjdim
        (flat_pullback_dimension_over_field K hU hX (Z₀.openComplement X).2 hj 0 hjdim) k
        (cyclePushforward
          ⟨νbar.sourceWhole.isDeligneMumford, νbar.sourceWhole.isSeparated,
            νbar.sourceWhole.isFiniteType⟩
          hX
          (show νbar.source.toOver ⟶ X.toOver from
            νbar.nu ≫ ClosedSubstack.inclusionOver X Wbar.W)
          (normalization_pushforward_proper X Wbar νbar)
          k (principalDivisor K X k Wbar hWbar νbar fbar)) =
      cyclePushforward
        ⟨ν.sourceWhole.isDeligneMumford, ν.sourceWhole.isSeparated, ν.sourceWhole.isFiniteType⟩
        hU
        (show ν.source.toOver ⟶ (Z₀.openComplement X).1.toOver from
          ν.nu ≫ ClosedSubstack.inclusionOver (Z₀.openComplement X).1 W.W)
        (normalization_pushforward_proper (Z₀.openComplement X).1 W ν)
        (k + 0)
        (principalDivisor K (Z₀.openComplement X).1 (k + 0) W hW ν f) := by
  by_cases hk : 0 ≤ k
  swap
  · have hL : principalDivisor K X k Wbar hWbar νbar fbar = 0 := by
      ext ⟨D, hD⟩
      exact absurd hD.2 hk
    have hR : principalDivisor K (Z₀.openComplement X).1 (k + 0) W hW ν f = 0 := by
      ext ⟨D, hD⟩
      exact absurd hD.2 (by omega)
    rw [hL, hR]
    simp
  · classical
    obtain ⟨sqW⟩ := hWsq
    obtain ⟨sqS⟩ := hSsq
    have hgiso : Nonempty ((i.left ≫
        (ClosedSubstack.inclusionOver νbar.source νbar.sourceWhole.W).left ≫ νbar.nu.left ≫
        (ClosedSubstack.inclusionOver X Wbar.W).left :
        ν.source.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor) ≅
      (ν.nu.left ≫ (ClosedSubstack.inclusionOver (Z₀.openComplement X).1 W.W).left ≫
        (Z₀.openComplement X).2.left)) := by
      refine ⟨?_⟩
      calc (i.left ≫ (ClosedSubstack.inclusionOver νbar.source νbar.sourceWhole.W).left ≫
            νbar.nu.left ≫ (ClosedSubstack.inclusionOver X Wbar.W).left :
            ν.source.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor)
          ≅ ((i.left ≫ (ClosedSubstack.inclusionOver νbar.source νbar.sourceWhole.W).left) ≫
            νbar.nu.left) ≫ (ClosedSubstack.inclusionOver X Wbar.W).left :=
          (α_ _ _ _).symm ≪≫ (α_ _ _ _).symm
        _ ≅ (ν.nu.left ≫ r.left) ≫ (ClosedSubstack.inclusionOver X Wbar.W).left :=
          Bicategory.whiskerRightIso sqS.comm _
        _ ≅ ν.nu.left ≫ (r.left ≫ (ClosedSubstack.inclusionOver X Wbar.W).left) := α_ _ _ _
        _ ≅ ν.nu.left ≫ (ClosedSubstack.inclusionOver (Z₀.openComplement X).1 W.W).left ≫
            (Z₀.openComplement X).2.left :=
          Bicategory.whiskerLeftIso _ sqW.comm
    let C := {Z : IntegralClosedSubstack (Z₀.openComplement X).1 //
      IsInverseImageComponent (Z₀.openComplement X).2 Wbar Z}
    have hZ0 : ∀ Z : C, Z.1 = W := fun Z => huniq Z.1 Z.2
    let Z0 : C := ⟨W, hcomp⟩
    haveI : Finite C := inverse_image_components_finite hU hX (Z₀.openComplement X).2 hj Wbar
    haveI : Fintype C := Fintype.ofFinite C
    have hex : ∀ Z : C, ∃ (NZ : normalizationDatum (Z₀.openComplement X).1 Z.1)
        (hdZ : Z.1.dimension = if 0 ≤ k + ((0 : ℕ) : ℤ) + 1 then
          ((k + ((0 : ℕ) : ℤ) + 1).toNat : WithBot ℕ∞) else ⊥)
        (sZ : (substackFunctionField (Z₀.openComplement X).1 Z.1)ˣ)
        (φZ : substackFunctionField X Wbar →+* substackFunctionField (Z₀.openComplement X).1 Z.1)
        (imgZ : {E : IntegralClosedSubstack NZ.source //
          E.dimension = WithBot.some (Int.toNat (k + ((0 : ℕ) : ℤ)) : ℕ∞) ∧
            0 ≤ k + ((0 : ℕ) : ℤ)} →
          Option {D : IntegralClosedSubstack νbar.source //
            D.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k})
        (ramZ : {E : IntegralClosedSubstack NZ.source //
          E.dimension = WithBot.some (Int.toNat (k + ((0 : ℕ) : ℤ)) : ℕ∞) ∧
            0 ≤ k + ((0 : ℕ) : ℤ)} → ℕ),
        HasFlatPullbackLength (Z₀.openComplement X).2 Wbar Z.1 1 ∧
        (∀ E : {E : IntegralClosedSubstack NZ.source //
            E.dimension = WithBot.some (Int.toNat (k + ((0 : ℕ) : ℤ)) : ℕ∞) ∧
              0 ≤ k + ((0 : ℕ) : ℤ)},
          (imgZ E = none →
            divisorialOrder K (Z₀.openComplement X).1 Z.1 (k + ((0 : ℕ) : ℤ)) hdZ NZ E.1
              (by rw [if_pos E.2.2]; simpa using E.2.1) (Additive.ofMul sZ) = 0) ∧
          (∀ D : {D : IntegralClosedSubstack νbar.source //
              D.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k}, imgZ E = some D →
            ramZ E ≠ 0 ∧
            divisorialOrder K (Z₀.openComplement X).1 Z.1 (k + ((0 : ℕ) : ℤ)) hdZ NZ E.1
              (by rw [if_pos E.2.2]; simpa using E.2.1) (Additive.ofMul sZ) =
              (ramZ E : ℤ) * divisorialOrder K X Wbar k hWbar νbar D.1
                (by simpa [D.2.2] using D.2.1) (Additive.ofMul fbar))) ∧
        (∀ E : {E : IntegralClosedSubstack NZ.source //
            E.dimension = WithBot.some (Int.toNat (k + ((0 : ℕ) : ℤ)) : ℕ∞) ∧
              0 ≤ k + ((0 : ℕ) : ℤ)},
          (imgZ E = none →
            ∀ u : (substackFunctionField X Wbar)ˣ,
            divisorialOrder K (Z₀.openComplement X).1 Z.1 (k + ((0 : ℕ) : ℤ)) hdZ NZ E.1
              (by rw [if_pos E.2.2]; simpa using E.2.1)
              (Additive.ofMul (Units.map φZ.toMonoidHom u)) = 0) ∧
          (∀ D : {D : IntegralClosedSubstack νbar.source //
              D.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k}, imgZ E = some D →
            ramZ E ≠ 0 ∧
            ∀ u : (substackFunctionField X Wbar)ˣ,
            divisorialOrder K (Z₀.openComplement X).1 Z.1 (k + ((0 : ℕ) : ℤ)) hdZ NZ E.1
              (by rw [if_pos E.2.2]; simpa using E.2.1)
              (Additive.ofMul (Units.map φZ.toMonoidHom u)) =
              (ramZ E : ℤ) * divisorialOrder K X Wbar k hWbar νbar D.1
                (by simpa [D.2.2] using D.2.1) (Additive.ofMul u))) ∧
        (∃ fZ : StackOver.Hom (Z.1.W.toStackOver (Z₀.openComplement X).1)
            (Wbar.W.toStackOver X),
          Nonempty (Pseudofunctor.StrongTrans.Modification
            (fZ.left.vcomp (ClosedSubstack.inclusionOver X Wbar.W).left)
            ((ClosedSubstack.inclusionOver (Z₀.openComplement X).1 Z.1.W).left.vcomp
              (Z₀.openComplement X).2.left)) ∧
          SubstackFunctionFieldPullback X (Z₀.openComplement X).1 Wbar Z.1 fZ φZ) ∧
        (∀ h : Z.1 = W, NZ = h.symm ▸ ν) ∧
        (∀ h : Z.1 = W, ∀ x, φZ x = h.symm ▸ (e x)) ∧
        (∀ h : Z.1 = W, (sZ : substackFunctionField (Z₀.openComplement X).1 Z.1) =
          h.symm ▸ (e (fbar : substackFunctionField X Wbar))) := by
      intro Z
      obtain ⟨Z₁, hZ₁⟩ := Z
      have h : W = Z₁ := (huniq Z₁ hZ₁).symm
      subst h
      have hdW : W.dimension = if 0 ≤ k + ((0 : ℕ) : ℤ) + 1 then
          ((k + ((0 : ℕ) : ℤ) + 1).toNat : WithBot ℕ∞) else ⊥ := by
        simpa using hW
      obtain ⟨s, hs_eq, hs_ord⟩ := flat_pullback_normalized_divisor_component K hU hX
        (Z₀.openComplement X).2 hj 0 hjdim k hk Wbar hWbar νbar fbar W hcomp ν hdW i hgiso
        ((νbar.fieldIso.symm.trans (e.trans ν.fieldIso)).toRingHom) heS
      have hφe : (ν.fieldIso.symm.toRingHom.comp
            ((νbar.fieldIso.symm.trans (e.trans ν.fieldIso)).toRingHom)).comp
          νbar.fieldIso.toRingHom = e.toRingHom := by
        ext x
        simp [RingHom.comp_apply]
      have hchoose : ∀ E : {E : IntegralClosedSubstack ν.source //
            E.dimension = WithBot.some (Int.toNat (k + ((0 : ℕ) : ℤ)) : ℕ∞) ∧
              0 ≤ k + ((0 : ℕ) : ℤ)},
          ∃ (im : Option {D : IntegralClosedSubstack νbar.source //
              D.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k}) (rm : ℕ),
            (im = none →
              ∀ u : (substackFunctionField X Wbar)ˣ,
              divisorialOrder K (Z₀.openComplement X).1 W (k + ((0 : ℕ) : ℤ)) hdW ν E.1
                (by rw [if_pos E.2.2]; simpa using E.2.1)
                (Additive.ofMul (Units.map e.toRingHom.toMonoidHom u)) = 0) ∧
            (∀ D : {D : IntegralClosedSubstack νbar.source //
                D.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k}, im = some D →
              rm ≠ 0 ∧
              ∀ u : (substackFunctionField X Wbar)ˣ,
              divisorialOrder K (Z₀.openComplement X).1 W (k + ((0 : ℕ) : ℤ)) hdW ν E.1
                (by rw [if_pos E.2.2]; simpa using E.2.1)
                (Additive.ofMul (Units.map e.toRingHom.toMonoidHom u)) =
                (rm : ℤ) * divisorialOrder K X Wbar k hWbar νbar D.1
                  (by simpa [D.2.2] using D.2.1) (Additive.ofMul u)) := by
        intro E
        rcases hs_ord E.1 (by rw [if_pos E.2.2]; simpa using E.2.1) with hnone | ⟨D, hD, ee, hee, hord, -⟩
        · refine ⟨none, 0, fun _ u => ?_, fun D hD' => by simp at hD'⟩
          have hu := hnone u
          simp only [hφe] at hu
          exact hu
        · refine ⟨some ⟨D, by simpa [hk] using hD, hk⟩, ee, fun h => by simp at h, fun D' hD' => ?_⟩
          have hDeq : D' = ⟨D, by simpa [hk] using hD, hk⟩ := (Option.some.inj hD').symm
          subst hDeq
          refine ⟨hee, fun u => ?_⟩
          have hu := hord u
          simp only [hφe] at hu
          exact hu
      choose img ram himg using hchoose
      refine ⟨ν, hdW, s, e.toRingHom, img, ram, hlen, ?_, himg, ?_, ?_, ?_, ?_⟩
      · intro E
        refine ⟨fun hnone => ?_, fun D hD => ?_⟩
        · have hu := (himg E).1 hnone fbar
          rw [hs_eq]
          simp only [hφe]
          exact hu
        · obtain ⟨hram, hu⟩ := (himg E).2 D hD
          refine ⟨hram, ?_⟩
          rw [hs_eq]
          simp only [hφe]
          exact hu fbar
      · refine ⟨r, ?_, he⟩
        exact ⟨sqW.comm.hom.as⟩
      · intro _
        rfl
      · intro _ _
        rfl
      · intro _
        have hsval : (s : substackFunctionField (Z₀.openComplement X).1 W) =
            e (fbar : substackFunctionField X Wbar) := by
          rw [hs_eq]
          simp only [hφe]
          simp
        exact hsval
    choose N hd s φ img ram hlenZ hOrdZ hValZ hPullZ hNZ hφZ hsZ using hex
    have hFib := fun D => flat_pullback_normalized_divisor_fiber_cycle K hU hX
      (Z₀.openComplement X).2 hj 0 hjdim k hk Wbar hWbar νbar N (fun _ => 1) hd hlenZ φ img
      ram hPullZ hValZ D
    choose hFin hFiber using hFib
    have heq := flat_pullback_normalized_divisor_equality K hU hX (Z₀.openComplement X).2 hj 0
      hjdim k hk Wbar hWbar νbar fbar N (fun _ => 1) hd hlenZ s img ram hFin hOrdZ hFiber
    rw [heq]
    have hNZ0 : N Z0 = ν := hNZ Z0 (hZ0 Z0)
    have hsZ0 : s Z0 = f := by
      apply Units.ext
      have h1 := hsZ Z0 (hZ0 Z0)
      rw [← hfield]
      exact h1
    refine (Finset.sum_eq_single Z0 ?_ ?_).trans ?_
    · intro b _ hb
      exact absurd (Subtype.ext (hZ0 b)) hb
    · intro h
      simp at h
    · simp only [one_smul, Nat.cast_zero]
      rw [hNZ0, hsZ0]
      rfl

end HodgeAtoms.Stack
