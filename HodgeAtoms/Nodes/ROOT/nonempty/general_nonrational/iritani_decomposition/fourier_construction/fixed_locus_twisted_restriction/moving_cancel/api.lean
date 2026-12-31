module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.moving_sequence
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.moving_sequence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.twisted_sum
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.exact_cap

public section
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans
namespace HodgeAtoms

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- The top Chern cap of the middle bundle is the product of the
normal factors times the Euler cap of the quotient. -/
theorem bigJFixed_moving_cancel (X : AffineEquivariantDMStack ℂ 1)
    {Z : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom (stackActionQuotient T X.stack X.action).X Z)
    {Idx : Type} (l : List Idx) (V : Idx → StackFiniteLocallyFreeModule Z)
    (d : Idx → ℕ) (χ : Idx → ULift (Fin 1) →₀ ℤ)
    (L₀ L₁ : List (Fin 1 →₀ ℤ))
    (B₀ : {j // j ∈ L₀} → StackFiniteLocallyFreeModule Z)
    (B₁ : {j // j ∈ L₁} → StackFiniteLocallyFreeModule Z)
    (r₀ : {j // j ∈ L₀} → ℕ) (r₁ : {j // j ∈ L₁} → ℕ)
    (h₀ : ∀ i x, ∀ t : x.base, ((B₀ i).pullback x).rank t = r₀ i)
    (h₁ : ∀ i x, ∀ t : x.base, ((B₁ i).pullback x).rank t = r₁ i)
    (h : bigJFixedMovingSequence X p l V d χ
      (movingWeightBundle X p L₀ B₀) (movingWeightBundle X p L₁ B₁)
      (L₀.attach.map r₀).sum (L₁.attach.map r₁).sum) (z : LocalizedEquivariantChow X) :
    movingWeightEulerCap X p L₀ B₀ r₀ h₀ z =
      localizedEquivariantChowCap X (l.map (fun i =>
        characterWeightEulerFactor X (stackFiniteLocallyFree_pullback p (V i))
          (d i) (χ i))).prod (movingWeightEulerCap X p L₁ B₁ r₁ h₁ z) := by
  obtain ⟨hd,hr,hex⟩ := h
  obtain ⟨hA,hcap⟩ := bigJFixed_twisted_sum X l
    (fun i => stackFiniteLocallyFree_pullback p (V i)) d
    (fun i => stackFiniteLocallyFree_pullback_rank p (V i) (d i) (hd i)) χ
  have hE := movingWeightBundle_rank X p L₀ B₀ r₀ h₀
  rw [hr] at hE
  have hB := movingWeightBundle_rank X p L₁ B₁ r₁ h₁
  have hmul := bigJFixed_exact_cap X _ _ _ _ _ hA hB hE hex
  rw [movingWeightEulerCap_eq, movingWeightEulerCap_eq,
    ← localizedEquivariantChernCap_movingWeightBundle X p L₀ B₀ r₀ h₀,
    ← localizedEquivariantChernCap_movingWeightBundle X p L₁ B₁ r₁ h₁,
    hr, hmul, hcap]
  rfl

end HodgeAtoms
