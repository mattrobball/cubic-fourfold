module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cap_arm_marks
public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory DirectSum MonObj Pseudofunctor.StrongTrans

open scoped TensorProduct Classical
namespace HodgeAtoms.BigJAssembly
open HodgeAtoms.Stack
set_option quotPrecheck false


local notation "Tgrp" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Quo[" F "]" => stackActionQuotient Tgrp (F).stack (F).action
local notation "EndCap[" X "]" => Module.End (Localization (equivariantChowDenominators 1))
  (LocalizedEquivariantChow X)
set_option cleanup.letToHave false
local notation "PB" => stackFiniteLocallyFree_pullback
local notation "Char" => (ULift.{0} (Fin 1) →₀ ℤ)

/-- Gather the ordered arm markings into one family on the tower. Its character
twists have the prescribed caps at all markings on occupied slots. -/
theorem capArmLines (Q : AffineEquivariantDMStack ℂ 1) {Z : StackInGroupoids.{0}}
    (π : StackInGroupoids.Hom (Quo[Q]).X Z)
    {m n h : ℕ} (u : Fin n ↪ Fin m) (σ : Fin h → Fin m)
    (C : Fin (m+1) → StackFiniteLocallyFreeModule Z)
    (hc : ∀ i x t, ((C i).pullback x).rank t = 1) :
    let slots := fun i => Finset.univ.filter fun a => σ a = i
    let ord := fun i => (slots i).orderEmbOfFin rfl
    let count := fun j => (slots (u j)).card
    let free := (Finset.univ.map u)ᶜ
    let twist := fun B b => stackFiniteLocallyFree_tensor (PB π B)
      (PB (stackActionQuotientForget Tgrp Q.stack Q.action).left
        (torusCharacterLine (splitTorusOverSpecIso ℂ (ULift (Fin 1))).symm b))
    ∀ (D : ∀ j, Fin (count j) → StackFiniteLocallyFreeModule Z)
      (b : ∀ j, Fin (count j) → Char)
      (_ : ∀ j i x t, ((D j i).pullback x).rank t = 1)
      (mark : Fin h → EndCap[Q]),
    (∀ j i, mark (ord (u j) i) = localizedEquivariantChowCap Q
      (characterWeightEulerFactor Q (PB π (D j i)) 1 (b j i))) →
    ∃ (B : Fin h → StackFiniteLocallyFreeModule Z) (χ : Fin h → Char),
      (∀ j i, B (ord (u j) i) = D j i ∧ χ (ord (u j) i) = b j i) ∧
      (∀ i, σ i ∈ free → B i = C (σ i).castSucc ∧ χ i = 0) ∧
      (∀ i x t, ((B i).pullback x).rank t = 1) ∧
      ∃ A : Fin h → StackFiniteLocallyFreeModule (Quo[Q]).X,
      A = (fun i => twist (B i) (χ i)) ∧
      (∀ i x t, ((A i).pullback x).rank t = 1) ∧
      (∀ i, σ i ∉ free → mark i = localizedEquivariantChernCap Q (A i) 1) := by
  intro slots ord count free twist D b hd mark hm
  obtain ⟨B, χ, a, c, r, hr, hm⟩ := capArmMarks Q π u σ C hc D b hd mark hm
  exact ⟨B, χ, a, c, r, (fun i => twist (B i) (χ i)), rfl, hr, hm⟩

end HodgeAtoms.BigJAssembly
