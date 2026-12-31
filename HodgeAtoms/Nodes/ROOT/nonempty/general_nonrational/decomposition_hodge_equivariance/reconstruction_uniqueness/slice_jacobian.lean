module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.translated_slice_coordinates
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.ramified_unit
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.leading_block
public noncomputable section

open TauCeti
open scoped Classical

namespace HodgeAtoms

local notation "𝒮(" p "," e "," A ")" => NovikovSeries
  (SuperMvPowerSeries p (AlgHom.id A A)) _ e

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants

local notation "Idx(" a "," b "," r ")" => (Σ q, a q) ⊕ (Σ q, Fin (r - 1) × b q)

/-- The leading exceptional columns give independent copies of the phase matrix. -/
theorem sliceJacobian_of_leading_blocks {ιX ιZ : ℕ → Type} (r : ℕ) (hr : 2 ≤ r)
    [Fintype (Idx(ιX,ιZ,r))] [DecidableEq (Idx(ιX,ιZ,r))]
    (M : Matrix (Idx(ιX,ιZ,r)) (Idx(ιX,ιZ,r)) (LaurentSeries ℂ)) (s : ℤ) (hs : 0 < s)
    (a : (Idx(ιX,ιZ,r)) → (Idx(ιX,ιZ,r)) → ℤ → ℂ)
    (hcoeff : ∀ i j k, (M i j).coeff k = if s ∣ k then a i j (k / s) else 0)
    (htl : ∀ i' i k, k < ((r - 1 : ℕ) : ℤ) →
      a (.inl i') (.inl i) k = if k = 0 then (if i' = i then 1 else 0) else 0)
    (hbl : ∀ j i k, k < 0 → a (.inr j) (.inl i) k = 0)
    (htr : ∀ i' q l m k, k < ((r - 1 : ℕ) : ℤ) → a (.inl i') (.inr ⟨q, l, m⟩) k = 0)
    (hbr : ∀ j q (l : Fin (r - 1)) m (m' : Σ q, ιZ q) k, k < -(l.val : ℤ) →
      a (.inr ⟨m'.1, j, m'.2⟩) (.inr ⟨q, l, m⟩) k =
        if k = -((l.val : ℤ) + 1) then
          (-1 : ℂ) ^ l.val * lambdaPhase r j.val ^ (l.val + 1) *
            (if m' = ⟨q, m⟩ then 1 else 0) else 0) :
    IsUnit M := by
  let e : (Idx(ιX,ιZ,r)) → ℤ := Sum.elim (fun _ => 0) (fun i => -((i.2.1.val : ℤ) + 1))
  let φ : Fin (r - 1) × (Σ q, ιZ q) ≃ (Σ q, Fin (r - 1) × ιZ q) :=
    ⟨fun i => ⟨i.2.1, i.1, i.2.2⟩, fun i => (i.2.1, ⟨i.1, i.2.2⟩),
      fun _ => rfl, fun _ => rfl⟩
  refine ramifiedMatrix_isUnit M s hs a e hcoeff ?_ ?_
  · rintro (i | ⟨q', j, m'⟩) (u | ⟨q, l, m⟩) k hk
    · change k < 0 at hk
      rw [htl _ _ _ (by omega), ite_eq_right hk.ne]
    · change k < -((l.val : ℤ) + 1) at hk
      exact htr _ _ _ _ _ (by omega)
    · exact hbl _ _ _ hk
    · change k < -((l.val : ℤ) + 1) at hk
      rw [hbr j q l m ⟨q', m'⟩ k (by omega), ite_eq_right hk.ne]
  · refine isUnit_of_block_copies _ (lambdaPhase_block_isUnit r hr).1 φ _ ?_ ?_ ?_ ?_ ?_
    · intro i
      change a (.inl i) (.inl i) 0 = 1
      rw [htl _ _ _ (by omega), ite_eq_left rfl, ite_eq_left rfl]
    · intro i j hij
      change a (.inl i) (.inl j) 0 = 0
      rw [htl _ _ _ (by omega), ite_eq_left rfl, ite_eq_right hij]
    · rintro i ⟨q, l, m⟩
      exact htr i q l m (-((l.val : ℤ) + 1)) (by omega)
    · rintro j l ⟨q, m⟩
      exact (hbr j q l m ⟨q, m⟩ (-((l.val : ℤ) + 1)) (by omega)).trans
        (by rw [ite_eq_left rfl, ite_eq_left rfl, mul_one]; rfl)
    · rintro j l ⟨q', m'⟩ ⟨q, m⟩ hne
      exact (hbr j q l m ⟨q', m'⟩ (-((l.val : ℤ) + 1)) (by omega)).trans
        (by rw [ite_eq_left rfl, ite_eq_right hne, mul_zero])

end HodgeAtoms
