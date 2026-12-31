module

public import TauCeti.RingTheory.CohenMacaulay.RegularSequence
public import TauCeti.RingTheory.RegularLocalRing.CohenMacaulay
public import Mathlib.RingTheory.KrullDimension.Module
public import Mathlib.RingTheory.Ideal.Operations

public section

open IsLocalRing RingTheory.Sequence Ideal

universe u

/-- In a regular local ring, finitely many elements of the maximal ideal form a regular
sequence when the quotient by the ideal they generate has Krull dimension `dim R` minus the
length of the sequence. -/
theorem HodgeAtoms.isRegular_of_quotient_ringKrullDim
    {R : Type u} [CommRing R] [IsRegularLocalRing R] [Small.{u} R]
    {n : ℕ} (f : Fin n → R)
    (hf : ∀ i, f i ∈ maximalIdeal R)
    (hdim : ringKrullDim (R ⧸ ofList (List.ofFn f)) + (n : WithBot ℕ∞) = ringKrullDim R) :
    RingTheory.Sequence.IsRegular R (List.ofFn f) := by
  have hmem : ∀ r ∈ List.ofFn f, r ∈ maximalIdeal R := by
    intro r hr
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
    exact hf i
  rw [Module.IsCohenMacaulay.isRegular_iff_supportDim_add_length_eq_supportDim
    (TauCeti.IsRegularLocalRing.isCohenMacaulay (R := R)) (List.ofFn f) hmem]
  have hsub : ofList (List.ofFn f) • (⊤ : Submodule R R) = ofList (List.ofFn f) := by
    rw [Ideal.smul_eq_mul, Ideal.mul_top]
  calc
    Module.supportDim R (R ⧸ ofList (List.ofFn f) • (⊤ : Submodule R R)) +
        ↑(List.ofFn f).length
      = Module.supportDim R (R ⧸ ofList (List.ofFn f)) + (n : WithBot ℕ∞) := by
        congr 1
        · exact Module.supportDim_eq_of_equiv
            (Submodule.quotEquivOfEq _ _ hsub)
        · simp [List.length_ofFn]
    _ = ringKrullDim (R ⧸ ofList (List.ofFn f)) + (n : WithBot ℕ∞) := by
        rw [Module.supportDim_quotient_eq_ringKrullDim]
    _ = ringKrullDim R := hdim
    _ = Module.supportDim R R := (Module.supportDim_self_eq_ringKrullDim (R := R)).symm
