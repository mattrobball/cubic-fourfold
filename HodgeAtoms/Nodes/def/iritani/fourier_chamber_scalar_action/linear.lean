module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_action
import HodgeAtoms.Nodes.«def».iritani.fourier_chamber_scalar_action.api

public section

namespace HodgeAtoms

/-- The chamber scalar action is compatible with complex scalars on the series. -/
theorem fourierChamberScalarAction_smul_right {L J H : Type} [AddCommMonoid L] [LinearOrder J]
    [Ring H] [Algebra ℂ H] (bulk : J → ℤ) (c : L → (J →₀ ℕ) → Polynomial ℂ)
    (v o : L → (J →₀ ℕ) → Polynomial H) (z : ℂ)
    (h : FourierChamberScalarAction bulk c v o) :
    FourierChamberScalarAction bulk c (fun l m => z • v l m) (fun l m => z • o l m) := by
  classical
  rw [fourierChamberScalarAction_iff] at h ⊢
  intro l m
  obtain ⟨hf, hout⟩ := h l m
  refine ⟨hf.subset fun t ht => ?_, ?_⟩
  · rw [Function.mem_support] at ht ⊢
    intro h0
    apply ht
    obtain ⟨⟨a, m1⟩, ⟨b, m2⟩⟩ := t
    dsimp only at h0 ⊢
    split_ifs at h0 ⊢ <;> simp_all [mul_smul_comm, smul_comm]
  · dsimp only
    rw [hout, smul_finsum' z hf]
    refine finsum_congr fun t => ?_
    obtain ⟨⟨a, m1⟩, ⟨b, m2⟩⟩ := t
    dsimp only
    split_ifs with _
    · simp [mul_smul_comm, smul_comm]
    · simp

end HodgeAtoms
