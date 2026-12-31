module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.RingTheory.GradedAlgebra.Quotient

public section

namespace HodgeAtoms

/-- A graded piece of a quotient ring embeds into any group that receives the ambient piece
with kernel exactly the part lying in the ideal. -/
theorem exists_quotientPiece_embedding {ι R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (𝒜 : ι → Submodule R A) (I : Ideal A) [I.IsTwoSided] (d : ι) {N : Type*} [AddCommGroup N]
    (ρ : 𝒜 d →+ N) (hρ : ∀ a : 𝒜 d, (a : A) ∈ I ↔ ρ a = 0) :
    ∃ f : TauCeti.GradedAlgebra.quotientPiece 𝒜 I d ↪ N,
      ∀ (a : 𝒜 d) (ha : Ideal.Quotient.mk I (a : A) ∈ TauCeti.GradedAlgebra.quotientPiece 𝒜 I d),
        f ⟨Ideal.Quotient.mk I (a : A), ha⟩ = ρ a := by
  have key : ∀ a b : 𝒜 d, Ideal.Quotient.mk I (a : A) = Ideal.Quotient.mk I (b : A) ↔
      ρ a = ρ b := by
    intro a b
    rw [Ideal.Quotient.eq, ← sub_eq_zero (a := ρ a), ← map_sub, ← hρ, Submodule.coe_sub]
  have lift : ∀ q : TauCeti.GradedAlgebra.quotientPiece 𝒜 I d,
      ∃ a : 𝒜 d, Ideal.Quotient.mk I (a : A) = q.1 := by
    intro q
    obtain ⟨a, ha, h⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff 𝒜 I).mp q.2
    exact ⟨⟨a, ha⟩, h⟩
  choose g hg using lift
  refine ⟨⟨fun q => ρ (g q), fun q r h => ?_⟩, fun a ha => ?_⟩
  · apply Subtype.ext
    rw [← hg q, ← hg r]
    exact (key _ _).mpr h
  · exact (key _ _).mp (hg _)

end HodgeAtoms
