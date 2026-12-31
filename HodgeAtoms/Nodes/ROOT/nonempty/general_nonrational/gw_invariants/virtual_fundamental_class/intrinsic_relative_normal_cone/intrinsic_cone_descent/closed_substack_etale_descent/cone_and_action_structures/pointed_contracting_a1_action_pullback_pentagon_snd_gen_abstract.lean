module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.NatIso
import Mathlib.Tactic.CategoryTheory.Reassoc

public section

open CategoryTheory

namespace HodgeAtoms.Cones

/-- Associativity pentagon, second projection, pasting over abstract morphisms. -/
theorem pullbackAssocCoherencePentagonSndGenAbstract
    {D : Type*} [CategoryTheory.Category D]
    {O₀ O₁ O₂ O₃ O₄ O₅ O₃' Q₁ Q₂ : D}
    {a : O₀ ⟶ O₁} {b : O₁ ⟶ O₂} {or_ : O₂ ⟶ O₃} {os_ : O₃ ⟶ O₄} {ot_ : O₄ ⟶ O₅}
    {e₁ : O₀ ⟶ Q₁} {c₃ : Q₁ ⟶ Q₂} {c₄ : Q₂ ⟶ O₂} {ors : Q₂ ⟶ O₄} {obst : Q₁ ⟶ O₅}
    {orst : O₁ ⟶ O₃'} {qc2 : O₃' ⟶ O₃} {ost : O₃' ⟶ O₅} {oa : O₀ ⟶ O₅}
    (hN1 : b ≫ or_ = orst ≫ qc2)
    (hC2 : qc2 ≫ os_ ≫ ot_ = ost)
    (hC1 : a ≫ orst ≫ ost = oa)
    (hC4 : c₄ ≫ or_ ≫ os_ = ors)
    (hC3 : c₃ ≫ ors ≫ ot_ = obst)
    (hE : e₁ ≫ obst = oa) :
    (a ≫ b) ≫ (or_ ≫ os_ ≫ ot_) = (e₁ ≫ c₃ ≫ c₄) ≫ (or_ ≫ os_ ≫ ot_) := by
  simp only [Category.assoc]
  rw [reassoc_of% hN1, hC2, hC1, ← hE, ← hC3, ← reassoc_of% hC4]

end HodgeAtoms.Cones
