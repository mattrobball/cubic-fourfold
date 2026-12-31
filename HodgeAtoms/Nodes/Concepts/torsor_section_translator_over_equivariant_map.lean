module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.fppf_torsor_section_translator

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped MonObj

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

/-- The shear coordinate commutes simultaneously with restriction of a
test and with an equivariant map of torsors carrying the two lifts. -/
@[blueprint "torsor_section_translator_over_equivariant_map"]
theorem torsorSectionTranslatorOverEquivariantMap {S : Scheme.{u}} {G E E' B B' V W : Over S}
    [GrpObj G] [ModObj G E] [ModObj G E'] (π : E ⟶ B) (π' : E' ⟶ B')
    [IsFppfGTorsor (G := G) π] [IsFppfGTorsor (G := G) π']
    (m : E ⟶ E') [IsModHom G m] (v : V ⟶ W)
    (s₀ s₁ : V ⟶ E) (t₀ t₁ : W ⟶ E')
    (hs : s₀ ≫ π = s₁ ≫ π) (ht : t₀ ≫ π' = t₁ ≫ π')
    (h₀ : v ≫ t₀ = s₀ ≫ m) (h₁ : v ≫ t₁ = s₁ ≫ m) :
    (fppfTorsorSectionTranslator (G := G) π s₀ s₁ hs).val =
      v ≫ (fppfTorsorSectionTranslator (G := G) π' t₀ t₁ ht).val := by
  let g := fppfTorsorSectionTranslator (G := G) π s₀ s₁ hs
  let g' := fppfTorsorSectionTranslator (G := G) π' t₀ t₁ ht
  have hw : (v ≫ t₀) ≫ π' = (v ≫ t₁) ≫ π' := by simp only [Category.assoc, ht]
  let h := fppfTorsorSectionTranslator (G := G) π' (v ≫ t₀) (v ≫ t₁) hw
  refine (h.property.2 g.val ?_).trans (h.property.2 (v ≫ g'.val) ?_).symm
  · rw [h₀, h₁, ← IsModHom.map_smul m g.val s₀, g.property.1]
  · rw [← ModObj.comp_smul, g'.property.1]

end HodgeAtoms.Stack
