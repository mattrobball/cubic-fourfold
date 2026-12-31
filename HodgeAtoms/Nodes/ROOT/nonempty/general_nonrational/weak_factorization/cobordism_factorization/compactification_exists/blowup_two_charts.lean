module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.BlowUp.UniversalProperty
import Hironaka.Scheme.BlowUp.FlatBaseChange
import Hironaka.Scheme.BlowUp.Glue.Global
import Hironaka.Scheme.BlowUp.InvertibleSheaf
import Hironaka.Scheme.BlowUp.BlowUpMapSquare
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.connected_center_reduction.center_pieces

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

universe u

/-- Let two open immersions `j0` and `j1` cover `P`, and let `I` be an ideal sheaf on `P` that is
the unit ideal on the second chart. The blow-up of `I` is covered by two open immersions: the blow-up
of the restriction of `I` to the first chart, and the second chart itself. -/
@[blueprint "blowup_two_charts"]
theorem exists_blowUp_two_charts {P A₀ A₁ : Scheme.{u}} (I : P.IdealSheafData) (j0 : A₀ ⟶ P)
    (j1 : A₁ ⟶ P) [IsOpenImmersion j0] [IsOpenImmersion j1]
    (hcov : Set.range j0 ∪ Set.range j1 = Set.univ) (h1 : I.comap j1 = ⊤) :
    ∃ (W W₀ : Scheme.{u}) (ρ : W ⟶ P) (w : W₀ ⟶ A₀) (k0 : W₀ ⟶ W) (k1 : A₁ ⟶ W),
      IsBlowUp I ρ ∧ IsBlowUp (I.comap j0) w ∧ IsPullback k0 w ρ j0 ∧
      IsPullback k1 (𝟙 A₁) ρ j1 ∧ IsOpenImmersion k0 ∧ IsOpenImmersion k1 ∧
      Set.range k0 = ρ ⁻¹' Set.range j0 ∧ Set.range k1 = ρ ⁻¹' Set.range j1 ∧
      Set.range k0 ∪ Set.range k1 = Set.univ := by
  have hρ := Scheme.IdealSheafData.blowUp.isBlowUp (I := I)
  have hw := Scheme.IdealSheafData.blowUp.isBlowUp (I := I.comap j0)
  have hid : IsBlowUp (I.comap j1) (𝟙 A₁) :=
    isBlowUp_id_of_isInvertible (by rw [h1]; exact Scheme.IdealSheafData.isInvertible_top)
  obtain ⟨k0, H0⟩ := hρ.exists_isPullback_of_flat j0 hw
  obtain ⟨k1, H1⟩ := hρ.exists_isPullback_of_flat j1 hid
  have hr0 := range_fst_of_isPullback H0
  have hr1 := range_fst_of_isPullback H1
  refine ⟨_, _, _, _, k0, k1, hρ, hw, H0, H1, MorphismProperty.of_isPullback H0.flip ‹_›,
    MorphismProperty.of_isPullback H1.flip ‹_›, hr0, hr1, ?_⟩
  rw [hr0, hr1, ← Set.preimage_union, hcov, Set.preimage_univ]

end HodgeAtoms
