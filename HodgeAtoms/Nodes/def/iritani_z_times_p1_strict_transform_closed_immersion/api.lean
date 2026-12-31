module

public import HodgeAtoms.Nodes.«def».iritani_z_times_p1_strict_transform_closed_immersion
import Hironaka.Scheme.BlowUp.BlowUpMap
import all HodgeAtoms.Nodes.«def».iritani_z_times_p1_strict_transform_closed_immersion

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped AlgebraicGeometry

namespace HodgeAtoms

/-- The strict-transform map lies over the product inclusion, and the second map is the
first product projection. -/
theorem iritaniZTimesP1StrictTransformClosedImmersion_api
    {X : Scheme.{0}} (fX : X ⟶ Spec (CommRingCat.of ℂ))
    (hX : «def.projective_variety» X fX)
    [ConnectedSpace X] [Smooth fX]
    (I : X.IdealSheafData)
    (fZ : I.subscheme ⟶ Spec (CommRingCat.of ℂ))
    (hcompat : I.subschemeι ≫ fX = fZ)
    [ConnectedSpace I.subscheme] [Smooth fZ]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (zero : Spec (CommRingCat.of ℂ) ⟶ ProjectiveSpace (Fin 2) (Spec (CommRingCat.of ℂ)))
    [IsClosedImmersion zero]
    (hzero : zero ≫ ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of ℂ)) = 𝟙 _) :
    let p := ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of ℂ))
    let Y := pullback fX p
    let sliceX : X ⟶ Y := pullback.lift (𝟙 X) (fX ≫ zero) (by
      rw [Category.id_comp, Category.assoc, hzero, Category.comp_id])
    let C := I.comap (pullback.fst fX p) ⊔ sliceX.ker
    let ZP1 := pullback fZ p
    let j := pullback.map fZ p fX p I.subschemeι (𝟙 _) (𝟙 _)
      (by simpa only [Category.comp_id] using hcompat.symm) (by simp)
    ((iritani_z_times_p1_strict_transform_closed_immersion
      fX hX I fZ hcompat r hr hcodim zero hzero).1 ≫ C.blowUpπ = j) ∧
    ((iritani_z_times_p1_strict_transform_closed_immersion
      fX hX I fZ hcompat r hr hcodim zero hzero).2 = pullback.fst fZ p) := by
  dsimp only
  let p := ProjectiveSpace.toBase (Fin 2) (Spec (CommRingCat.of ℂ))
  let Y := pullback fX p
  let sliceX : X ⟶ Y := pullback.lift (𝟙 X) (fX ≫ zero) (by
    rw [Category.id_comp, Category.assoc, hzero, Category.comp_id])
  let C := I.comap (pullback.fst fX p) ⊔ sliceX.ker
  let ZP1 := pullback fZ p
  let j := pullback.map fZ p fX p I.subschemeι (𝟙 _) (𝟙 _)
    (by simpa only [Category.comp_id] using hcompat.symm) (by simp)
  let D := C.comap j
  letI : IsProjective fX := hX.2
  have hD : D.IsEffectiveCartierIdeal :=
    iritani_z_times_p1_center_cartier fX I fZ hcompat r hr hcodim zero hzero
  letI : IsIso D.blowUpπ :=
    Scheme.IdealSheafData.blowUp.isIso_π_of_isInvertible D
      ((Scheme.IdealSheafData.isEffectiveCartier_iff_isInvertible D).mp hD)
  constructor
  · change (inv D.blowUpπ ≫ Scheme.Hom.blowUpMap j C) ≫ C.blowUpπ = j
    rw [Category.assoc, AlgebraicGeometry.blowUpMap_π,
      CategoryTheory.IsIso.inv_hom_id_assoc]
  · rfl

end HodgeAtoms
