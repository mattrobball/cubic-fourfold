module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.def.iritani_z_times_p1_strict_transform_closed_immersion.center_cartier.section_cartier
import HodgeAtoms.Nodes.def.iritani_z_times_p1_strict_transform_closed_immersion.center_cartier.restriction_ideal
public import HodgeAtoms.Nodes.def.projective_variety
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import Hironaka.Scheme.BlowUp.ClosedImmersionLift
public import Hironaka.Scheme.BlowUp.BlowUpAlong
public import Hironaka.Scheme.BlowUp.Glue.Trivial
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Basic.Complex.Basic

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped AlgebraicGeometry

/-- The center on the product of the smooth center with the projective line, cut out by the
chosen section `zero`, is an effective Cartier divisor. This is the Cartier divisor
`Z × {zero}` in `Z × ℙ¹`. -/
@[blueprint "def.iritani_z_times_p1_strict_transform_closed_immersion.center_cartier"]
theorem HodgeAtoms.iritani_z_times_p1_center_cartier
    {X : Scheme.{0}} (fX : X ⟶ Spec (.of ℂ))
    [IsProjective fX]
    [ConnectedSpace X] [Smooth fX]
    (I : X.IdealSheafData)
    (fZ : I.subscheme ⟶ Spec (.of ℂ))
    (hcompat : I.subschemeι ≫ fX = fZ)
    [ConnectedSpace I.subscheme] [Smooth fZ]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (zero : Spec (.of ℂ) ⟶ ProjectiveSpace (Fin 2) (Spec (.of ℂ)))
    [IsClosedImmersion zero]
    (hzero : zero ≫ ProjectiveSpace.toBase (Fin 2) (Spec (.of ℂ)) = 𝟙 _) :
    let p := ProjectiveSpace.toBase (Fin 2) (Spec (.of ℂ))
    let Y := pullback fX p
    let sliceX : X ⟶ Y := pullback.lift (𝟙 X) (fX ≫ zero) (by
      rw [Category.id_comp, Category.assoc, hzero, Category.comp_id])
    let C := I.comap (pullback.fst fX p) ⊔ sliceX.ker
    let ZP1 := pullback fZ p
    let j : ZP1 ⟶ Y := pullback.map fZ p fX p I.subschemeι (𝟙 _) (𝟙 _)
      (by simpa only [Category.comp_id] using hcompat.symm) (by simp)
    (C.comap j).IsEffectiveCartierIdeal := by
  have _ := hr
  have _ := hcodim
  dsimp only
  rw [HodgeAtoms.p1_center_restriction_ideal fX I fZ hcompat zero hzero]
  exact HodgeAtoms.p1_section_product_cartier fZ zero hzero

/-- The pair consisting of the canonical closed immersion of `Z × ℙ¹` into the blow-up
`W = Bl_{Z × {zero}}(X × ℙ¹)` and the first product projection `Z × ℙ¹ → Z`.
The first map is the inverse of the blow-up projection for the Cartier center on `Z × ℙ¹`,
followed by Hironaka's induced map of blow-ups. -/
@[blueprint "def.iritani_z_times_p1_strict_transform_closed_immersion"]
noncomputable def HodgeAtoms.iritani_z_times_p1_strict_transform_closed_immersion
    {X : Scheme.{0}} (fX : X ⟶ Spec (.of ℂ))
    (hX : «def.projective_variety» X fX)
    [ConnectedSpace X] [Smooth fX]
    (I : X.IdealSheafData)
    (fZ : I.subscheme ⟶ Spec (.of ℂ))
    (hcompat : I.subschemeι ≫ fX = fZ)
    [ConnectedSpace I.subscheme] [Smooth fZ]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (zero : Spec (.of ℂ) ⟶ ProjectiveSpace (Fin 2) (Spec (.of ℂ)))
    [IsClosedImmersion zero]
    (hzero : zero ≫ ProjectiveSpace.toBase (Fin 2) (Spec (.of ℂ)) = 𝟙 _) :
    let p := ProjectiveSpace.toBase (Fin 2) (Spec (.of ℂ))
    let Y := pullback fX p
    let sliceX : X ⟶ Y := pullback.lift (𝟙 X) (fX ≫ zero) (by
      rw [Category.id_comp, Category.assoc, hzero, Category.comp_id])
    let C := I.comap (pullback.fst fX p) ⊔ sliceX.ker
    let ZP1 := pullback fZ p
    let W := (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup Y C).1
    (ZP1 ⟶ W) × (ZP1 ⟶ I.subscheme) := by
  let p := ProjectiveSpace.toBase (Fin 2) (Spec (.of ℂ))
  let Y := pullback fX p
  let sliceX : X ⟶ Y := pullback.lift (𝟙 X) (fX ≫ zero) (by
    rw [Category.id_comp, Category.assoc, hzero, Category.comp_id])
  let C := I.comap (pullback.fst fX p) ⊔ sliceX.ker
  let ZP1 := pullback fZ p
  let W := (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup Y C).1
  let j : ZP1 ⟶ Y := pullback.map fZ p fX p I.subschemeι (𝟙 _) (𝟙 _)
    (by simpa only [Category.comp_id] using hcompat.symm) (by simp)
  let D := C.comap j
  letI : IsProjective fX := hX.2
  let hD : D.IsEffectiveCartierIdeal :=
    HodgeAtoms.iritani_z_times_p1_center_cartier fX I fZ hcompat r hr hcodim zero hzero
  letI : IsIso D.blowUpπ :=
    Scheme.IdealSheafData.blowUp.isIso_π_of_isInvertible D
      ((Scheme.IdealSheafData.isEffectiveCartier_iff_isInvertible D).mp hD)
  exact ⟨inv D.blowUpπ ≫ Scheme.Hom.blowUpMap j C, pullback.fst fZ p⟩
