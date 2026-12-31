module

public import Mathlib.AlgebraicGeometry.Birational.Birational
public import Mathlib.AlgebraicGeometry.Birational.RationalMap

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

universe u

/-- Let `ψ : X ⇢ Y` be a partial isomorphism over `S` from a reduced scheme to a scheme separated
over `S`, with the same rational map as a morphism `b : X ⟶ Y` over `S`. If `b` is injective on
points mapped into the target of `ψ`, then `b⁻¹` of the target of `ψ` is its source. -/
theorem partialIso_target_preimage_eq_source {X Y S : Scheme.{u}} [IsReduced X]
    (sX : X ⟶ S) (sY : Y ⟶ S) [IsSeparated sY] (ψ : X.PartialIso Y)
    (hψ : ψ.IsOver sX sY) (b : X ⟶ Y) (hb : b ≫ sY = sX)
    (h : ψ.toRationalMap = b.toRationalMap)
    (hinj : ∀ x y : X, b x ∈ ψ.target → b x = b y → x = y) :
    b ⁻¹ᵁ ψ.target = ψ.source := by
  let : ψ.toPartialMap.IsOver sX sY := ⟨by
    simpa only [Scheme.PartialIso.toPartialMap, Category.assoc, Scheme.PartialIso.IsOver]
      using hψ⟩
  have hchart : ψ.iso.hom ≫ ψ.target.ι = ψ.source.ι ≫ b := by
    have := (Scheme.PartialMap.equiv_toPartialMap_iff_of_isSeparated sX sY hb).mp
      (Scheme.PartialMap.toRationalMap_eq_iff.mp h)
    simpa only [Scheme.PartialIso.toPartialMap] using this
  have hpt (z : ψ.source.toScheme) : b (ψ.source.ι z) = ψ.target.ι (ψ.iso.hom z) :=
    (congrArg (fun k : ψ.source.toScheme ⟶ Y => k z) hchart).symm
  apply le_antisymm
  · intro x hx
    have hxt : b x ∈ ψ.target := hx
    let y : ψ.target.toScheme := ⟨b x, hxt⟩
    have hy : ψ.iso.hom (ψ.iso.inv y) = y :=
      congrArg (fun k : ψ.target.toScheme ⟶ ψ.target.toScheme => k y) ψ.iso.inv_hom_id
    have hbx' : b (ψ.source.ι (ψ.iso.inv y)) = b x := by
      rw [hpt, hy]
      rfl
    have hxx : x = ψ.source.ι (ψ.iso.inv y) := hinj x _ hxt hbx'.symm
    rw [hxx]
    exact (ψ.iso.inv y).2
  · intro x hx
    show b x ∈ ψ.target
    have := hpt ⟨x, hx⟩
    rw [show b x = b (ψ.source.ι ⟨x, hx⟩) from rfl, this]
    exact Subtype.property _

end HodgeAtoms
