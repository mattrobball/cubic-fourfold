module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Cover.Open
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
import TauCeti.AlgebraicGeometry.Scheme.Opens

public section

open AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- A quasi-compact separated scheme has a finite affine open cover, indexed by
`ULift (Fin n)`, whose nonempty finite intersections are affine. This is the cover
input to the ordered Čech complex in `properFlatAffineCohomologyModelOrdinary`. -/
@[blueprint "finite_affine_cover_ulift"]
theorem exists_finite_affine_cover_ulift {X : Scheme.{u}} [CompactSpace X] [X.IsSeparated] :
    ∃ (n : ℕ) (V : ULift.{u} (Fin n) → X.Opens),
      (∀ s : Finset (ULift.{u} (Fin n)), s.Nonempty → IsAffineOpen (s.inf V)) ∧
        (⨆ i, V i) = ⊤ := by
  classical
  let 𝒰 := X.affineCover.finiteSubcover
  let e := Fintype.equivFin 𝒰.I₀
  refine ⟨Fintype.card 𝒰.I₀,
    fun i ↦ (𝒰.f (e.symm i.down)).opensRange, fun s hs ↦ ?_, ?_⟩
  · exact IsAffineOpen.finset_inf s hs fun i _ ↦ isAffineOpen_opensRange _
  · apply le_antisymm le_top
    rw [← 𝒰.iSup_opensRange]
    apply iSup_le
    intro i₀
    refine le_iSup_of_le (ULift.up (e i₀)) ?_
    show (𝒰.f i₀).opensRange ≤ (𝒰.f (e.symm (e i₀))).opensRange
    rw [Equiv.symm_apply_apply]

end HodgeAtoms
