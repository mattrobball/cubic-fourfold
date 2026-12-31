module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Function
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Image
import TauCeti.Geometry.RealAlgebraic.CAD.Existence
import Mathlib.Topology.Algebra.Module.FiniteDimension

public section

open Set Topology

namespace HodgeAtoms

/-- A linear coordinate projection of a compact semialgebraic set is compact and semialgebraic. -/
@[blueprint "compact_semialgebraic_linear_projection"]
theorem compact_semialgebraic_linear_projection {n : ℕ}
    (A : Set (EuclideanSpace ℝ (Fin (n + 1))))
    (hA : IsCompact A)
    (hsa : TauCeti.IsSemialgebraic (WithLp.toLp 2 ⁻¹' A))
    (u : (Fin (n + 1) → ℝ) ≃ₗ[ℝ] (Fin (n + 1) → ℝ)) :
    let P : Set (EuclideanSpace ℝ (Fin n)) :=
      WithLp.toLp 2 '' (Fin.tail '' (u '' (WithLp.toLp 2 ⁻¹' A)))
    IsCompact P ∧ TauCeti.IsSemialgebraic (WithLp.toLp 2 ⁻¹' P) := by
  intro P
  show IsCompact (WithLp.toLp 2 '' (Fin.tail '' (u '' (WithLp.toLp 2 ⁻¹' A)))) ∧
    TauCeti.IsSemialgebraic
      (WithLp.toLp 2 ⁻¹' (WithLp.toLp 2 '' (Fin.tail '' (u '' (WithLp.toLp 2 ⁻¹' A)))))
  -- `P` is the image of `A` under the continuous map `y ↦ toLp (tail (u (ofLp y)))`
  have hPeq : WithLp.toLp 2 '' (Fin.tail '' (u '' (WithLp.toLp 2 ⁻¹' A)))
      = (fun y : EuclideanSpace ℝ (Fin (n + 1)) =>
          WithLp.toLp 2 (Fin.tail (u (WithLp.ofLp y)))) '' A := by
    ext z
    constructor
    · intro hz
      obtain ⟨v, hv, rfl⟩ := hz
      obtain ⟨w, hw, rfl⟩ := hv
      obtain ⟨x, hx, rfl⟩ := hw
      refine ⟨WithLp.toLp 2 x, hx, ?_⟩
      simp
    · rintro ⟨y, hy, rfl⟩
      refine ⟨Fin.tail (u (WithLp.ofLp y)), ⟨u (WithLp.ofLp y), ⟨WithLp.ofLp y, ?_, rfl⟩, rfl⟩, rfl⟩
      simpa using hy
  refine ⟨?_, ?_⟩
  · rw [hPeq]
    refine hA.image ?_
    have htu : Continuous (fun x : Fin (n + 1) → ℝ => u x) :=
      u.toLinearMap.continuous_of_finiteDimensional
    have htail : Continuous (Fin.tail : (Fin (n + 1) → ℝ) → (Fin n → ℝ)) :=
      continuous_pi fun i => continuous_apply i.succ
    exact (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).comp
      (htail.comp (htu.comp (PiLp.continuous_ofLp 2 (fun _ : Fin (n + 1) => ℝ))))
  · rw [Set.preimage_image_eq _ (WithLp.toLp_injective 2)]
    obtain ⟨F, hF⟩ : ∃ F : (Fin (n + 1) → ℝ) →ᵃ[ℝ] (Fin n → ℝ),
        ∀ x, F x = Fin.tail (u x) :=
      ⟨LinearMap.toAffineMap
        { toFun := fun x => Fin.tail (u x)
          map_add' := fun x y => by funext i; simp [Fin.tail, map_add]
          map_smul' := fun c x => by
            funext i; simp [Fin.tail, map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply] },
        fun x => rfl⟩
    have hmap : TauCeti.IsSemialgebraicMap (F : (Fin (n + 1) → ℝ) → (Fin n → ℝ)) :=
      AffineMap.isSemialgebraicMap F
    have himg : (F : (Fin (n + 1) → ℝ) → (Fin n → ℝ)) '' (WithLp.toLp 2 ⁻¹' A)
        = Fin.tail '' (u '' (WithLp.toLp 2 ⁻¹' A)) := by
      ext z
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨u x, ⟨x, hx, rfl⟩, (hF x).symm⟩
      · rintro ⟨w, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨x, hx, hF x⟩
    rw [← himg]
    exact TauCeti.IsSemialgebraicMap.isSemialgebraic_image hmap hsa

end HodgeAtoms
