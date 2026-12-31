module
public import TauCeti.RingTheory.Node.Branches
public import Mathlib.RingTheory.Localization.Away.Basic
import TauCeti.RingTheory.Unramified.Section.Basic
import StacksFrontier.AlgebraicGeometry.Groupoids.More.LocalStructure.PullbackStalkKernel

public section
open TauCeti TauCeti.NodeAlgebra
open scoped Pointwise
namespace HodgeAtoms

/-- Shrink an unramified chart of a split node around a section above
the origin. The two coordinates then generate the section ideal. -/
theorem bigJFixed_retraction_kernel {R B : Type} [CommRing R] [CommRing B] [IsNoetherianRing B]
    [Algebra R B] [Algebra (NodeAlgebra R 0) B] [IsScalarTower R (NodeAlgebra R 0) B]
    [Algebra.FormallyUnramified (NodeAlgebra R 0) B] (σ : B →ₐ[R] R)
    (h : σ.comp (IsScalarTower.toAlgHom R (NodeAlgebra R 0) B) = origin R) :
    ∃ r : B, σ r = 1 ∧
      ∃ ρ : Localization.Away r →ₐ[R] R,
        ρ.toRingHom.comp (algebraMap B (Localization.Away r)) = σ.toRingHom ∧
        let x := fun i => algebraMap B (Localization.Away r) (algebraMap (NodeAlgebra R 0) B (coord 0 i))
        RingHom.ker ρ.toRingHom = Ideal.span {x 0} ⊔ Ideal.span {x 1} := by
  obtain ⟨r,hr,le⟩ := Algebra.FormallyUnramified.exists_smul_ker_le_map_ker
    (P := NodeAlgebra R 0) σ (IsNoetherian.noetherian _)
  rw [h] at le
  let L := Localization.Away r
  have unit : IsUnit (σ r) := by rw [hr]; exact isUnit_one
  let ρ : L →ₐ[R] R := IsLocalization.Away.liftAlgHom r unit
  have eq : ρ.toRingHom.comp (algebraMap B L) = σ.toRingHom := by
    ext z
    exact IsLocalization.Away.lift_eq r (g := σ.toRingHom) unit z
  let J := (RingHom.ker (origin R).toRingHom).map (algebraMap (NodeAlgebra R 0) B)
  have incl : J ≤ RingHom.ker σ.toRingHom := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro z hz
    change σ (algebraMap (NodeAlgebra R 0) B z) = 0
    exact (AlgHom.congr_fun h z).trans hz
  refine ⟨r,hr,ρ,eq,?_⟩
  intro x
  rw [Stacks.IsLocalization.ker_eq_map_ker (inferInstance : IsLocalization (Submonoid.powers r) L) _ _ eq]
  have same : (RingHom.ker σ.toRingHom).map (algebraMap B L) = J.map (algebraMap B L) := by
    refine le_antisymm (Ideal.map_le_iff_le_comap.mpr ?_) (Ideal.map_mono incl)
    intro z hz
    have rz : r * z ∈ J := le (Submodule.smul_mem_pointwise_smul z r _ hz)
    apply (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers r) L).mpr
    refine ⟨(⟨r*z,rz⟩,⟨r,Submonoid.mem_powers _⟩),?_⟩
    change algebraMap B L z * algebraMap B L r = algebraMap B L (r*z)
    rw [map_mul,mul_comm]
  rw [same]
  unfold J
  rw [ker_origin,jacobianIdeal_def,Ideal.span_insert,Ideal.map_sup,Ideal.map_sup]
  simp only [Ideal.map_span,Set.image_singleton]
  rfl

end HodgeAtoms
