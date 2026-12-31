module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.TopForm
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Regularity
import TauCeti.Geometry.Manifold.Degree.Integral
import TauCeti.Geometry.Manifold.RegularValue

public section

open scoped Manifold ContDiff

namespace HodgeAtoms

/-- A diffeomorphism of compact connected oriented manifolds for which one smooth top form and its
pullback both have positive integral preserves the integral of every smooth top form. -/
@[blueprint "nl_integral_diffeomorph"]
theorem integralTopForm_mpullback_diffeomorph {E E' H H' M N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [TopologicalSpace H']
    {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
    [CompactSpace M] [T2Space M] [ConnectedSpace M] [BoundarylessManifold I M]
    [CompactSpace N] [T2Space N] [ConnectedSpace N] [BoundarylessManifold J N] {k : ℕ}
    (o : TauCeti.Manifold.Orientation I M (Fin k)) (o' : TauCeti.Manifold.Orientation J N (Fin k))
    (hk : Module.finrank ℝ E = k) (hk' : Module.finrank ℝ E' = k)
    (ψ : M ≃ₘ^∞⟮I, J⟯ N) (φ₀ : TauCeti.SmoothForm J N ℝ k)
    (h₀ : 0 < TauCeti.integralTopForm o' φ₀.val)
    (h₁ : 0 < TauCeti.integralTopForm o (TauCeti.mpullback I J ψ φ₀.val))
    (φ : TauCeti.SmoothForm J N ℝ k) :
    TauCeti.integralTopForm o (TauCeti.mpullback I J ψ φ.val) =
      TauCeti.integralTopForm o' φ.val := by
  have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
  have : IsManifold J 1 N := .of_le (n := ∞) (by simp)
  obtain ⟨y⟩ := (inferInstance : Nonempty N)
  obtain ⟨x⟩ := (inferInstance : Nonempty M)
  have hint (η : TauCeti.SmoothForm J N ℝ k) : TauCeti.IntegrableTopForm η.val :=
    TauCeti.IsSmoothForm.integrableTopForm (η.isSmoothForm) (isClosed_tsupport _).isCompact
      (Module.finBasisOfFinrankEq ℝ E' hk')
  have hint' (η : TauCeti.SmoothForm I M ℝ k) : TauCeti.IntegrableTopForm η.val :=
    TauCeti.IsSmoothForm.integrableTopForm (η.isSmoothForm) (isClosed_tsupport _).isCompact
      (Module.finBasisOfFinrankEq ℝ E hk)
  have hd (η : TauCeti.SmoothForm J N ℝ k) :
      TauCeti.integralTopForm o (TauCeti.mpullback I J ψ η.val) =
        (TauCeti.degreeAtRegularValue o o' ψ y : ℝ) * TauCeti.integralTopForm o' η.val :=
    TauCeti.integralTopForm_mpullback_eq_degreeAtRegularValue_mul_of_forall_isRegularValue o o'
      (ψ.contMDiff.of_le (by simp)) ψ.toHomeomorph.isProperMap
      (fun z => ψ.isLocalDiffeomorph.isRegularValue (by simp) z) y (hint η)
  have hd' (η : TauCeti.SmoothForm I M ℝ k) :
      TauCeti.integralTopForm o' (TauCeti.mpullback J I ψ.symm η.val) =
        (TauCeti.degreeAtRegularValue o' o ψ.symm x : ℝ) * TauCeti.integralTopForm o η.val :=
    TauCeti.integralTopForm_mpullback_eq_degreeAtRegularValue_mul_of_forall_isRegularValue o' o
      (ψ.symm.contMDiff.of_le (by simp)) ψ.symm.toHomeomorph.isProperMap
      (fun z => ψ.symm.isLocalDiffeomorph.isRegularValue (by simp) z) x (hint' η)
  have hback : TauCeti.mpullback J I ψ.symm (TauCeti.mpullback I J ψ φ₀.val) = φ₀.val := by
    refine (TauCeti.mpullback_comp (ψ.symm.contMDiff.mdifferentiable (by simp))
      (ψ.contMDiff.mdifferentiable (by simp)) φ₀.val).symm.trans ?_
    rw [show (ψ : M → N) ∘ ψ.symm = id from funext ψ.apply_symm_apply]
    exact TauCeti.mpullback_id φ₀.val
  have h2 := hd' (TauCeti.SmoothForm.mpullback ψ ψ.contMDiff φ₀)
  rw [TauCeti.SmoothForm.coe_mpullback, hback, hd φ₀, ← mul_assoc] at h2
  have h3 : (TauCeti.degreeAtRegularValue o' o ψ.symm x : ℝ) *
      (TauCeti.degreeAtRegularValue o o' ψ y : ℝ) = 1 :=
    (mul_eq_right₀ h₀.ne').mp h2.symm
  have h4 : TauCeti.degreeAtRegularValue o' o ψ.symm x *
      TauCeti.degreeAtRegularValue o o' ψ y = 1 := by exact_mod_cast h3
  have h5 : (0 : ℝ) < (TauCeti.degreeAtRegularValue o o' ψ y : ℝ) := by
    rw [hd φ₀] at h₁
    exact (pos_iff_pos_of_mul_pos h₁).mpr h₀
  have h6 : TauCeti.degreeAtRegularValue o o' ψ y = 1 := by
    have h7 : 0 < TauCeti.degreeAtRegularValue o o' ψ y := by exact_mod_cast h5
    exact Int.eq_one_of_mul_eq_one_left h7.le h4
  rw [hd φ, h6, Int.cast_one, one_mul]

end HodgeAtoms
