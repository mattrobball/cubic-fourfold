module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.finite_support
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.kirwan_novikov_landing.ample_energy_nonneg_finite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.psi_bound
import HodgeAtoms.Nodes.«def».iritani.center_substitution.bridge.term_vanish

public noncomputable section
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
open scoped TensorProduct
namespace HodgeAtoms
open QRR

/-- At each ambient Euler stage the inverse Euler twisted J terms of a closed smooth projective subvariety have finite support when the Novikov exponents are pushed to the ambient variety, the ambient energy is ample, and the input is compatible and zero at stage zero. -/
theorem fixedEulerJTerm_finite_support (F : SmoothProjectiveComplexVariety)
    (Y : SmoothProjectiveComplexVariety) (i : F.over ⟶ Y.over) [IsClosedImmersion i.left]
    (𝒜 : InvertibleSheaf Y.over.left) (h𝒜 : IsAmple Y.over.left 𝒜)
    {J : Type} [LinearOrder J] (pos : J → ℕ) (degx : J → ℤ)
    (W : Finset ℤ) (hW : 0 ∉ W) (V : W → FiniteLocallyFreeSheaf F.scheme)
    {I : Type} [Fintype I] [DecidableEq I] (φ : Module.Basis I ℂ (CohomologyRing F))
    (deg : I → ℕ)
    (t : ∀ n, EulerLoopStage (energyOnEffectiveNumericalClasses Y.over.hom 𝒜) degx pos
      (CohomologyRing F) n)
    (ht_compat : ∀ n,
      eulerLoopTransition (energyOnEffectiveNumericalClasses Y.over.hom 𝒜) degx pos
        (CohomologyRing F) n (t (n + 1)) = t n)
    (ht_zero : t 0 = 0) (n : ℕ) :
    let Γ := effectiveNumericalCurveClasses F.over.hom
    let ω := energyOnEffectiveNumericalClasses Y.over.hom 𝒜
    let emb := numericalInclusionPushforward (Z := F) (Y := Y) i.left (Over.w i)
    {a ∈ JIndex Γ I | eulerJTerm (novikovDegree Y) ω degx pos emb
      (eulerNormalizationTwistedCorrelator F hW V) φ deg
      (fun j => equivariantEulerClass F hW V * (1 ⊗ₜ[ℂ] dualVectors F φ j))
      (fun _ => 1) n (t n) a ≠ 0}.Finite := by
  classical
  intro Γ ω emb
  refine eulerJTerm_finite_support (novikovDegree Y) ω degx pos emb
    (eulerNormalizationTwistedCorrelator F hW V) φ deg
    (fun j => equivariantEulerClass F hW V * (1 ⊗ₜ[ℂ] dualVectors F φ j))
    (fun _ => 1) t ht_compat ht_zero (map_add ω) ?_ n
    (fun m d => ∑ β ∈ (representedStableMapHomologyClasses_finite F d).toFinset,
      (Stack.gwVirtualDimension F (m + 1) β).toNat) ?_
  · intro m
    exact ((ampleEnergy_nonneg_and_finite Y.over.hom 𝒜 h𝒜).2 ((m + 1 : ℕ) : ℝ)).preimage'
      (f := emb) (fun d _ => finitePushforwardFibers (Z := F) (Y := Y) i.left (Over.w i) d)
  · intro m d k j k₀ h
    apply eulerJTerm_eq_zero_of_corr
    intro x
    apply eulerNormalizationTwistedCorrelator_eq_zero_of_sum_gt
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    exact h

end HodgeAtoms
