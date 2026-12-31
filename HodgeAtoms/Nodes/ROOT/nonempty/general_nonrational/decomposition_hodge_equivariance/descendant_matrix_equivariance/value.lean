module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.api
import HodgeAtoms.Nodes.«def».iritani.divisor_shifted_fourier_solution_value.uniqueness
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_matrix_equivariance.raw

public noncomputable section
open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical

namespace HodgeAtoms

local notation "H(" Y ")" => OrdinaryCohomologyRing (ComplexPoint (SmoothProjectiveComplexVariety.over Y)) ℂ

theorem ordinaryFourierSolutionValue_map_isometry (Y : SmoothProjectiveComplexVariety)
    {L K : Type} [AddCommMonoid L] [LinearOrder K] (degree : K → ℤ)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → L)
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    (B : H(Y) ≃ₗ[ℂ] Module.Dual ℂ H(Y))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ → List H(Y) → Module.Dual ℂ H(Y))
    (hin : OrdinaryFundamentalSolutionInputs Y B cor)
    (g : H(Y) ≃ₗ[ℂ] H(Y)) (hB : ∀ x y, B (g x) (g y) = B x y)
    (hc : ∀ d k w y, cor d k (w.map g) (g y) = cor d k w y)
    (hdeg : ∀ (n : ℕ) (x : H(Y)), (∃ c, x = DirectSum.of _ n c) →
      ∃ c, g.symm x = DirectSum.of _ n c)
    (τ : L → (K →₀ ℕ) → H(Y)) (v v' : L → (K →₀ ℕ) → Polynomial H(Y))
    (hv : ∀ l m n, (v' l m).coeff n = g ((v l m).coeff n))
    (out : L → (K →₀ ℕ) → ℤ → H(Y))
    (h : OrdinaryFourierSolutionValue Y degree exponent character τ v out) :
    OrdinaryFourierSolutionValue Y degree exponent character (fun l m => g (τ l m)) v'
      (fun l m z => g (out l m z)) := by
  rw [ordinaryFourierSolutionValue_def_rawTerm] at h ⊢
  obtain ⟨B', cor', hin', hval⟩ := h
  obtain ⟨rfl, rfl⟩ := ordinaryFundamentalSolutionInputs_unique Y B B' cor cor' hin hin'
  refine ⟨B, cor, hin, fun N b deg hb l m z => ?_⟩
  have hb' : ∀ a, ∃ c, b.map g.symm a = DirectSum.of _ (deg a) c := by
    intro a
    rw [Module.Basis.map_apply]
    exact hdeg _ _ (hb a)
  have hterm := funext (ordinaryFourierSolutionRawTerm_map_isometry degree exponent character
    b deg B cor g hB hc τ v v' hv l m z)
  have hs := hval N (b.map g.symm) deg hb' l m z
  dsimp only at hs ⊢
  rw [← hterm]
  refine ⟨hs.1.subset ?_, (congrArg g hs.2).trans (map_finsum g hs.1)⟩
  intro t ht ht0
  exact ht ((congrArg g ht0).trans (map_zero g))

end HodgeAtoms
