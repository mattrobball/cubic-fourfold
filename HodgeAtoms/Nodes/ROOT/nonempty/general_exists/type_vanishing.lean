module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Topology.Algebra.Module.Alternating.Wedge.AlmostComplexType
public import Mathlib.Analysis.Normed.Operator.Mul
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.smooth_form_type_pq.pointwise_type_pieces
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.projected_differential_laws.degree_vanishing

public section

open Function

namespace HodgeAtoms

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]

/-- A form of type `(p, q)` on a complex vector space of dimension smaller than `p` is zero. -/
theorem isOfType_eq_zero_of_finrank_lt {k p q : ℕ} {φ : V [⋀^Fin k]→L[ℝ] ℂ}
    (h : φ.IsOfType (Complex.I • ContinuousLinearMap.id ℝ V) p q) (hp : Module.finrank ℂ V < p) :
    φ = 0 := by
  obtain rfl := h.add_eq
  have h1 := (isOfType_iff_mem_complexTypeEigenspace V p q φ).1 h
  rw [pointwiseTypePieces_eq_bot_of_excess_degree V _ p q rfl (Or.inl hp), Submodule.mem_bot] at h1
  exact ContinuousAlternatingMap.toAlternatingMap_injective h1

/-- **Type kills the wedge product.** Let `φ` be a form of degree `k + 1` of type
`(k + 1, 0) + (k, 1)` and `ψ` a form of type `(p, p)` on a complex vector space of dimension smaller
than `k + p`. Then `φ ∧ ψ = 0`. -/
@[blueprint "nl_type_kills_wedge"]
theorem pairedWedge_eq_zero_of_type {k l p : ℕ} (hdim : Module.finrank ℂ V < k + p)
    {φ : V [⋀^Fin (k + 1)]→L[ℝ] ℂ}
    (hφ : (Complex.I • ContinuousLinearMap.id ℝ V).alternatingDerivation
        ((Complex.I • ContinuousLinearMap.id ℝ V).alternatingDerivation φ) =
      (2 * k * Complex.I) • (Complex.I • ContinuousLinearMap.id ℝ V).alternatingDerivation φ +
        ((k : ℂ) ^ 2 - 1) • φ)
    {ψ : V [⋀^Fin l]→L[ℝ] ℂ} (hψ : ψ.IsOfType (Complex.I • ContinuousLinearMap.id ℝ V) p p)
    (hμ : Continuous (uncurry fun x y ↦ ContinuousLinearMap.mul ℝ ℂ x y)) :
    ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℂ) hμ φ ψ = 0 := by
  set J : V →L[ℝ] V := Complex.I • ContinuousLinearMap.id ℝ V with hJ
  set w : (V [⋀^Fin (k + 1)]→L[ℝ] ℂ) → V [⋀^Fin (k + 1 + l)]→L[ℝ] ℂ :=
    fun α => ContinuousAlternatingMap.pairedWedge (ContinuousLinearMap.mul ℝ ℂ) hμ α ψ with hw
  have hψ0 : J.alternatingDerivation ψ = 0 := by
    rw [hψ.alternatingDerivation_eq, sub_self, zero_mul]
    ext v
    simp
  have hD (α : V [⋀^Fin (k + 1)]→L[ℝ] ℂ) :
      J.alternatingDerivation (w α) = w (J.alternatingDerivation α) := by
    refine (ContinuousLinearMap.alternatingDerivation_pairedWedge J _ hμ α ψ).trans ?_
    rw [hψ0]
    ext v
    simp [hw, ContinuousAlternatingMap.pairedWedge_apply]
  have hadd (α β : V [⋀^Fin (k + 1)]→L[ℝ] ℂ) : w (α + β) = w α + w β := by
    ext v
    simp [hw]
  have hsmul (c : ℂ) (α : V [⋀^Fin (k + 1)]→L[ℝ] ℂ) : w (c • α) = c • w α := by
    ext v
    simp only [hw, ContinuousAlternatingMap.pairedWedge_apply, _root_.smul_apply, smul_eq_mul,
      ContinuousLinearMap.mul_apply', mul_assoc]
    simp only [← smul_eq_mul (a := c), smul_comm _ c, ← Finset.smul_sum]
  have h2 : J.alternatingDerivation (J.alternatingDerivation (w φ)) =
      (2 * k * Complex.I) • J.alternatingDerivation (w φ) + ((k : ℂ) ^ 2 - 1) • w φ := by
    rw [hD, hD, hφ, hadd, hsmul, hsmul]
  have hl : p + p = l := hψ.add_eq
  have h3 : J.alternatingDerivation (w φ) - ((k - 1 : ℂ) * Complex.I) • w φ = 0 := by
    refine isOfType_eq_zero_of_finrank_lt (p := k + 1 + p) (q := p)
      (ContinuousAlternatingMap.isOfType_iff.2 ⟨by omega, ?_⟩) (by omega)
    rw [map_sub, map_smul, h2, smul_sub, smul_smul]
    push_cast
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    ext v
    simp only [_root_.add_apply, _root_.sub_apply, _root_.smul_apply, smul_eq_mul]
    linear_combination ((((k : ℂ) + 1) * (k - 1)) * w φ v) * hI
  exact isOfType_eq_zero_of_finrank_lt (p := k + p) (q := p + 1)
    (ContinuousAlternatingMap.isOfType_iff.2 ⟨by omega, by
      rw [sub_eq_zero.1 h3]; push_cast; congr 1; ring⟩) hdim

end HodgeAtoms
