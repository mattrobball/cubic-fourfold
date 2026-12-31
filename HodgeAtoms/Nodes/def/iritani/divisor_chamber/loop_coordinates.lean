module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.center_substitution.center_convergent
public import HodgeAtoms.Nodes.«def».iritani.center_substitution.bridge.cone_family_substitution
public import HodgeAtoms.Nodes.«def».iritani.divisor_transform.transform
public import HodgeAtoms.Nodes.«def».iritani.fourier_chart_factors
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.center_qrr_negative.result
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.geometry
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value
public import HodgeAtoms.Nodes.«def».iritani.divisor_transform.scalar_del
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.center_qrr_negative.input
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.center_qrr_negative.completed
import HodgeAtoms.Nodes.«def».qrr_normalized_twist.j_membership
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.ordinary_j_displacement
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.cone_coordinates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.definitions.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.actual_ample_energy_on_effective_numerical_classes.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.smooth_projective_grothendieck_projective_compatibility
import Mathlib.Tactic
public section
open CategoryTheory AlgebraicGeometry AlgebraicTopology TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical LaurentPolynomial TensorProduct DirectSum
namespace HodgeAtoms
open QRR
variable (Y : SmoothProjectiveComplexVariety)
local notation "HC" => OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ

/-- A fixed monomial of the ordinary completed J-function stabilizes simultaneously in
all loop modes to a Laurent polynomial, with the dilaton power removed. -/
theorem loopLaurentCoordinates
    (𝒜 : InvertibleSheaf Y.over.left) (h𝒜 : IsAmple Y.over.left 𝒜)
    {J : Type} [LinearOrder J] [Fintype J] (pos : J → ℕ) (hpos : StrictMono pos) (w : J → ℤ)
    {r : ℕ} [NeZero r] (φ : Module.Basis (Fin r) ℂ HC) (degree : Fin r → ℕ)
    (hφ : ∀ i, φ i ∈ DirectSum.summand ℂ (cohomologyPart Y) (degree i))
    (u : (qrrAdmissibleCompletion Y 𝒜 h𝒜 pos hpos w).admissibleInputs)
    (i : PolyIndex (effectiveNumericalCurveClasses Y.over.hom) w) :
    let D := effectiveNumericalCurveClasses Y.over.hom
    let ω := energyOnEffectiveNumericalClasses Y.over.hom 𝒜
    let ord := qrrNormalizedTwist Y 𝒜 h𝒜 pos hpos w ∅ (Finset.notMem_empty 0)
      (fun α => False.elim (Finset.notMem_empty α.1 α.2))
    let P := ord.jFunction φ degree hφ u
    ∃ y : LaurentPolynomial HC, ∃ N : ℕ, ∀ n ≥ N, ∀ (k : ℤ) (b : Fin r) (v : Poly D w),
      Ideal.Quotient.mk (filtration ω w pos n) v = loopCoord ω w pos φ n k b (P.1 n) →
      (polyBasis D w).repr v i = φ.repr (y.coeff (k-1)) b := by
  intro D ω ord P
  have hω0 : ∀ d : D, 0 ≤ ω d := by
    intro d
    by_cases hd : d = 0
    · subst d
      exact le_of_eq (map_zero ω).symm
    · exact le_of_lt (positiveEnergyOnEffectiveNumericalClasses Y 𝒜
        (smoothProjectiveComplexVariety_isGrothendieckProjective Y) h𝒜 d hd)
  obtain ⟨A,⟨N,hN⟩,_⟩ := existsUnique_coefficientRing_coordinate (novikovDegree Y) ω w pos
    (fun d e => map_add ω d e) hω0 i
  let c (k : ℤ) (b : Fin r) := A (qrrLoopCoeffFamily Y 𝒜 pos w φ degree hφ P k b)
  let z (p : ℤ) := φ.equivFun.symm (c (p+1))
  have hc (n : ℕ) (hn : n ≥ N) (k : ℤ) (b : Fin r) (v : Poly D w)
      (hv : Ideal.Quotient.mk (filtration ω w pos n) v = loopCoord ω w pos φ n k b (P.1 n)) :
      (polyBasis D w).repr v i = c k b := by
    symm
    apply hN n hn
    rw [stageProjection_qrrLoopCoeffFamily,hv,loopCoord_def]
  have hmem : P.1 ∈ loopDegree (novikovDegree Y) ω w pos (cohomologyPart Y) 2 := by
    unfold P ord
    rw [qrrNormalizedTwist_jFunction_val]
    exact jFamily_mem Y 𝒜 h𝒜 pos hpos w (Finset.notMem_empty 0)
      (fun α => False.elim (Finset.notMem_empty α.1 α.2)) φ degree hφ u.1 u.2
  have hy := ((mem_loopDegree_iff (novikovDegree Y) ω w pos (cohomologyPart Y) 2 P.1).mp hmem).2 N
  have hfin : (Function.support z).Finite := by
    have h := Set.finite_iUnion (fun b => loopCoord_finite_modes Y 𝒜 h𝒜 pos hpos w φ degree hφ N (P.1 N) hy b)
    apply (h.preimage (show Set.InjOn (fun p : ℤ => p+1) _ from
      (show Function.Injective (fun p : ℤ => p+1) from fun _ _ h => add_right_cancel h).injOn)).subset
    intro p hp
    by_contra hn
    apply hp
    have hz : c (p+1) = 0 := by
      funext b
      have h0 : loopCoord ω w pos φ N (p+1) b (P.1 N) = 0 :=
        Classical.byContradiction fun hne => hn (Set.mem_iUnion.mpr ⟨b,hne⟩)
      rw [← hc N le_rfl (p+1) b 0 (by rw [map_zero,h0]),map_zero]
      rfl
    unfold z
    rw [hz,map_zero]
  refine ⟨AddMonoidAlgebra.ofCoeff (Finsupp.ofSupportFinite z hfin),N,?_⟩
  intro n hn k b v hv
  rw [hc n hn k b v hv]
  change c k b = φ.equivFun (z (k-1)) b
  unfold z
  rw [sub_add_cancel,LinearEquiv.apply_symm_apply]
end HodgeAtoms
