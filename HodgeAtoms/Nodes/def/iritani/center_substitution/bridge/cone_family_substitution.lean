module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.twisted_cone_point
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stage_expansion_at_zero
public import HodgeAtoms.Nodes.«def».inverse_equivariant_euler_index.big_j_coefficient
public import HodgeAtoms.Nodes.«def».inverse_equivariant_euler_index.euler_class
public import HodgeAtoms.Nodes.«def».iritani.center_substitution.substitution_kernel
import HodgeAtoms.Nodes.«def».iritani.center_substitution.bridge.cone_point_substitution
import HodgeAtoms.Nodes.«def».iritani.center_substitution.bridge.euler_dual_coeff
import HodgeAtoms.Nodes.«def».iritani.center_substitution.bridge.twist_congr_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.twisted_cone_point.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.euler_normalization.psi_bound
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.stage_supercomm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.kirwan_novikov_landing.ample_energy_nonneg_finite

public section

open CategoryTheory AlgebraicGeometry AlgebraicTopology TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped TensorProduct

namespace HodgeAtoms

open QRR

section degree

variable {H I : Type} [Ring H] [Algebra ℂ H] [Fintype I] (φ : Module.Basis I ℂ H) (deg : I → ℕ)
    (x : LaurentSeries (LaurentPolynomial H)) (N : ℤ)
    (hx : ∀ c k i, φ.repr ((x.coeff c).coeff k) i ≠ 0 → (deg i : ℤ) + 2 * (k - 1) - 2 * c = N)

include hx

/-- In a homogeneous series each power of `z` meets finitely many powers of `λ`. -/
theorem finite_coeff_of_homogeneous (k : ℤ) :
    {c : ℤ | (x.coeff (-c)).coeff k ≠ 0}.Finite := by
  refine ((Set.finite_range fun i : I => (deg i : ℤ)).image fun n : ℤ =>
    (N - n - 2 * (k - 1)) / 2).subset fun c hc => ?_
  obtain ⟨i, hi⟩ : ∃ i, φ.repr ((x.coeff (-c)).coeff k) i ≠ 0 := by
    by_contra h
    push Not at h
    exact hc ((LinearEquiv.map_eq_zero_iff φ.repr).mp (Finsupp.ext h))
  refine ⟨deg i, ⟨i, rfl⟩, ?_⟩
  have := hx (-c) k i hi
  dsimp only
  omega

/-- In a homogeneous series of total degree `-D - n` with `D` even, the parity of a basis vector that
occurs is the parity of `n`. -/
theorem odd_degree_iff_of_homogeneous (D n : ℤ) (hD : Even D) (hN : N = -D - n) (c k : ℤ) (i : I)
    (h : φ.repr ((x.coeff c).coeff k) i ≠ 0) : Odd (deg i) ↔ Odd n := by
  have h1 := hx c k i h
  obtain ⟨w, hw⟩ := hD
  rw [← Int.odd_natCast, Int.odd_iff, Int.odd_iff]
  omega

end degree

/-- The coefficients of a homogeneous point of the inverse-Euler twisted cone of `F`, over the curve
classes of `Y`, are finite sums of coefficients of the twisted big J-function of `F`, with the
substitution of the nonnegative part of the point. -/
theorem twistedConePoint_coeff_eq_substitution (Y F : SmoothProjectiveComplexVariety) {W : Finset ℤ}
    (hW : 0 ∉ W) (V V' : W → FiniteLocallyFreeSheaf F.scheme)
    (hV : ∀ α, Nonempty ((V α).obj ≅ (V' α).obj))
    (A : InvertibleSheaf Y.over.left) (hA : IsAmple Y.over.left A)
    {J Lam I : Type} [LinearOrder J] [AddCommGroup Lam] [Fintype I] [LinearOrder I]
    (degx : J → ℤ) (pos : J → ℕ) (hpos : ∀ n, {j | pos j ≤ n}.Finite) (Eff : AddSubmonoid Lam)
    (hEff : ∀ x ∈ effMonomialCone (BW := J) Eff, {fs : List (Lam × (J →₀ ℕ)) |
      (∀ y ∈ fs, y ∈ effMonomialCone (BW := J) Eff ∧ y ≠ 0) ∧ fs.sum = x}.Finite)
    (coord : effectiveNumericalCurveClasses Y.over.hom →+ Lam) (hcoord : ∀ d, coord d ∈ Eff)
    (hfib : ∀ l, {d | coord d = l}.Finite) (hcoord0 : ∀ d, coord d = 0 → d = 0)
    (emb : effectiveNumericalCurveClasses F.over.hom →+ effectiveNumericalCurveClasses Y.over.hom)
    (hemb : ∀ l, {d | coord (emb d) = l}.Finite)
    (φ : Module.Basis I ℂ (CohomologyRing F)) (deg : I → ℕ)
    (hunit : ∀ i, φ.repr 1 i ≠ 0 → Even (deg i))
    (e : effectiveNumericalCurveClasses Y.over.hom → (J →₀ ℕ) →
      LaurentSeries (LaurentPolynomial (CohomologyRing F)))
    (D : effectiveNumericalCurveClasses Y.over.hom → ℤ) (hD : ∀ d, Even (D d))
    (he : ∀ d m c k i, φ.repr (((e d m).coeff c).coeff k) i ≠ 0 →
      (deg i : ℤ) + 2 * (k - 1) - 2 * c = -D d - m.sum fun j n => (n : ℤ) * degx j)
    (f : ∀ n, EulerLoopStage (energyOnEffectiveNumericalClasses Y.over.hom A) degx pos
      (CohomologyRing F) n)
    (hf : HasInverseLambdaStageCoefficients (energyOnEffectiveNumericalClasses Y.over.hom A) degx
      pos e f)
    (hpt : IsInverseEulerTwistedConePoint F hW V' (novikovDegree Y)
      (energyOnEffectiveNumericalClasses Y.over.hom A) degx pos emb φ deg f)
    (α : I ×ₗ (ℕ ×ₗ ℤ) → TwistSeries (familyTwist degx (effMonomialCone Eff) hEff))
    (hα : ∀ i k c s, (α (toLex (i, toLex (k, c)))).coeff s =
      open scoped Classical in
      if s ∈ (familyTwist degx (effMonomialCone Eff) hEff).K ∧
          (familyTwist degx (effMonomialCone Eff) hEff).good s then
        ∑ d ∈ (hfib s.1).toFinset, φ.repr (((e d s.2).coeff (-c)).coeff (k : ℤ) -
          if d = 0 ∧ s.2 = 0 ∧ k = 1 ∧ c = 0 then 1 else 0) i else 0)
    (hα0 : ∀ b, (α b).coeff 0 = 0)
    (u : effectiveNumericalCurveClasses F.over.hom →
      TwistSeries (familyTwist degx (effMonomialCone Eff) hEff))
    (hu : ∀ d s, (u d).coeff s = open scoped Classical in if s = (coord (emb d), 0) then 1 else 0)
    (s : Lam × (J →₀ ℕ)) (hs : s ∈ (familyTwist degx (effMonomialCone Eff) hEff).K ∧
      (familyTwist degx (effMonomialCone Eff) hEff).good s) (p a : ℤ) :
    ∑ d ∈ (hfib s.1).toFinset, ((e d s.2).coeff (-a)).coeff p =
      ∑ᶠ x : effectiveNumericalCurveClasses F.over.hom × ((I ×ₗ (ℕ ×ₗ ℤ)) →₀ ℕ),
        (u x.1 * superMonomial α x.2).coeff s •
          (twistedBigJCoefficient φ deg (dualVectors F φ) (gradedBundleEquivariantEulerClass F W V)
            (eulerNormalizationTwistedCorrelator F hW V) x.1 x.2 p).coeff a := by
  classical
  obtain ⟨τ, hτc, -, hτ0, hτ, hJ⟩ :=
    (isInverseEulerTwistedConePoint_iff F _ _ _ _ _ _ _ _ _ _).mp hpt
  rw [← eulerNormalizationTwistedCorrelator_congr_iso F hW V V' hV,
    ← equivariantEulerClass_congr_iso F hW V V' hV] at hJ
  exact conePoint_coeff_eq_substitution (energyOnEffectiveNumericalClasses Y.over.hom A) degx pos
    Eff hEff coord hcoord hfib hcoord0
    (fun n => (ampleEnergy_nonneg_and_finite Y.over.hom A hA).2 n) hpos
    (fun d d' => map_add _ d d') (novikovDegree Y) (even_novikovDegree Y) emb hemb
    (eulerNormalizationTwistedCorrelator F hW V)
    (fun q d => ⟨_, fun x b hb =>
      eulerNormalizationTwistedCorrelator_eq_zero_of_sum_gt F hW V q d x b hb⟩)
    φ deg (dualVectors F φ) (gradedBundleEquivariantEulerClass F W V) _
    (fun i c => laurentTensorCoeff_equivariantEulerClass_mul F hW V (dualVectors F φ i) c)
    hunit e (fun d m k => finite_coeff_of_homogeneous φ deg _ _ (he d m) k)
    (fun d m c k i h => odd_degree_iff_of_homogeneous φ deg _ _ (he d m) (D d) _ (hD d) rfl c k i h)
    f τ hf hτc hτ0 hτ hJ α (fun i k c s => by convert hα i k c s) hα0 u hu s hs p a

end HodgeAtoms
