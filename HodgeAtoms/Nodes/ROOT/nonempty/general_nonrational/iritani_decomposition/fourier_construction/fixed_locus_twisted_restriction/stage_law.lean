module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.partition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.partition.expansion.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.represented_localization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.coarse_fixed
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cleared_fiber.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.complexPoint_continuousSMul
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.common_lifts
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.capped_decomposition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stage_functional
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.represented_point
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.isogeny_action.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.character_ratio
public noncomputable section
open CategoryTheory
open MonoidalCategory CartesianMonoidalCategory

open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack _root_.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj Bicategory Pseudofunctor.StrongTrans MonoidalCategory TensorProduct Classical

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Laur" => LaurentPolynomial ℂ

/-- The mixed integral on all homogeneous classes in the range of the stage. -/
def bigJFixed_stage_law {n s b : ℕ} {Y B : TopCat}
    (D : FiniteBorelDescendantStage PUnit.{1} n s b Y B)
    (x : Fin n → OrdinaryCohomologyRing Y ℂ)
    (X : AffineEquivariantDMStack ℂ 1) (hX : Nonempty (GeometricPoint X.toStackOver.X))
    (Φ : equivariantChowTotalModule X →+ OrdinaryCohomologyRing B ℂ) : Prop :=
      ∀ (j : ℤ) (hc : X.toStackOver.chowDimension - j < (↑(s+1) : ℤ)),
      let a := mkStandardStablePair (k := ℂ) (r := 1) j X.toStackOver.chowDimension (s+1) hc
      a.mixed (stackActionQuotientForget _ X.stack X.action) = D.M PUnit.unit →
      ∀ (t : ℕ), j + a.pair.dimension - 1 = (t : ℤ) →
      ∀ (u : EquivariantChowGroup X j) (z : rationalChowGroup (D.M PUnit.unit).X (t : ℤ)),
      HEq (equivariantChowEval X j hX a u) z →
      Φ (DirectSum.lof ℚ ℤ (fun i => EquivariantChowGroup X i) j u) =
        bigJFixed_mixed_integral D x t z

/-- The homogeneous testing conditions can be imposed simultaneously. -/
theorem bigJFixed_stage_test_exists {n s b : ℕ} {Y B : TopCat}
    (D : FiniteBorelDescendantStage PUnit.{1} n s b Y B)
    (x : Fin n → OrdinaryCohomologyRing Y ℂ)
    (X : AffineEquivariantDMStack ℂ 1) (hX : Nonempty (GeometricPoint X.toStackOver.X)) :
    ∃ Φ, bigJFixed_stage_law D x X hX Φ :=
  bigJFixed_stage_functional D x X hX

/-- Cancel the common power before passing to ordinary polynomials. -/
theorem bigJFixed_cancel_character (u : ℂ) (m t : ℕ) (q : Polynomial ℂ) (p : Laur)
    (h : (u • (LaurentPolynomial.T 1 : Laur)) ^ m * q.toLaurent =
      LaurentPolynomial.T (↑(m+t) : ℤ) * p) :
    LaurentPolynomial.trunc (LaurentPolynomial.T t * p) = u ^ m • q := by
  have he : (u ^ m • q).toLaurent = LaurentPolynomial.T t * p := by
    apply (LaurentPolynomial.isUnit_T (R := ℂ) m).mul_left_cancel
    rw [smul_pow, LaurentPolynomial.T_pow, mul_one, Nat.cast_add,
      LaurentPolynomial.T_add, mul_assoc, smul_mul_assoc] at h
    rw [← Polynomial.C_mul', Polynomial.toLaurent_C_mul_eq,
      ← LaurentPolynomial.smul_eq_C_mul, mul_smul_comm]
    exact h
  rw [← he, Polynomial.trunc_toLaurent]

/-- Compare a shifted Laurent polynomial with an ordinary finite-stage value. -/
def bigJFixed_shifted_test (s t : ℕ) (term : Laur)
    (v : OrdinaryCohomologyRing (borelApproximation PUnit.{1} s) ℂ) : Prop :=
  borelStageRestriction PUnit.{1} s (Polynomial.aeval (R := ℂ) (borelLambda PUnit ℂ)
    (LaurentPolynomial.trunc (LaurentPolynomial.T t * term))) =
  borelStageRestriction PUnit.{1} s (Polynomial.aeval (R := ℂ) (borelLambda PUnit ℂ)
    (Polynomial.X ^ t)) * v

/-- Sum the shifted fixed evaluations and cancel the nonzero scalar from
the character. No cancellation of the finite-stage hyperplane is needed. -/
theorem bigJFixed_stage_balance {C V W : Type*} [Fintype C] [AddCommGroup V] [AddCommGroup W]
    (s m t : ℕ) (u : ℂˣ) (q : Polynomial ℂ) (term : C → Laur)
    (hq : ((u : ℂ) • (LaurentPolynomial.T 1 : Laur)) ^ m * q.toLaurent =
      LaurentPolynomial.T (↑(m+t) : ℤ) * ∑ c, term c)
    (E : W ≃+ V) (Φ : W →+ OrdinaryCohomologyRing (borelApproximation PUnit.{1} s) ℂ)
    (v : V) (w : C → V)
    (z : OrdinaryCohomologyRing (borelApproximation PUnit.{1} s) ℂ) :
    let ev := fun p : Polynomial ℂ =>
      borelStageRestriction PUnit.{1} s (Polynomial.aeval (R := ℂ) (borelLambda PUnit ℂ) p)
    Φ (E.symm v) = (u : ℂ) ^ m • (ev (Polynomial.X ^ m) * z) →
    (∀ c, bigJFixed_shifted_test s t (term c) (Φ (E.symm (w c)))) →
    v = ∑ c, w c → ev q = ev (Polynomial.X ^ (m+t)) * z := by
  intro ev hv hw h
  change ∀ c, ev (LaurentPolynomial.trunc (LaurentPolynomial.T t * term c)) =
    ev (Polynomial.X ^ t) * Φ (E.symm (w c)) at hw
  have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun c _ => hw c)
  rw [← Finset.mul_sum, ← map_sum Φ, ← map_sum E.symm, ← h, hv, mul_smul_comm, ← mul_assoc] at hsum
  have mul : ev (Polynomial.X ^ t) * ev (Polynomial.X ^ m) = ev (Polynomial.X ^ (m+t)) := by
    unfold ev
    rw [Nat.add_comm m t, pow_add, map_mul, borelStageRestriction_mul]
  rw [mul] at hsum
  apply smul_right_injective _ (pow_ne_zero m u.ne_zero)
  refine Eq.trans ?_ hsum
  unfold ev
  dsimp only
  rw [← map_smul, ← map_smul, ← bigJFixed_cancel_character _ _ _ _ _ hq,
    Finset.mul_sum, map_sum, map_sum, map_sum]

end HodgeAtoms
