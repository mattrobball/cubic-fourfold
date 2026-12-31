module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».singular_chern_character.newton_weighted_homogeneous
public import TauCeti.RingTheory.PowerSeries.ChernCharacter
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.Algebra.Hom.Rat
public import HodgeAtoms.Nodes.«def».qrr_normalized_twist.geometry_public.CohomologyRing
public import HodgeAtoms.Nodes.«def».algebraic_bundle_singular_chern_character
import HodgeAtoms.Nodes.«def».topological_vector_bundle_on_points.api
import HodgeAtoms.Nodes.«def».singular_chern_character.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.bundle_chern_character_api.api

public noncomputable section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped DirectSum
namespace HodgeAtoms
open QRR MvPolynomial

/-- Pairing compatibility for each Chern generator implies compatibility for
the character polynomial, including the exact codimension shift. -/
theorem qrrFlowWeightedPairing {H X : Type*} [Ring H] [Algebra ℚ H]
    [AddCommGroup X] [Module ℚ X] (r : ℕ)
    (A : MvPolynomial (Fin r) ℚ →ₐ[ℚ] Module.End ℚ X)
    (B : MvPolynomial (Fin r) ℚ →ₐ[ℚ] H)
    (P : ℤ → H →ₗ[ℚ] X →ₗ[ℚ] ℂ)
    (h : ∀ (i : Fin r) (m : ℤ) (a : H) (x : X),
      P (m - ((i.val + 1 : ℕ) : ℤ)) a (A (MvPolynomial.X i) x) =
        P m (a * B (MvPolynomial.X i)) x)
    (k : ℕ) (m : ℤ) (a : H) (x : X) :
    P (m - (k : ℤ)) a (A (TauCeti.chernCharacterPolynomial r k) x) =
      P m (a * B (TauCeti.chernCharacterPolynomial r k)) x := by
  let w := fun i : Fin r => i.val + 1
  have mono (d : Fin r →₀ ℕ) (c : ℚ) : ∀ (z : ℤ) (b : H) (y : X),
      P (z - (Finsupp.weight w d : ℕ)) b (A (monomial d c) y) =
      P z (b * B (monomial d c)) y := by
    induction d using Finsupp.induction₂ with
    | zero =>
      intro z b y
      change P _ _ (A (algebraMap ℚ _ c) y) = P _ (b * B (algebraMap ℚ _ c)) _
      rw [map_zero, Nat.cast_zero, sub_zero, A.commutes, B.commutes,
        Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one,
        LinearMap.smul_apply, one_apply_eq_self, map_smul, map_smul, LinearMap.smul_apply]
    | add_single i n d _ _ ih =>
      clear * - ih h
      induction n with
      | zero => simpa using ih
      | succ n hn =>
        intro z b y
        rw [Finsupp.single_add, ← add_assoc,
          map_add, Finsupp.weight_single, one_smul, Nat.cast_add,
          MvPolynomial.monomial_add_single, pow_one, map_mul A, map_mul B, ← mul_assoc]
        rw [show z - ((Finsupp.weight w (d + Finsupp.single i n) : ℕ) + (w i : ℤ)) =
            z - (w i : ℤ) - (Finsupp.weight w (d + Finsupp.single i n) : ℕ) by omega]
        exact (hn (z - (w i : ℤ)) b (A (MvPolynomial.X i) y)).trans
          (h i z (b * B (monomial (d + Finsupp.single i n) c)) y)
  have hpoly (p : MvPolynomial (Fin r) ℚ) (hp : IsWeightedHomogeneous w p k) :
      P (m - (k : ℤ)) a (A p x) = P m (a * B p) x := by
    induction hp using IsWeightedHomogeneous.induction_on with
    | zero => simp
    | add p q _ _ hp hq => simp only [map_add, LinearMap.add_apply, mul_add, hp, hq]
    | monomial d c hd => simpa only [hd] using mono d c m a x
  apply hpoly
  rw [TauCeti.chernCharacterPolynomial_eq_C_mul_newtonMvPolynomial]
  exact (newtonMvPolynomial_isWeightedHomogeneous ℚ r k).C_mul _

/-- The singular Chern classes evaluate the same rational character polynomial. -/
theorem qrrFlowChernEvaluation (F : SmoothProjectiveComplexVariety)
    [Algebra ℚ (CohomologyRing F)]
    (V : FiniteLocallyFreeSheaf F.scheme) (r : ℕ) (hV : ∀ x, V.rank x = r) :
    let V' : FiniteLocallyFreeSheaf.FixedRank F.over.left r :=
      ⟨V, (FiniteLocallyFreeSheaf.isConstantRank_iff V r).mpr hV⟩
    ∃ B : MvPolynomial (Fin r) ℚ →ₐ[ℚ] CohomologyRing F,
      (∀ i : Fin r, B (MvPolynomial.X i) =
        DirectSum.of (cohomologyPart F) (2 * (i.val + 1))
          ((algebraicBundleSingularChernCharacter F.over r V' ℂ).1 (i.val + 1))) ∧
      ∀ k, B (TauCeti.chernCharacterPolynomial r k) = bundleChernCharacter F V k := by
  let : IsIntegral F.scheme := F.isIntegral
  have hr : r = (exists_isConstantRank F V).choose :=
    (hV (Classical.arbitrary F.scheme)).symm.trans
      ((FiniteLocallyFreeSheaf.isConstantRank_iff V _).mp (exists_isConstantRank F V).choose_spec _)
  intro V'
  let a := (exists_topologicalVectorBundleOnPointsAtlas F.over r V').some
  have he := algebraicBundleSingularChernCharacter_eq F.over r V' a ℂ
  have hb (k : ℕ) : bundleChernCharacter F V k =
      DirectSum.of (cohomologyPart F) (2*k)
        ((algebraicBundleSingularChernCharacter F.over r V' ℂ).2 k) := by
    subst r
    rw [bundleChernCharacter_def]
  have hs := singularChernCharacter_snd (ComplexPoint F.over) (Fin r → ℂ)
    (topologicalVectorBundleOnPoints F.over r V' a).Fiber ℂ
  rw [show Module.finrank ℂ (Fin r → ℂ) = r by simp] at hs
  obtain ⟨φ, hφ, hc⟩ := hs
  refine ⟨(φ.toRingHom.comp (MvPolynomial.map (algebraMap ℚ ℂ))).toRatAlgHom, ?_, ?_⟩
  · intro i
    rw [he, RingHom.toRatAlgHom_apply, RingHom.comp_apply, MvPolynomial.map_X]
    exact hφ i
  · intro k
    rw [hb, he]
    exact (hc k).symm
end HodgeAtoms
