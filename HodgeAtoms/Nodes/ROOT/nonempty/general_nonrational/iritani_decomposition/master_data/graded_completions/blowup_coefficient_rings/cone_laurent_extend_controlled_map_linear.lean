module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Ring.Defs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.laurent_graded_completion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_bulk_graded_completion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_tensor_coefficient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_tensor_coefficient_public.quotientTowerCoefficientMatches
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_tensor_coefficient_mem_grade
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_laurent_extend_one_scalar_coordinate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_laurent_target_limit_reconstruction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.cone_tensor_coefficient.quotient_matching.api

@[expose] public section

open scoped TensorProduct

namespace HodgeAtoms.BlowupCoefficientRings

local notation "EvenIdx[" d "]" => {a : {n : ℕ // 0 < n} // Even (d a)}
local notation "OddIdx[" d "]" => {a : {n : ℕ // 0 < n} // Odd (d a)}
local notation "BulkIndex[" d "]" => ((EvenIdx[d] →₀ ℕ) × Finset OddIdx[d])
local notation "BulkPoly[" R ", " d "]" =>
  (MvPolynomial EvenIdx[d] R ⊗[R] ExteriorAlgebra R (OddIdx[d] →₀ R))
local notation "ConePoly[" R ", " S ", " M ", " d "]" =>
  ((S ⊗[R] AddMonoidAlgebra R M) ⊗[R] BulkPoly[R, d])

/-- Construct the degreewise linear extension of a degree-preserving `R`-linear map and match
its finite target Laurent coefficients, for any integer Laurent degrees. -/
@[blueprint "cone_laurent_extend_controlled_map_linear"]
theorem coneLaurentExtendControlledMapLinear
    (R : Type) [CommRing R] (P : Type) [Ring P] [Algebra R P]
    {G : ℤ → Submodule R P} {K : ∀ w : ℤ, ℕ → Submodule R (G w)} {J : ℕ → Ideal P}
    {algG : ∀ c : R, algebraMap R P c ∈ G 0}
    {mulG : ∀ u v (x : G u) (y : G v), (x : P) * y ∈ G (u + v)}
    (src : QuotientComponentProductData G K J algG mulG)
    (degZ degA : ℤ)
    (S : Type) [CommRing S] [Algebra R S] (GS : ℤ → Submodule R S)
    (laur : LaurentCompletionPresentation R degZ degA S GS)
    (d : {a : ℕ // 0 < a} → ℕ)
    (M_tgt : Type) [AddCommMonoid M_tgt] (degTgt : M_tgt →+ ℤ) (wtTgt : M_tgt →+ ℝ)
    (tgt : ConeBulkCompletionData R S GS M_tgt degTgt wtTgt d)
    (hfin_tgt : ∀ B : ℝ, ({q : M_tgt | wtTgt q < B}).Finite)
    (F : P →ₗ[R] ConePoly[R, S, M_tgt, d])
    (hgraded : ∀ (w : ℤ) (a : G w), F a.1 ∈ tgt.grading w)
    (hcontrol : ∀ (w : ℤ) (N M : ℕ), ∃ K₀ : ℕ,
      ∀ (a : G w), a.1 ∈ J K₀ →
      ∀ (j : ℕ) (k : ℤ) (q : M_tgt) (mb : BulkIndex[d]),
        wtTgt q < ((N + 1 : ℕ) : ℝ) → ((∀ a : EvenIdx[d], (a.1.1 ≤ N + 1 → mb.1 a < N + 1) ∧
          (N + 1 < a.1.1 → mb.1 a = 0)) ∧
        (∀ a ∈ mb.2, a.1.1 ≤ N + 1 ∧ 0 < N)) → k < (M : ℤ) →
        laur.1.2.2 j k (coneTensorCoefficient (S := S) d q mb (F a.1)) = 0) :
    ∃ (f : ∀ w : ℤ, (src.quotientTower w).lim →ₗ[R]
        (tgt.quotData.quotientTower w).lim),
      ∀ (w : ℤ) (N j : ℕ) (k : ℤ) (q : M_tgt) (mb : BulkIndex[d]),
        wtTgt q < ((N + 1 : ℕ) : ℝ) → ((∀ a : EvenIdx[d], (a.1.1 ≤ N + 1 → mb.1 a < N + 1) ∧
          (N + 1 < a.1.1 → mb.1 a = 0)) ∧
        (∀ a ∈ mb.2, a.1.1 ≤ N + 1 ∧ 0 < N)) →
        quotientTowerCoefficientMatches src tgt.quotData w (f w) N
          (fun a : G w => laur.1.2.2 j k
            (coneTensorCoefficient (S := S) d q mb (F a.1)))
          (fun b : tgt.grading w => laur.1.2.2 j k
            (coneTensorCoefficient (S := S) d q mb b.1)) := by
  classical
  have key : ∀ (w : ℤ) (q : M_tgt) (mb : BulkIndex[d]),
      ∃ c : (src.quotientTower w).lim →ₗ[R]
          GS (w - degTgt q -
            (CountableSuperPolynomialAlgebra.monomialBidegree d mb).1),
        ∀ (N j : ℕ) (k : ℤ),
          wtTgt q < ((N + 1 : ℕ) : ℝ) →
          ((∀ a : EvenIdx[d], (a.1.1 ≤ N + 1 → mb.1 a < N + 1) ∧
              (N + 1 < a.1.1 → mb.1 a = 0)) ∧
            (∀ a ∈ mb.2, a.1.1 ≤ N + 1 ∧ 0 < N)) →
          ∃ L : ℕ, ∀ (x : (src.quotientTower w).lim) (a : G w),
            (src.quotientTowerLimEquiv w x).1 L = Submodule.Quotient.mk a →
            laur.coefficient j k
                ((c x : GS (w - degTgt q -
                  (CountableSuperPolynomialAlgebra.monomialBidegree d mb).1)) : S) =
              laur.coefficient j k
                (coneTensorCoefficient (S := S) d q mb (F a.1)) := by
    intro w q mb
    by_cases hex : ∃ N₀ : ℕ, wtTgt q < ((N₀ + 1 : ℕ) : ℝ) ∧
        ((∀ a : EvenIdx[d], (a.1.1 ≤ N₀ + 1 → mb.1 a < N₀ + 1) ∧
            (N₀ + 1 < a.1.1 → mb.1 a = 0)) ∧
          (∀ a ∈ mb.2, a.1.1 ≤ N₀ + 1 ∧ 0 < N₀))
    · obtain ⟨N₀, hwt₀, hsurv₀⟩ := hex
      let g : G w →ₗ[R] GS (w - degTgt q -
          (CountableSuperPolynomialAlgebra.monomialBidegree d mb).1) :=
        ((coneTensorCoefficient (S := S) d q mb).comp (F.comp (G w).subtype)).codRestrict
          (GS (w - degTgt q -
            (CountableSuperPolynomialAlgebra.monomialBidegree d mb).1))
          (fun a => coneTensorCoefficient_mem_grade R S GS M_tgt degTgt wtTgt d tgt
            w q mb (F a.1) (hgraded w a))
      have hg_apply : ∀ a : G w,
          ((g a : GS (w - degTgt q -
            (CountableSuperPolynomialAlgebra.monomialBidegree d mb).1)) : S) =
            coneTensorCoefficient (S := S) d q mb (F a.1) := fun a => rfl
      have hg : ∀ M : ℕ, ∃ K₀ : ℕ, ∀ a : G w, a ∈ K w K₀ →
          ∀ (j : ℕ) (k : ℤ), k < (M : ℤ) →
            laur.coefficient j k
              ((g a : GS (w - degTgt q -
                (CountableSuperPolynomialAlgebra.monomialBidegree d mb).1)) : S) = 0 := by
        intro M
        obtain ⟨K₀, hK₀⟩ := hcontrol w N₀ M
        refine ⟨K₀, fun a ha j k hk => ?_⟩
        rw [hg_apply]
        exact hK₀ a ((src.kernel_iff w K₀ a).mp ha) j k q mb hwt₀ hsurv₀ hk
      obtain ⟨c, hc⟩ := coneLaurentExtendOneScalarCoordinate R P src degZ degA S GS laur w
        (w - degTgt q - (CountableSuperPolynomialAlgebra.monomialBidegree d mb).1) g hg
      refine ⟨c, fun N j k _hwt _hsurv => ?_⟩
      obtain ⟨L, hL⟩ := hc (k.toNat + 1)
      refine ⟨L, fun x a ha => ?_⟩
      have hcut : ((laur.degreeEquiv (w - degTgt q -
          (CountableSuperPolynomialAlgebra.monomialBidegree d mb).1)).symm
            (c x - g a)).1 (k.toNat + 1) = 0 := by
        have h1 : (laur.degreeEquiv (w - degTgt q -
            (CountableSuperPolynomialAlgebra.monomialBidegree d mb).1)).symm (c x - g a) =
            (laur.degreeEquiv (w - degTgt q -
              (CountableSuperPolynomialAlgebra.monomialBidegree d mb).1)).symm (c x) -
            (laur.degreeEquiv (w - degTgt q -
              (CountableSuperPolynomialAlgebra.monomialBidegree d mb).1)).symm (g a) :=
          map_sub _ _ _
        have h2 : ((laur.degreeEquiv (w - degTgt q -
            (CountableSuperPolynomialAlgebra.monomialBidegree d mb).1)).symm
              (c x - g a)).1 (k.toNat + 1) =
            ((laur.degreeEquiv (w - degTgt q -
              (CountableSuperPolynomialAlgebra.monomialBidegree d mb).1)).symm
              (c x)).1 (k.toNat + 1) -
            ((laur.degreeEquiv (w - degTgt q -
              (CountableSuperPolynomialAlgebra.monomialBidegree d mb).1)).symm
              (g a)).1 (k.toNat + 1) := by
          rw [h1]
          rfl
        rw [h2, hL x a ha, sub_self]
      have hcoeff := (laur.coordinate_eq_zero_iff (w - degTgt q -
        (CountableSuperPolynomialAlgebra.monomialBidegree d mb).1) (c x - g a)
        (k.toNat + 1)).mp hcut j k (by omega)
      rw [Submodule.coe_sub, map_sub, hg_apply, sub_eq_zero] at hcoeff
      exact hcoeff
    · refine ⟨0, fun N _j _k hwt hsurv => (hex ⟨N, hwt, hsurv⟩).elim⟩
  choose c hc using key
  have hrec := fun w : ℤ => coneLaurentTargetLimitReconstruction R S GS M_tgt degTgt wtTgt d
    tgt hfin_tgt (src.quotientTower w).lim w (c w)
  choose f hf using hrec
  refine ⟨f, fun w N j k q mb hwt hsurv => ?_⟩
  obtain ⟨L, hL⟩ := hc w q mb N j k hwt hsurv
  apply quotientTowerCoefficientMatches_of_level src tgt.quotData w (f w) N
    (fun a : G w => laur.1.2.2 j k
      (coneTensorCoefficient (S := S) d q mb (F a.1)))
    (fun b : tgt.grading w => laur.1.2.2 j k
      (coneTensorCoefficient (S := S) d q mb b.1))
  refine ⟨L, fun x a b ha hb => ?_⟩
  letI : AddCommGroup (tgt.grading w) :=
    @Submodule.addCommGroup R ConePoly[R, S, M_tgt, d] _ _ _ (tgt.grading w)
  letI : Module R (tgt.grading w) :=
    @Submodule.module R ConePoly[R, S, M_tgt, d] _ _ _ (tgt.grading w)
  let p : Submodule R (tgt.grading w) :=
    ((tgt.J N).restrictScalars R).comap (tgt.grading w).subtype
  have hb'' : (tgt.quotData.quotientTowerLimEquiv w (f w x)).1 N =
      (Quotient.mk'' b : _) := by
    rw [hb]
    rfl
  have hb_exp : (tgt.quotData.quotientTowerLimEquiv w (f w x)).1 N =
      @Submodule.Quotient.mk R (tgt.grading w) _
        (@Submodule.addCommGroup R ConePoly[R, S, M_tgt, d] _ _ _ (tgt.grading w))
        (@Submodule.module R ConePoly[R, S, M_tgt, d] _ _ _ (tgt.grading w)) p b := by
    rw [hb'']
    rfl
  have hcoef_b : coneTensorCoefficient (S := S) d q mb b.1 =
      ((c w q mb x : GS (w - degTgt q -
        (CountableSuperPolynomialAlgebra.monomialBidegree d mb).1)) : S) :=
    hf w N q mb hwt hsurv x b hb_exp
  rw [hcoef_b]
  exact hL x a ha

end HodgeAtoms.BlowupCoefficientRings
