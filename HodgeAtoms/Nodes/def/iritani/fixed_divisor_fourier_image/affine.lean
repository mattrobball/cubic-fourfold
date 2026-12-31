module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_fourier_image
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.localizedZ
import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_fourier_image.api
import HodgeAtoms.Nodes.«def».iritani.regular_fixed_divisor_kirwan_value.api
import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_borel_laurent_evaluation.api
import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_borel_laurent_evaluation.translation
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.localizedZ.api
import TauCeti.Algebra.Polynomial.Laurent.Coeff

public noncomputable section

open CategoryTheory

namespace HodgeAtoms

set_option cleanup.letToHave false

/-- On a fixed component with trivial torus action, a fixed-divisor Fourier image is
stable under affine multiplication of the input family: multiplying mode `d, m` by
`θ • z + x + c • λ` (with `θ` shifted by `c • k` along the step lattice, and the mode
index pulled back along `σ`) transforms the output by the corresponding formulas with
`θ'`, `n - 1`, and the substituted point class `x + c • pt`. The same normal units work;
each mode is multiplied by the affine polynomial whose evaluation at `λ` is the
`(-k)`-translate of the affine factor. -/
theorem fixedDivisorFourierImage_affine (F : Type) [TopologicalSpace F]
    {D L M M' : Type} [AddCommGroup L] (coord : D → L) (step : L) (base : Bool) :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    let B := LocalizedBorelLoopCohomology F ℂ
    let A := LaurentPolynomial (OrdinaryCohomologyRing F ℂ)
    ∀ (pt : OrdinaryCohomologyRing F ℂ) (point : Subalgebra.center ℂ A)
      (normal : ℤ → B) (f : D → M → B) (out : L → M → ℤ → OrdinaryCohomologyRing F ℂ),
      point.val = LaurentPolynomial.C pt →
      FixedDivisorFourierImage F coord step base point normal f out →
      ∀ (σ : M' → M) (x : M' → OrdinaryCohomologyRing F ℂ) (c : M' → ℂ)
        (θ : D → M' → ℂ) (θ' : L → M' → ℂ),
        (∀ d (k : ℤ) m, θ' (coord d + k • step) m = θ d m + c m * (k : ℂ)) →
        FixedDivisorFourierImage F coord step base point normal
          (fun d m => (θ d m • localizedZ F + embedOrdinaryToLocalized F (x m) +
            c m • localizedLambda F) * f d (σ m))
          (fun l m n => θ' l m • out l (σ m) (n - 1) + (x m + c m • pt) * out l (σ m) n) := by
  let : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  let : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  intro B A pt point normal f out hpt himage σ x c θ θ' hθ'
  classical
  obtain ⟨units, mode, hunits, hmode, hout⟩ :=
    (fixedDivisorFourierImage_def F coord step base point normal f out).mp himage
  -- The evaluation sends `T 1` to the localized loop variable `z`.
  have hevT : fixedDivisorBorelLaurentEvaluation F (LaurentPolynomial.T (1 : ℤ)) =
      localizedZ F := by
    have h := (fixedDivisorBorelLaurentEvaluation_spec F).2.2 1
    simp only [Nat.cast_one, pow_one] at h
    exact h.trans (localizedZ_def F).symm
  -- The `ℂ`-algebra structure on Laurent polynomials factors through `C`.
  have halgA : ∀ c : ℂ, algebraMap ℂ (LaurentPolynomial (OrdinaryCohomologyRing F ℂ)) c =
      LaurentPolynomial.C (algebraMap ℂ (OrdinaryCohomologyRing F ℂ) c) := by
    intro c
    rfl
  -- The evaluation is `ℂ`-linear on the nose, through the algebra maps.
  have hev_alg : ∀ c : ℂ, fixedDivisorBorelLaurentEvaluation F
      (algebraMap ℂ (LaurentPolynomial (OrdinaryCohomologyRing F ℂ)) c) =
      algebraMap ℂ (LocalizedBorelLoopCohomology F ℂ) c := by
    intro c
    rw [halgA, (fixedDivisorBorelLaurentEvaluation_spec F).1]
    exact AlgHom.commutes _ _
  have hev_smul : ∀ (c : ℂ) (a : LaurentPolynomial (OrdinaryCohomologyRing F ℂ)),
      fixedDivisorBorelLaurentEvaluation F (c • a) =
        c • fixedDivisorBorelLaurentEvaluation F a := by
    intro c a
    rw [Algebra.smul_def, map_mul, hev_alg]
    exact (Algebra.smul_def c _).symm
  -- Translation by `-k` of the affine factor is the affine polynomial with
  -- `θ`-coefficient shifted by `c • k`, evaluated at `λ`.
  have htr_aff : ∀ (d : D) (m : M') (k : ℤ),
      localizedBorelTranslate F (fun _ _ => rfl) (-k)
          (θ d m • localizedZ F + embedOrdinaryToLocalized F (x m) +
            c m • localizedLambda F) =
        (θ d m + c m * (k : ℂ)) • localizedZ F + embedOrdinaryToLocalized F (x m) +
          c m • localizedLambda F := by
    intro d m k
    have htr := localizedBorelTranslate_fixedDivisorBorelLaurentEvaluation F (-k)
    have hfix : ∀ a : LaurentPolynomial (OrdinaryCohomologyRing F ℂ),
        localizedBorelTranslate F (fun _ _ => rfl) (-k)
          (fixedDivisorBorelLaurentEvaluation F a) =
          fixedDivisorBorelLaurentEvaluation F a := htr.1
    have hzfix : localizedBorelTranslate F (fun _ _ => rfl) (-k) (localizedZ F) =
        localizedZ F := by
      rw [← hevT]
      exact hfix _
    have hembfix : localizedBorelTranslate F (fun _ _ => rfl) (-k)
        (embedOrdinaryToLocalized F (x m)) = embedOrdinaryToLocalized F (x m) := by
      rw [← (fixedDivisorBorelLaurentEvaluation_spec F).1]
      exact hfix _
    have hsmul1 : localizedBorelTranslate F (fun _ _ => rfl) (-k)
        (θ d m • localizedZ F) =
        θ d m • localizedBorelTranslate F (fun _ _ => rfl) (-k) (localizedZ F) :=
      map_smul _ _ _
    have hsmul2 : localizedBorelTranslate F (fun _ _ => rfl) (-k)
        (c m • localizedLambda F) =
        c m • localizedBorelTranslate F (fun _ _ => rfl) (-k) (localizedLambda F) :=
      map_smul _ _ _
    rw [map_add, map_add, hsmul1, hsmul2, htr.2, hzfix, hembfix]
    push_cast
    module
  -- Scalar multiplication by a complex number on the polynomial generator.
  have hsmulX : ∀ c : ℂ, (c • Polynomial.X :
        Polynomial (LaurentPolynomial (OrdinaryCohomologyRing F ℂ))) =
      (algebraMap ℂ (LaurentPolynomial (OrdinaryCohomologyRing F ℂ)) c) • Polynomial.X := by
    intro c
    rw [Algebra.smul_def, Polynomial.smul_eq_C_mul, Polynomial.algebraMap_apply]
  -- Evaluation at `λ` of the affine polynomial is the `(-k)`-translate of the
  -- affine factor.
  have hqeval₂ : ∀ (d : D) (m : M') (k : ℤ),
      (Polynomial.C ((θ d m + c m * (k : ℂ)) • LaurentPolynomial.T 1 +
          LaurentPolynomial.C (x m)) + c m • Polynomial.X).eval₂
          (fixedDivisorBorelLaurentEvaluation F) (localizedLambda F) =
        localizedBorelTranslate F (fun _ _ => rfl) (-k)
          (θ d m • localizedZ F + embedOrdinaryToLocalized F (x m) +
            c m • localizedLambda F) := by
    intro d m k
    rw [htr_aff, Polynomial.eval₂_add, Polynomial.eval₂_C, map_add, hev_smul, hevT,
      (fixedDivisorBorelLaurentEvaluation_spec F).1, hsmulX, Polynomial.eval₂_smul, hev_alg,
      Polynomial.eval₂_X, ← Algebra.smul_def]
  -- Substituting the point gives the coefficient operator, and its `n`-th
  -- Laurent coefficient is the shifted affine combination.
  have hcoeff : ∀ (d : D) (m : M') (k : ℤ) (n : ℤ),
      (((Polynomial.C ((θ d m + c m * (k : ℂ)) • LaurentPolynomial.T 1 +
            LaurentPolynomial.C (x m)) + c m • Polynomial.X).eval point.val) *
          mode d (σ m) k).coeff n =
        (θ d m + c m * (k : ℂ)) • (mode d (σ m) k).coeff (n - 1) +
          (x m + c m • pt) * (mode d (σ m) k).coeff n := by
    intro d m k n
    have hevalpt : (Polynomial.C ((θ d m + c m * (k : ℂ)) • LaurentPolynomial.T 1 +
          LaurentPolynomial.C (x m)) + c m • Polynomial.X).eval point.val =
        (θ d m + c m * (k : ℂ)) • LaurentPolynomial.T 1 +
          LaurentPolynomial.C (x m + c m • pt) := by
      have hev : ∀ p : Polynomial (LaurentPolynomial (OrdinaryCohomologyRing F ℂ)),
          p.eval point.val = p.eval₂ (RingHom.id _) point.val := fun p => rfl
      rw [hev, Polynomial.eval₂_add, Polynomial.eval₂_C, hsmulX, Polynomial.eval₂_smul,
        Polynomial.eval₂_X]
      show (θ d m + c m * (k : ℂ)) • LaurentPolynomial.T 1 + LaurentPolynomial.C (x m) +
          algebraMap ℂ (LaurentPolynomial (OrdinaryCohomologyRing F ℂ)) (c m) * point.val =
        (θ d m + c m * (k : ℂ)) • LaurentPolynomial.T 1 +
          LaurentPolynomial.C (x m + c m • pt)
      rw [hpt, halgA, ← map_mul LaurentPolynomial.C, ← Algebra.smul_def, add_assoc,
        ← map_add LaurentPolynomial.C]
    rw [hevalpt, add_mul]
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, smul_mul_assoc,
      AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, LaurentPolynomial.T_mul,
      LaurentPolynomial.coeff_mul_T, LaurentPolynomial.coeff_C_mul]
  -- Each new mode is regular: the Chern multiplier is central, so the affine
  -- evaluation factor moves next to the old mode, and the polynomial-multiplication
  -- lemma applies.
  have hreg : ∀ (d : D) (m : M') (k : ℤ),
      RegularFixedDivisorKirwanValue F point
        ((iritaniChernMultiplier (R := Subring.center (LocalizedBorelLoopCohomology F ℂ))
            units (if base then -k else k)).1.1 *
          localizedBorelTranslate F (fun _ _ => rfl) (-k)
            ((θ d m • localizedZ F + embedOrdinaryToLocalized F (x m) +
              c m • localizedLambda F) * f d (σ m)))
        (((Polynomial.C ((θ d m + c m * (k : ℂ)) • LaurentPolynomial.T 1 +
              LaurentPolynomial.C (x m)) + c m • Polynomial.X).eval point.val) *
          mode d (σ m) k) := by
    intro d m k
    have hchernmem : ((iritaniChernMultiplier (R := Subring.center
          (LocalizedBorelLoopCohomology F ℂ)) units
          (if base then -k else k)).1.1) ∈
        Subring.center (LocalizedBorelLoopCohomology F ℂ) :=
      (iritaniChernMultiplier (R := Subring.center (LocalizedBorelLoopCohomology F ℂ))
        units (if base then -k else k)).1.property
    have hchern : ∀ b : LocalizedBorelLoopCohomology F ℂ,
        Commute ((iritaniChernMultiplier (R := Subring.center
          (LocalizedBorelLoopCohomology F ℂ)) units (if base then -k else k)).1.1) b := by
      intro b
      exact (Subring.mem_center_iff.mp hchernmem b).symm
    have harg : (iritaniChernMultiplier (R := Subring.center
          (LocalizedBorelLoopCohomology F ℂ)) units (if base then -k else k)).1.1 *
        localizedBorelTranslate F (fun _ _ => rfl) (-k)
          ((θ d m • localizedZ F + embedOrdinaryToLocalized F (x m) +
            c m • localizedLambda F) * f d (σ m)) =
        (Polynomial.C ((θ d m + c m * (k : ℂ)) • LaurentPolynomial.T 1 +
            LaurentPolynomial.C (x m)) + c m • Polynomial.X).eval₂
            (fixedDivisorBorelLaurentEvaluation F) (localizedLambda F) *
          ((iritaniChernMultiplier (R := Subring.center (LocalizedBorelLoopCohomology F ℂ))
              units (if base then -k else k)).1.1 *
            localizedBorelTranslate F (fun _ _ => rfl) (-k) (f d (σ m))) := by
      rw [map_mul, ← hqeval₂, ← mul_assoc, (hchern _).eq, mul_assoc]
    rw [harg]
    exact regularFixedDivisorKirwanValue_eval₂_mul F point _ (hmode d (σ m) k)
  -- Assemble: same units, new modes as above, and the fiber sums by the
  -- coefficient computation.
  apply (fixedDivisorFourierImage_def F coord step base point normal _ _).mpr
  refine ⟨units, fun d m k =>
    ((Polynomial.C ((θ d m + c m * (k : ℂ)) • LaurentPolynomial.T 1 +
        LaurentPolynomial.C (x m)) + c m • Polynomial.X).eval point.val) *
      mode d (σ m) k, hunits, fun d m k => hreg d m k, ?_⟩
  intro l m n
  obtain ⟨hfin1, hout1⟩ := hout l (σ m) (n - 1)
  obtain ⟨hfin2, hout2⟩ := hout l (σ m) n
  dsimp only at hfin1 hout1 hfin2 hout2 ⊢
  have hterm : ∀ u : D × ℤ,
      (if coord u.1 + u.2 • step = l then
        (((Polynomial.C ((θ u.1 m + c m * (u.2 : ℂ)) • LaurentPolynomial.T 1 +
            LaurentPolynomial.C (x m)) + c m • Polynomial.X).eval point.val) *
          mode u.1 (σ m) u.2).coeff n else 0) =
      θ' l m • (if coord u.1 + u.2 • step = l then (mode u.1 (σ m) u.2).coeff (n - 1) else 0) +
        (x m + c m • pt) *
          (if coord u.1 + u.2 • step = l then (mode u.1 (σ m) u.2).coeff n else 0) := by
    intro ⟨d, k⟩
    by_cases hu : coord d + k • step = l
    · have hθu := hθ' d k m
      rw [hu] at hθu
      rw [if_pos hu, if_pos hu, if_pos hu, hcoeff, hθu]
    · rw [if_neg hu, if_neg hu, if_neg hu]
      simp
  have hfin1' : Function.HasFiniteSupport (fun u : D × ℤ => θ' l m •
      (if coord u.1 + u.2 • step = l then (mode u.1 (σ m) u.2).coeff (n - 1) else 0)) := by
    apply hfin1.subset
    intro u hu
    simp only [Function.mem_support] at hu ⊢
    exact fun h0 => hu (by rw [h0]; exact smul_zero _)
  have hfin2' : Function.HasFiniteSupport (fun u : D × ℤ => (x m + c m • pt) *
      (if coord u.1 + u.2 • step = l then (mode u.1 (σ m) u.2).coeff n else 0)) := by
    apply hfin2.subset
    intro u hu
    simp only [Function.mem_support] at hu ⊢
    exact fun h0 => hu (by rw [h0]; exact mul_zero _)
  constructor
  · apply Set.Finite.subset (hfin1.union hfin2)
    intro u hu
    simp only [Function.mem_support, Set.mem_union] at hu ⊢
    rw [hterm u] at hu
    by_contra hcon
    push_neg at hcon
    exact hu (by rw [hcon.1, hcon.2]; simp)
  · rw [hout1, hout2, smul_finsum' _ hfin1, mul_finsum' _ _ hfin2, finsum_congr hterm,
      finsum_add_distrib hfin1' hfin2']

end HodgeAtoms
