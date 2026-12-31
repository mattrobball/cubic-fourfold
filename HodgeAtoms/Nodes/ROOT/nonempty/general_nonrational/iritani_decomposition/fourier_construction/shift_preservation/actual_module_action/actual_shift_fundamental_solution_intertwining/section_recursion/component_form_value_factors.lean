module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.component_form_value_helpers
import HodgeAtoms.Nodes.«def».qrr_normalized_twist.twist_data
import HodgeAtoms.Nodes.«def».qrr_normalized_twist.geometry_public.CohomologyRing.api
import HodgeAtoms.Nodes.change.bf02a1598ebfa9f7b92ec05b.shift_module_action.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.embedOrdinaryToLocalized.api
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.embedOrdinaryToLocalized
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.algebraic_vector_bundle_first_chern_class_eq_determinant

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory TauCeti.AlgebraicGeometry
open scoped TensorProduct BigOperators DirectSum

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false
set_option autoImplicit false
local notation "P" => MvPolynomial Bool ℂ
local notation "A" => HomogeneousParameterLocalization ℂ
-- `ν` is the rational image of a scalar plus a nilpotent class, and specialises at `(c₁, c₂)` to
-- the Euler value of `U` at `a c₁ + c c₂`.
local notation "Fac[" F "," h "," ν "," U "," a "," c "]" =>
  ∃ (nu tau : BorelLoopCohomologyRing (ComplexPoint (SmoothProjectiveComplexVariety.over F)) ℂ)
    (d : MvPolynomial Bool ℂ) (N : ℕ),
    ν = borelLoopToRational (ComplexPoint (SmoothProjectiveComplexVariety.over F)) nu ∧
    nu = algebraMap (MvPolynomial Bool ℂ)
      (BorelLoopCohomologyRing (ComplexPoint (SmoothProjectiveComplexVariety.over F)) ℂ) d + tau ∧
    tau ^ N = 0 ∧ d ≠ 0 ∧ (∃ m : ℕ, d.IsHomogeneous m) ∧
    ∀ c₁ c₂ : ℤ, seidelSpecHom (ComplexPoint (SmoothProjectiveComplexVariety.over F)) h c₁ c₂ nu =
      seidelEulerVal F U (((a * c₁ + c * c₂ : ℤ)) : ℂ)
local notation "Hc[" F "]" => fun n : ℕ =>
  ((TopCat.of (ComplexPoint (SmoothProjectiveComplexVariety.over F))).singularCohomology
    (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type)

/-- Negating `z` and then translating by `k` acts on constant loop classes through a ring
homomorphism of loop cohomology fixing ordinary classes and sending `λ` to `λ - k z`. -/
theorem seidelTranslateFlip_exists (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y]
    [ContinuousSMul ℂˣ Y] (htriv : ∀ (t : ℂˣ) (x : Y), t • x = x) (k : ℤ) (hk : k = -1 ∨ k = 1) :
    ∃ Tk : BorelLoopCohomologyRing Y ℂ →+* BorelLoopCohomologyRing Y ℂ,
      (∀ x : OrdinaryCohomologyRing Y ℂ,
        Tk (Polynomial.C (ordinaryToBorelCohomology Y htriv x)) =
          Polynomial.C (ordinaryToBorelCohomology Y htriv x)) ∧
      Tk (Polynomial.C (borelLambda Y ℂ)) =
        Polynomial.C (borelLambda Y ℂ) - (k : ℂ) • (Polynomial.X : BorelLoopCohomologyRing Y ℂ) ∧
      ∀ b : BorelCohomologyRing Y ℂ,
        localizedBorelTranslate Y htriv k
            (localizedBorelLoopFlip Y (borelLoopToRational Y (Polynomial.C b))) =
          borelLoopToRational Y (Tk (Polynomial.C b)) := by
  have hflip : ∀ b : BorelCohomologyRing Y ℂ,
      localizedBorelLoopFlip Y (borelLoopToRational Y (Polynomial.C b)) =
        borelLoopToRational Y (Polynomial.C b) := fun b => by
    rw [localizedBorelLoopFlip_borelLoopToRational, borelLoopNegateZ_C]
  rcases hk with rfl | rfl
  · refine ⟨borelLoopLambdaTranslate Y htriv, borelLoopLambdaTranslate_C_ordinary Y htriv, ?_,
      fun b => ?_⟩
    · rw [borelLoopLambdaTranslate_C_lambda]
      simp
    · rw [hflip]
      exact borelLoopToRational_localizedBorelTranslate_neg_one _ _ _
  · refine ⟨borelLoopLambdaTranslateNeg Y htriv, borelLoopLambdaTranslateNeg_C_ordinary Y htriv, ?_,
      fun b => ?_⟩
    · rw [borelLoopLambdaTranslateNeg_C_lambda]
      simp
    · rw [hflip]
      exact borelLoopToRational_localizedBorelTranslate_one _ _ _

/-- The inverse of a product of central units is the ring inverse of the product of their values,
and splits as the product of the two ring inverses. -/
theorem seidelCentralUnits_inverse {R : Type} [Ring R] (u v : (Subring.center R)ˣ) :
    ((u * v)⁻¹).val.val = Ring.inverse (u.val.val * v.val.val) ∧
      Ring.inverse (u.val.val * v.val.val) = Ring.inverse u.val.val * Ring.inverse v.val.val := by
  have hu : ∀ w : (Subring.center R)ˣ, Ring.inverse w.val.val = (w⁻¹).val.val := fun w =>
    Ring.inverse_unit (Units.map (Subring.center R).subtype.toMonoidHom w)
  have h : Ring.inverse (u.val.val * v.val.val) = ((u * v)⁻¹).val.val := hu (u * v)
  refine ⟨h.symm, ?_⟩
  rw [h, hu, hu, mul_inv]
  rfl

/-- The unit factor belongs to the zero bundle. -/
theorem seidelFactor_one (F : SmoothProjectiveComplexVariety)
    [MulAction ℂˣ (ComplexPoint F.over)] [ContinuousSMul ℂˣ (ComplexPoint F.over)]
    (htriv : ∀ (t : ℂˣ) (x : ComplexPoint F.over), t • x = x) (a c : ℤ) :
    Fac[F, htriv, (1 : LocalizedBorelLoopCohomology (ComplexPoint F.over) ℂ),
      (FiniteLocallyFreeSheaf.free F.scheme PEmpty), a, c] := by
  refine ⟨1, 0, 1, 1, ?_, by simp, by simp, one_ne_zero,
    ⟨0, MvPolynomial.isHomogeneous_one Bool ℂ⟩, fun c₁ c₂ => ?_⟩
  · rw [borelLoopToRational_apply_one]
    exact Algebra.TensorProduct.one_def
  · rw [map_one, seidelEulerVal_free_pempty]

/-- The factor `-D + a λ + c z` belongs to a bundle whose Euler value at `t` is `t - D`. -/
theorem seidelFactor_line (F : SmoothProjectiveComplexVariety)
    [MulAction ℂˣ (ComplexPoint F.over)] [ContinuousSMul ℂˣ (ComplexPoint F.over)]
    (htriv : ∀ (t : ℂˣ) (x : ComplexPoint F.over), t • x = x)
    (U : FiniteLocallyFreeSheaf F.scheme)
    (x : (TopCat.of (ComplexPoint F.over)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2)
    (hE : ∀ t : ℂ, seidelEulerVal F U t = t • 1 - DirectSum.of Hc[F] 2 x)
    (a c : ℤ) (ha : a ≠ 0) :
    Fac[F, htriv,
      (-(trivialActionLocalizedHom (ComplexPoint F.over) htriv
          ((1 : A) ⊗ₜ[ℂ] (DirectSum.of Hc[F] 2 x : OrdinaryCohomologyRing (ComplexPoint F.over) ℂ))) +
        (a : ℂ) • localizedLambda (ComplexPoint F.over) +
        (c : ℂ) • localizedZ (ComplexPoint F.over)), U, a, c] := by
  set D : OrdinaryCohomologyRing (ComplexPoint F.over) ℂ := DirectSum.of Hc[F] 2 x with hDdef
  have hD : D ^ (2 * TopologicalSpace.dim F.over.left + 1) = 0 := by
    rw [hDdef, DirectSum.ofPow]
    refine HodgeAtoms.QRR.cohomology_eq_zero F _ ?_ _ (DirectSum.of_mem_summand _ _)
    rw [smul_eq_mul]
    omega
  have hs : ∀ (s : ℂ) (p : P),
      algebraMap P (BorelLoopCohomologyRing (ComplexPoint F.over) ℂ) (MvPolynomial.C s * p) =
        s • algebraMap P (BorelLoopCohomologyRing (ComplexPoint F.over) ℂ) p := fun s p => by
    rw [MvPolynomial.C_mul', Algebra.algebraMap_eq_smul_one, smul_assoc,
      ← Algebra.algebraMap_eq_smul_one]
  refine ⟨_, -Polynomial.C (ordinaryToBorelCohomology (ComplexPoint F.over) htriv D),
    MvPolynomial.C (a : ℂ) * MvPolynomial.X true + MvPolynomial.C (c : ℂ) * MvPolynomial.X false,
    2 * TopologicalSpace.dim F.over.left + 1, ?_, rfl, ?_, ?_, ⟨1, ?_⟩, fun c₁ c₂ => ?_⟩
  · rw [map_add, map_add, hs, hs, borelLoopAlgebra_algebraMap_X_true,
      borelLoopAlgebra_algebraMap_X_false, map_add, map_neg, map_smul, map_smul,
      borelLoopToRational_C_ordinary, borelLoopToRational_C_lambda, borelLoopToRational_X]
    abel
  · have h0 : (Polynomial.C (ordinaryToBorelCohomology (ComplexPoint F.over) htriv D)) ^
        (2 * TopologicalSpace.dim F.over.left + 1) = 0 := by
      rw [← Polynomial.C_pow, ← map_pow, hD, map_zero, Polynomial.C_0]
    exact (neg_pow _ _).trans (by rw [h0, mul_zero])
  · apply ne_of_apply_ne (MvPolynomial.eval (fun i : Bool => if i then (1 : ℂ) else 0))
    simpa using ha
  · exact ((MvPolynomial.isHomogeneous_X ℂ true).C_mul _).add
      ((MvPolynomial.isHomogeneous_X ℂ false).C_mul _)
  · rw [map_add, seidelSpecHom_algebraMap, map_neg, seidelSpecHom_C_ordinary, hE,
      ← sub_eq_add_neg]
    congr 2
    simp

/-- The Euler value of a bundle of constant rank `r`, as a sum over `Fin (r + 1)`. -/
theorem seidelEulerVal_fixedRank (F : SmoothProjectiveComplexVariety) (r : ℕ)
    (N : FiniteLocallyFreeSheaf.FixedRank F.scheme r) (t : ℂ) :
    seidelEulerVal F N.1 t = ∑ i : Fin (r + 1), (t ^ (r - i.1)) •
      (DirectSum.of Hc[F] (2 * i.1) ((algebraicBundleSingularChernCharacter F.over r N ℂ).1 i.1) :
        OrdinaryCohomologyRing (ComplexPoint F.over) ℂ) := by
  rw [seidelEulerVal_eq, Fin.sum_univ_eq_sum_range (fun i => (t ^ (r - i)) •
      (DirectSum.of Hc[F] (2 * i) ((algebraicBundleSingularChernCharacter F.over r N ℂ).1 i) :
        OrdinaryCohomologyRing (ComplexPoint F.over) ℂ)) (r + 1)]
  have key : ∀ (s : ℕ) (_ : s = r) (h : FiniteLocallyFreeSheaf.isConstantRank F.scheme s N.1),
      (∑ i ∈ Finset.range (s + 1), (t ^ (s - i)) •
        (DirectSum.of Hc[F] (2 * i)
          ((algebraicBundleSingularChernCharacter F.over s ⟨N.1, h⟩ ℂ).1 i) :
          OrdinaryCohomologyRing (ComplexPoint F.over) ℂ)) =
      ∑ i ∈ Finset.range (r + 1), (t ^ (r - i)) •
        (DirectSum.of Hc[F] (2 * i) ((algebraicBundleSingularChernCharacter F.over r N ℂ).1 i) :
          OrdinaryCohomologyRing (ComplexPoint F.over) ℂ) := by
    rintro s rfl h
    rfl
  exact key _ (N.rank_apply _) _

/-- The Chern polynomial of a bundle at `-λ + c z` belongs to that bundle. -/
theorem seidelFactor_neg (F : SmoothProjectiveComplexVariety)
    [MulAction ℂˣ (ComplexPoint F.over)] [ContinuousSMul ℂˣ (ComplexPoint F.over)]
    (htriv : ∀ (t : ℂˣ) (x : ComplexPoint F.over), t • x = x) (r : ℕ)
    (N : FiniteLocallyFreeSheaf.FixedRank F.scheme r) (c : ℤ) :
    Fac[F, htriv,
      (∑ i : Fin (r + 1), trivialActionLocalizedHom (ComplexPoint F.over) htriv
          ((1 : A) ⊗ₜ[ℂ] (DirectSum.of Hc[F] (2 * i.1)
            ((algebraicBundleSingularChernCharacter F.over r N ℂ).1 i.1) :
            OrdinaryCohomologyRing (ComplexPoint F.over) ℂ)) *
        (-(localizedLambda (ComplexPoint F.over)) +
          (c : ℂ) • localizedZ (ComplexPoint F.over)) ^ (r - i.1)), N.1, (-1), c] := by
  set ch : Fin (r + 1) → OrdinaryCohomologyRing (ComplexPoint F.over) ℂ := fun i =>
    DirectSum.of Hc[F] (2 * i.1)
      ((algebraicBundleSingularChernCharacter F.over r N ℂ).1 i.1) with hch
  have hch0 : ch 0 = 1 := algebraicBundleSingularChernCharacter_zero_term_eq_one F.over r N
  set t : BorelLoopCohomologyRing (ComplexPoint F.over) ℂ :=
    -Polynomial.C (borelLambda (ComplexPoint F.over) ℂ) + (c : ℂ) • Polynomial.X with ht
  set d₀ : P := -MvPolynomial.X true + MvPolynomial.C (c : ℂ) * MvPolynomial.X false with hd₀
  have hdt : algebraMap P (BorelLoopCohomologyRing (ComplexPoint F.over) ℂ) d₀ = t := by
    rw [hd₀, map_add, map_neg, MvPolynomial.C_mul',
      Algebra.algebraMap_eq_smul_one ((c : ℂ) • MvPolynomial.X false), smul_assoc,
      ← Algebra.algebraMap_eq_smul_one, borelLoopAlgebra_algebraMap_X_true,
      borelLoopAlgebra_algebraMap_X_false]
  refine ⟨∑ i : Fin (r + 1), Polynomial.C (ordinaryToBorelCohomology (ComplexPoint F.over)
      htriv (ch i)) * t ^ (r - i.1),
    ∑ i ∈ Finset.univ.erase 0, Polynomial.C (ordinaryToBorelCohomology (ComplexPoint F.over)
      htriv (ch i)) * t ^ (r - i.1), d₀ ^ r,
    TopologicalSpace.dim F.over.left + 1, ?_, ?_, ?_, ?_, ⟨1 * r, ?_⟩, fun c₁ c₂ => ?_⟩
  · rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [borelLoopToRational_mul, borelLoopToRational_pow, borelLoopToRational_C_ordinary, ht,
      map_add, map_neg, borelLoopToRational_C_lambda, map_smul, borelLoopToRational_X]
  · rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin (r + 1))), hch0, map_one,
      Polynomial.C_1, one_mul, map_pow, hdt]
    rfl
  · exact seidelTail_pow_eq_zero F htriv r ch (fun i => ⟨_, rfl⟩) t
  · apply pow_ne_zero
    apply ne_of_apply_ne (MvPolynomial.eval (fun i : Bool => if i then (1 : ℂ) else 0))
    simp [hd₀]
  · exact ((MvPolynomial.isHomogeneous_X ℂ true).neg.add
      ((MvPolynomial.isHomogeneous_X ℂ false).C_mul _)).pow r
  · have hspec : seidelSpecHom (ComplexPoint F.over) htriv c₁ c₂ t =
        (((-1 * c₁ + c * c₂ : ℤ)) : ℂ) • 1 := by
      rw [← hdt, seidelSpecHom_algebraMap]
      congr 1
      simp [hd₀]
    rw [seidelEulerVal_fixedRank, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, seidelSpecHom_C_ordinary, map_pow, hspec, smul_pow, one_pow, mul_smul_comm,
      mul_one]

/-- The normal Chern factor of weight `-1` in terms of the trivial-action presentation. -/
theorem seidelNormalFactorZNeg_eq (Y : Type) [TopologicalSpace Y] (r : ℕ)
    (ch : Fin (r + 1) → OrdinaryCohomologyRing Y ℂ) (c : ℤ) :
    letI : MulAction ℂˣ Y := Action.instMulAction (Action.trivial (V := Type) ℂˣ Y)
    letI : ContinuousSMul ℂˣ Y := trivialTorusAction_continuousSMul Y
    masterNormalFactorZNeg Y r ch c =
      ∑ i : Fin (r + 1), trivialActionLocalizedHom Y (fun _ _ => rfl) ((1 : A) ⊗ₜ[ℂ] ch i) *
        (-(localizedLambda Y) + (c : ℂ) • localizedZ Y) ^ (r - i.1) :=
  (embedOrdinaryToLocalized_spec.2.1 Y r ch c).trans
    (Finset.sum_congr rfl fun i _ => congrArg (· * _) (embedOrdinaryToLocalized_spec.1 Y (ch i)))

end HodgeAtoms
