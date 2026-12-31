module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.fundamental_solution_tangent_coefficient
public import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_borel_partial_fractions
public import HodgeAtoms.Nodes.«def».iritani.fixed_divisor_borel_laurent_evaluation
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.localizedZ
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.ordinaryToBorelCohomology
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda
public import HodgeAtoms.Nodes.change.borel_loop_expansion_at_infinity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.blowup_fixed_divisor_shifted_pole_module.normal_recurrence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_divisor_formal_matching.blowup_fixed_divisor_shifted_pole_module.tangent_recurrence
import Mathlib.Data.Finset.Prod
import Mathlib.Data.List.Permutation
import Mathlib.Algebra.Polynomial.Eval.Coeff

public section

open CategoryTheory

namespace HodgeAtoms

/-- A uniform contact relation on each finite collection of degree and
insertion-count pairs gives partial fractions for the full restricted tangent coefficient. -/
theorem tangent_partialFractions_of_contact_relation
    {A H Δ J I : Type*} [CommRing A] [Algebra ℚ A] [Ring H] [Module A H]
    [AddMonoid Δ] [Finset.HasAntidiagonal Δ] [LinearOrder J]
    (B : H ≃ₗ[A] Module.Dual A H) (bulk : J → H) (odd : J → Bool)
    (cor : Δ → ℕ → List H → Module.Dual A H) (basis : I → H) (basisOdd : I → Bool)
    (p : Δ → (J →₀ ℕ) → ((I × ℕ) →₀ A)) (d : Δ) (m : J →₀ ℕ)
    (hf : ∀ x u y, B (x * u) y = B x (u * y))
    (E : H) (hc : ∀ x, Commute E x)
    (h : ∀ s : Finset (Δ × ℕ), ∃ (l : List ℕ+) (e : ℕ), l.Nodup ∧
      ∀ d' (xs : List H), (d', xs.length) ∈ s → ∀ (q : ℕ) (b : H),
      ((l.map (fun k => Polynomial.C E + k.val • Polynomial.X)).prod * Polynomial.X ^ e).sum
        (fun j c => cor d' (q + j) xs (E * c * b)) = 0)
    (F : Type) [TopologicalSpace F] :
    letI : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
    letI : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
    ∀ (den : ℕ+ → LocalizedBorelLoopCohomology F ℂ) (D : OrdinaryCohomologyRing F ℂ)
      (φ : H →+* BorelCohomologyRing F ℂ),
      φ E = borelLambda F ℂ - ordinaryToBorelCohomology F (fun _ _ => rfl) D →
      (∀ a, a * D = D * a) → (∀ k, IsUnit (den k)) →
      (∀ k, den k = localizedLambda F -
        fixedDivisorBorelLaurentEvaluation F (LaurentPolynomial.C D) +
        (k.val : ℂ) • localizedZ F) →
      ∀ x, BorelLoopExpansionAtInfinity F ℂ x (fun i => φ
        (fundamentalSolutionTangentCoefficient B bulk odd cor basis basisOdd p d m i)) →
        FixedDivisorBorelPartialFractions F den x := by
  classical
  let : MulAction ℂˣ F := Action.instMulAction (Action.trivial (V := Type) ℂˣ F)
  let : ContinuousSMul ℂˣ F := trivialTorusAction_continuousSMul F
  intro den D φ hφ hD hu hd x hx
  let s := ((Finset.antidiagonal d) ×ˢ (Finset.antidiagonal m)).image
    (fun u => (u.1.2, u.2.2.toMultiset.toList.length + 1))
  obtain ⟨l, e, hl, hrel⟩ := h s
  let f : ℕ+ → Polynomial H := fun k => Polynomial.C E + k.val • Polynomial.X
  let P := (l.map f).prod * Polynomial.X ^ e
  have hcentral (j : ℕ) (_ : j ∈ P.support) (y : H) : Commute (E * P.coeff j) y := by
    apply (hc y).mul_left
    have hp : Commute P (Polynomial.C y) := by
      refine Commute.mul_left ?_ ((Polynomial.commute_X _).pow_left e)
      apply Commute.list_prod_left
      intro r hr
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp hr
      exact ((hc y).map Polynomial.C).add_left ((Polynomial.commute_X _).smul_left k.val)
    change P.coeff j * y = y * P.coeff j
    rw [← Polynomial.coeff_mul_C, ← Polynomial.coeff_C_mul, hp.eq]
  have hm (t : List ℕ+) : (t.map f).prod.map φ =
      (t.map (fun k => Polynomial.C (φ E) + k.val • Polynomial.X)).prod := by
    induction t with
    | nil => simp only [List.map_nil, List.prod_nil, Polynomial.map_one]
    | cons k t ih =>
      have hn : (k.val • (Polynomial.X : Polynomial H)).map φ =
          k.val • (Polynomial.X : BorelLoopCohomologyRing F ℂ) := by
        exact (map_nsmul (Polynomial.mapRingHom φ) k.val Polynomial.X).trans
          (congrArg (fun b => k.val • b) (Polynomial.map_X φ))
      rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, Polynomial.map_mul, ih]
      simp only [f, Polynomial.map_add, Polynomial.map_C, hn]
  refine fixedDivisorBorelPartialFractions_of_normal_recurrence F den D hD hu hd l hl e x _ hx ?_
  intro i hi
  have hv := restricted_tangent_normal_recurrence B bulk odd cor basis basisOdd p d m φ E P
    hf hcentral (by
      intro ds hds ms hms t _ q w hw b
      apply hrel
      refine Finset.mem_image.mpr ⟨(ds, ms), Finset.mem_product.mpr ⟨hds, hms⟩, ?_⟩
      have hw' := (List.mem_permutations.mp (List.mem_toFinset.mp hw)).length_eq
      simp only [List.length_cons, List.length_map, hw']) i hi
  unfold P at hv
  rw [Polynomial.map_mul, hm, Polynomial.map_pow, Polynomial.map_X, hφ] at hv
  exact hv

end HodgeAtoms
