module

public import Mathlib.Algebra.Polynomial.Eval.Coeff
public import HodgeAtoms.Nodes.change.virtual_borel_pushforward_degree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_entries_restricted.fixed_class_polynomiality
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_polynomial
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.localized_pairing_ops
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.leading.restriction_compat
import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.ordinaryToBorelCohomology.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.mirror_map_taylor_asymptotics.iritani_blowup_initial_classes_exists

public section
open CategoryTheory AlgebraicTopology.Singular
namespace HodgeAtoms

/-- On an individual mixed cycle, a nonzero even-degree pushforward forces the
last insertion to have the parity of the product of the input monomials. -/
theorem bigJFixed_branch_parity {X Z Y : TopCat} {B : Type} [TopologicalSpace B]
    [T2Space B] (b r : ℕ) [ChartedSpace (Fin (2*b) → ℝ) B] [CompactSpace B]
    (o : TauCeti.HomologicalOrientation B (Fin (2*b) → ℝ) (2*b))
    (p : X ⟶ TopCat.of B) (z : Homology ℂ X (2*r)) (f : X ⟶ Z)
    {m : ℕ} (pr : Fin (m+1) → (Z ⟶ Y)) (e : Fin (m+1) → ℕ)
    (a : ∀ i, ↥(Y.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (e i)))
    (w : Fin m → ℤ) (hw : ∀ i, Even (w i + e i.castSucc))
    (q : ℕ) (h : virtualBorelPushforward ℂ (2*b) (2*r) o p z
      (ordinaryCohomologyPullback ℂ f.hom
        (externalCupProduct ℂ (m+1) pr (fun i => DirectSum.of _ (e i) (a i)))) (2*q) ≠ 0) :
    Even ((∑ i, w i) + (e (Fin.last m) : ℤ)) := by
  have he := Finset.even_sum (s := Finset.univ) (fun i => w i + (e i.castSucc : ℤ))
    (fun i _ => hw i)
  rw [Finset.sum_add_distrib] at he
  obtain ⟨u, hu⟩ := he
  by_contra hodd
  apply h
  apply virtualBorelPushforward_component_eq_zero
  intro j hj hdeg
  let x := externalCupProduct ℂ (m+1) pr (fun i => DirectSum.of _ (e i) (a i))
  have hx : DirectSum.of _ (∑ i, e i) (x (∑ i, e i)) = x := by
    apply DirectSum.ext
    intro l
    by_cases hl : l = ∑ i, e i
    · subst l
      exact DirectSum.of_eq_same _ _
    · rw [DirectSum.of_eq_of_ne _ _ _ hl]
      exact (externalCupProduct_component_eq_zero ℂ _ pr e a l hl).symm
  have hj' : j = ∑ i, e i := by
    by_contra hn
    apply hj
    change (ordinaryCohomologyPullback ℂ f.hom x) j = 0
    rw [← hx, ordinaryCohomologyPullback_of]
    exact DirectSum.of_eq_of_ne _ _ _ hn
  rw [hj', Nat.cast_sum, Fin.sum_univ_castSucc] at hdeg
  push_cast at hdeg
  apply hodd
  exact ⟨u - (∑ i : Fin m, (e i.castSucc : ℤ)) + q - b + r, by omega⟩

/-- Each polynomial coefficient of the restriction to a trivial action has the
parity of the original pure class. -/
theorem bigJFixed_restrict_parity {F Y : Type}
    [TopologicalSpace F] [MulAction ℂˣ F] [ContinuousSMul ℂˣ F]
    [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    (t : ∀ (g : ℂˣ) (x : F), g • x = x) (f : C(F,Y))
    (hf : ∀ (g : ℂˣ) (x : F), f (g • x) = g • f x)
    (x : BorelCohomologyRing Y ℂ) (k : ℕ) (hk : ∀ j ≠ k, x j = 0) (l : ℕ) :
    let p := (borelTrivialActionPolynomialEquiv F t).symm
      (borelCohomologyRingPullback (R := ℂ) f hf x)
    ordinaryCohomologyParity F (p.coeff l) = (-1 : ℂ)^k • p.coeff l := by
  intro p
  let E := borelTrivialActionPolynomialEquiv F t
  let θ := ordinaryCohomologyParity F
  have hord (y : OrdinaryCohomologyRing F ℂ) :
      borelCohomologyParity F (ordinaryToBorelCohomology F t y) =
        ordinaryToBorelCohomology F t (θ y) := by
    unfold θ
    induction y using DirectSum.induction_on with
    | zero => simp
    | add y z hy hz => simp [hy, hz]
    | of n a =>
      have ho := ordinaryToBorelCohomology_apply_of F t n a
      rw [ho, ordinaryCohomologyParity_of, map_smul, ho]
      exact borelCohomologyParity_of F n _
  have hE (u : Polynomial (OrdinaryCohomologyRing F ℂ)) :
      E (u.map θ.toRingEquiv.toRingHom) = borelCohomologyParity F (E u) := by
    induction u using Polynomial.induction_on' with
    | add u v hu hv => rw [Polynomial.map_add, map_add, hu, hv, map_add, map_add]
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.map_mul, Polynomial.map_C,
        Polynomial.map_pow, Polynomial.map_X, map_mul, map_pow, map_mul, map_pow]
      dsimp only [E]
      rw [(borelTrivialActionPolynomialEquiv_spec F t).1,
        (borelTrivialActionPolynomialEquiv_spec F t).1,
        (borelTrivialActionPolynomialEquiv_spec F t).2, map_mul, map_pow, hord,
        borelCohomologyParity_lambda]
      rfl
  have hp : E p = borelCohomologyRingPullback (R := ℂ) f hf x := E.apply_symm_apply _
  have hpk : DirectSum.of _ k ((E p) k) = E p := by
    apply DirectSum.ext
    intro j
    by_cases hj : j = k
    · subst j
      exact DirectSum.of_eq_same _ _
    · rw [DirectSum.of_eq_of_ne _ _ _ hj, hp]
      exact (borelCohomologyRingPullback_of_component f hf x k hk j hj).symm
  have hsign : E (p.map θ.toRingEquiv.toRingHom) = (-1 : ℂ)^k • E p := by
    rw [hE, ← hpk, borelCohomologyParity_of]
  rcases neg_one_pow_eq_or (R := ℂ) k with h|h
  · rw [h, one_smul] at hsign ⊢
    have hc := congrArg (fun u : Polynomial (OrdinaryCohomologyRing F ℂ) => u.coeff l) (E.injective hsign)
    rw [Polynomial.coeff_map] at hc
    exact hc
  · rw [h, neg_one_smul] at hsign ⊢
    have ha : p.map θ.toRingEquiv.toRingHom + p = 0 := by
      apply E.injective
      rw [map_add, hsign, neg_add_cancel, map_zero]
    have hc := congrArg (fun u : Polynomial (OrdinaryCohomologyRing F ℂ) => u.coeff l) ha
    rw [Polynomial.coeff_add, Polynomial.coeff_map, Polynomial.coeff_zero] at hc
    exact eq_neg_of_add_eq_zero_left hc

end HodgeAtoms
