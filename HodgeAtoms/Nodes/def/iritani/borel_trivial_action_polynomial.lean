module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.CStarAlgebra.Classes
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda.api
import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_polynomial.kunneth_generator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.kunneth_map_bijective
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.ordinaryToBorelCohomology

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory

namespace HodgeAtoms

/-- The polynomial presentation of a trivial action for the stabilized Borel cohomology
ring: the graded direct sum over `k` of the degree-`k` groups, each computed on the
`k`-th finite Borel model, not the cohomology of any single fixed finite model (for a
point a fixed `n`-th stage would give `ℂ[λ]/(λ^(n+1))`, while the stabilized ring is
`ℂ[λ]`), before adjoining the loop variable or inverting parameters. -/
@[blueprint "borel_trivial_action_polynomial"]
theorem borelTrivialActionPolynomial
    (F : Type) [TopologicalSpace F] [MulAction ℂˣ F] [ContinuousSMul ℂˣ F]
    (htriv : ∀ (t : ℂˣ) (x : F), t • x = x) :
    ∃ e : Polynomial (OrdinaryCohomologyRing F ℂ) ≃+* BorelCohomologyRing F ℂ,
      (∀ a, e (Polynomial.C a) = ordinaryToBorelCohomology F htriv a) ∧
      e Polynomial.X = borelLambda F ℂ := by
  classical
  let f := (ordinaryToBorelCohomology F htriv).toRingHom
  let lam := borelLambda F ℂ
  have hc : ∀ a, Commute (f a) lam := by
    intro a
    exact (borelLambda_comm F ℂ (f a)).symm
  let ev := Polynomial.eval₂RingHom' f lam hc
  let O : ℕ → Type := fun d => (TopCat.of F).singularCohomology
    (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) d
  let A : ℕ → Type := fun d => borelCohomology (ModuleCat.of ℂ ℂ) F d
  let J : ℕ → Type := fun k => {j : ℕ // j ≤ k ∧ 2 * j ≤ k}
  let G : (k : ℕ) → J k → Type := fun k j => O (k - 2 * j.1)
  have hK (k : ℕ) : ∃ E : DirectSum (J k) (G k) ≃ₗ[ℂ] A k,
      ∀ (j : J k) (a : G k j),
        ev (Polynomial.monomial j.1 (DirectSum.of O (k - 2 * j.1) a)) =
          DirectSum.of A k (E (DirectSum.of (G k) j a)) := by
    refine ⟨(kunnethMapBijective F htriv ℂ (RingEquiv.refl ℂ)).choose k k, ?_⟩
    intro j a
    change Polynomial.eval₂ f lam (Polynomial.monomial j.1
      (DirectSum.of O (k - 2 * j.1) a)) = _
    rw [Polynomial.eval₂_monomial]
    exact (kunnethMapBijective_choose_of F htriv k j a).symm
  let E : (k : ℕ) → DirectSum (J k) (G k) ≃ₗ[ℂ] A k :=
    fun k => Classical.choose (hK k)
  have hE (k : ℕ) := Classical.choose_spec (hK k)
  have hmono (n k : ℕ) (a : OrdinaryCohomologyRing F ℂ) (j : J k) :
      (E k).symm ((ev (Polynomial.monomial n a)) k) j =
        ((Polynomial.monomial n a).coeff j.1) (k - 2 * j.1) := by
    induction a using DirectSum.induction_on with
    | zero => simp
    | of d a =>
      have hhom : ∃ v : A (2 * n + d),
          ev (Polynomial.monomial n (DirectSum.of O d a)) =
            DirectSum.of A (2 * n + d) v := by
        change ∃ v : A (2 * n + d),
          Polynomial.eval₂ f lam (Polynomial.monomial n (DirectSum.of O d a)) =
            DirectSum.of A (2 * n + d) v
        rw [Polynomial.eval₂_monomial]
        exact ⟨_, borelLambda_pow_mul_ordinary F htriv d n (2 * n + d) rfl a⟩
      by_cases hn : n = j.1
      · subst n
        by_cases hd : d = k - 2 * j.1
        · subst d
          rw [hE k j a, DirectSum.of_eq_same, (E k).symm_apply_apply,
            DirectSum.of_eq_same, Polynomial.coeff_monomial_same, DirectSum.of_eq_same]
        · obtain ⟨v, hv⟩ := hhom
          have hk : k ≠ 2 * j.1 + d := by have := j.2.2; omega
          rw [hv, DirectSum.of_eq_of_ne _ _ _ hk, map_zero]
          rw [Polynomial.coeff_monomial_same, DirectSum.of_eq_of_ne _ _ _ (Ne.symm hd)]
          rfl
      · by_cases hk : k = 2 * n + d
        · subst k
          let i : J (2 * n + d) := ⟨n, by omega, by omega⟩
          have hd' : 2 * n + d - 2 * n = d := by omega
          let b : G (2 * n + d) i := cast (congrArg O hd'.symm) a
          have hcast {r s : ℕ} (h : r = s) (x : O s) :
              DirectSum.of O r (cast (congrArg O h.symm) x) = DirectSum.of O s x := by
            subst s
            rfl
          have hg := hE (2 * n + d) i b
          change ev (Polynomial.monomial n (DirectSum.of O (2 * n + d - 2 * n) b)) =
            DirectSum.of A (2 * n + d) (E (2 * n + d) (DirectSum.of (G (2 * n + d)) i b)) at hg
          rw [hcast hd' a] at hg
          rw [hg, DirectSum.of_eq_same, (E (2 * n + d)).symm_apply_apply]
          have hji : j ≠ i := by
            intro h
            apply hn
            exact (congrArg Subtype.val h).symm
          rw [DirectSum.of_eq_of_ne _ _ _ hji]
          simp [hn]
        · obtain ⟨v, hv⟩ := hhom
          rw [hv, DirectSum.of_eq_of_ne _ _ _ hk, map_zero]
          simp [Polynomial.coeff_monomial_apply, hn]
    | add a b ha hb =>
      simp only [map_add, Polynomial.coeff_add] at ha hb ⊢
      change (E k).symm ((ev (Polynomial.monomial n a)) k +
          (ev (Polynomial.monomial n b)) k) j =
        ((Polynomial.monomial n a).coeff j.1) (k - 2 * j.1) +
          ((Polynomial.monomial n b).coeff j.1) (k - 2 * j.1)
      rw [map_add]
      change (E k).symm ((ev (Polynomial.monomial n a)) k) j +
        (E k).symm ((ev (Polynomial.monomial n b)) k) j = _
      rw [ha, hb]
  have hcoeff (p : Polynomial (OrdinaryCohomologyRing F ℂ)) (k : ℕ) (j : J k) :
      (E k).symm ((ev p) k) j = (p.coeff j.1) (k - 2 * j.1) := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      simp only [map_add, Polynomial.coeff_add]
      change (E k).symm ((ev p) k + (ev q) k) j =
        (p.coeff j.1) (k - 2 * j.1) + (q.coeff j.1) (k - 2 * j.1)
      rw [map_add]
      change (E k).symm ((ev p) k) j + (E k).symm ((ev q) k) j = _
      rw [hp, hq]
    | monomial n a => exact hmono n k a j
  have hinj : Function.Injective ev := by
    intro p q hpq
    apply Polynomial.ext
    intro n
    apply DirectSum.ext
    intro d
    let k := d + 2 * n
    let j : J k := ⟨n, by dsimp [k]; omega, by dsimp [k]; omega⟩
    have he : (ev p) k = (ev q) k := congrArg (fun v : BorelCohomologyRing F ℂ => v k) hpq
    have hc := congrArg (fun a : A k => (E k).symm a j) he
    rw [hcoeff p k j, hcoeff q k j] at hc
    dsimp only [j, k] at hc
    have hcast {i l : ℕ} (h : i = l) (x : ∀ t, O t) : HEq (x i) (x l) := by
      subst l
      rfl
    have hs : d + 2 * n - 2 * n = d := Nat.add_sub_cancel _ _
    exact eq_of_heq ((hcast hs (p.coeff n)).symm.trans
      ((heq_of_eq hc).trans (hcast hs (q.coeff n))))
  have hdegree (k : ℕ) (a : A k) : ∃ p, ev p = DirectSum.of A k a := by
    obtain ⟨E, hE⟩ := hK k
    have hlift (v : DirectSum (J k) (G k)) :
        ∃ p, ev p = DirectSum.of A k (E v) := by
      induction v using DirectSum.induction_on with
      | zero => exact ⟨0, by simp⟩
      | of j b => exact ⟨Polynomial.monomial j.1 (DirectSum.of O (k - 2 * j.1) b), hE j b⟩
      | add v w hv hw =>
        obtain ⟨p, hp⟩ := hv
        obtain ⟨q, hq⟩ := hw
        refine ⟨p + q, ?_⟩
        rw [map_add, hp, hq, map_add, map_add]
    simpa using hlift (E.symm a)
  have hsurj : Function.Surjective ev := by
    intro x
    induction x using DirectSum.induction_on with
    | zero => exact ⟨0, map_zero ev⟩
    | of k a => exact hdegree k a
    | add x y hx hy =>
      obtain ⟨p, hp⟩ := hx
      obtain ⟨q, hq⟩ := hy
      exact ⟨p + q, by rw [map_add, hp, hq]⟩
  refine ⟨RingEquiv.ofBijective ev ⟨hinj, hsurj⟩, ?_, ?_⟩
  · intro a
    change Polynomial.eval₂ f lam (Polynomial.C a) = f a
    exact Polynomial.eval₂_C f lam
  · change Polynomial.eval₂ f lam Polynomial.X = lam
    exact Polynomial.eval₂_X f lam

/-- The sealed polynomial presentation of a trivial action: the chosen isomorphism of
`borelTrivialActionPolynomial` onto the stabilized Borel cohomology ring (degreewise on
the finite Borel models, not a fixed finite stage), packaged once here so that other
files use this def instead of choosing from the existence theorem. -/
@[no_expose] def borelTrivialActionPolynomialEquiv
    (F : Type) [TopologicalSpace F] [MulAction ℂˣ F] [ContinuousSMul ℂˣ F]
    (htriv : ∀ (t : ℂˣ) (x : F), t • x = x) :
    Polynomial (OrdinaryCohomologyRing F ℂ) ≃+* BorelCohomologyRing F ℂ :=
  (borelTrivialActionPolynomial F htriv).choose

/-- The sealed polynomial presentation onto the stabilized Borel cohomology ring takes
constants to their ordinary-to-Borel pullbacks (degreewise along the finite Borel
projections) and the polynomial variable to the equivariant parameter `borelLambda`. -/
theorem borelTrivialActionPolynomialEquiv_spec
    (F : Type) [TopologicalSpace F] [MulAction ℂˣ F] [ContinuousSMul ℂˣ F]
    (htriv : ∀ (t : ℂˣ) (x : F), t • x = x) :
    (∀ a, borelTrivialActionPolynomialEquiv F htriv (Polynomial.C a) =
      ordinaryToBorelCohomology F htriv a) ∧
      borelTrivialActionPolynomialEquiv F htriv Polynomial.X = borelLambda F ℂ :=
  (borelTrivialActionPolynomial F htriv).choose_spec

end HodgeAtoms
