module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Cohomology
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.chern_nonzero.top_chern_formula.flag_pullback_injective.rank_two_projective_bundle_left_inverse.child1

public section

open CategoryTheory AlgebraicTopology AlgebraicTopology.Singular

namespace HodgeAtoms

/-- Transport compatibility for the positive cup-power operation in the
integer-graded (Hq) world, for arbitrary families `pPowC` and `pPow` in
`H^(2 * (t + 1))(TD; ℚ)` agreeing termwise (`hpowC`; no power law is assumed):
transporting `mulPPowC t m x` to natural degree `2 * t + d`, where
`d = deg - 2 * l - 2` and `m = ↑deg - 2 * ↑l - 2`, gives the rational cup product
of the transported `t`-th power (identified along `hpowC`) with the transported
class, with the `t = 0` case being the cast of the transported class itself. -/
@[blueprint "signed_self_intersection_hmul_transport"]
theorem signedSelfIntersectionMulTransport {TD : TopCat.{0}}
    (pPowC pPow : ∀ t : ℕ, Cohomology ℚ TD (2 * (t + 1)))
    (hpowC : ∀ t : ℕ, pPowC t = pPow t) (deg l : ℕ) (h2l : 2 * l + 2 ≤ deg) :
    let d : ℕ := deg - 2 * l - 2
    let HqC : TopCat.{0} → ℤ → ModuleCat ℚ :=
      fun T m => if _h : 0 ≤ m then Cohomology ℚ T m.toNat else ModuleCat.of ℚ PUnit
    let mulPPowC (t : ℕ) (m : ℤ) (x : (HqC TD m : Type)) :
        (HqC TD (2 * (t : ℤ) + m) : Type) :=
      if hm : 0 ≤ m then
        let xm : Cohomology ℚ TD m.toNat :=
          (@eqToHom (ModuleCat ℚ) _ _ _ (dite_eq_left hm)).hom x
        let h2m : 0 ≤ 2 * (t : ℤ) + m := by omega
        let res : Cohomology ℚ TD (2 * (t : ℤ) + m).toNat :=
          if ht : t = 0 then
            Eq.mp (congrArg (fun j => (Cohomology ℚ TD j : Type)) (by omega)) xm
          else
            let pow : Cohomology ℚ TD (2 * t) :=
              Eq.mp (congrArg (fun j => (Cohomology ℚ TD j : Type)) (by omega)) (pPowC (t - 1))
            Eq.mp (congrArg (fun j => (Cohomology ℚ TD j : Type)) (by omega))
              (rationalCohomologyCupOnHC TD (2 * t) m.toNat pow xm)
        (@eqToHom (ModuleCat ℚ) _ _ _ (dite_eq_left h2m).symm).hom res
      else 0
    let τd : (HqC TD (↑deg - 2 * (↑l : ℤ) - 2) : Type) → Cohomology ℚ TD d :=
      fun x => Eq.mp (congrArg (fun j => (Cohomology ℚ TD j : Type))
          (show ((↑deg : ℤ) - 2 * (↑l : ℤ) - 2).toNat = d by dsimp only [d]; omega))
        ((@eqToHom (ModuleCat ℚ) _ _ _ (dite_eq_left
          (show (0 : ℤ) ≤ (↑deg : ℤ) - 2 * (↑l : ℤ) - 2 by omega))).hom x)
    let τmul (t : ℕ) : (HqC TD (2 * (t : ℤ) + (↑deg - 2 * (↑l : ℤ) - 2)) : Type)
        → Cohomology ℚ TD (2 * t + d) :=
      fun x => Eq.mp (congrArg (fun j => (Cohomology ℚ TD j : Type))
          (show (2 * (t : ℤ) + (↑deg - 2 * (↑l : ℤ) - 2)).toNat = 2 * t + d by
            dsimp only [d]; omega))
        ((@eqToHom (ModuleCat ℚ) _ _ _ (dite_eq_left
          (show (0 : ℤ) ≤ 2 * (t : ℤ) + (↑deg - 2 * (↑l : ℤ) - 2) by omega))).hom x)
    ∀ (t : ℕ) (x : (HqC TD (↑deg - 2 * (↑l : ℤ) - 2) : Type)),
      τmul t (mulPPowC t (↑deg - 2 * (↑l : ℤ) - 2) x)
        = if ht : t = 0 then
            Eq.mp (congrArg (fun j => (Cohomology ℚ TD j : Type)) (by omega)) (τd x)
          else
            rationalCohomologyCupOnHC TD (2 * t) d
              (Eq.mp (congrArg (fun j => (Cohomology ℚ TD j : Type)) (by omega)) (pPow (t - 1)))
              (τd x) := by
  intro d HqC mulPPowC τd τmul t x
  have hm_nonneg : (0 : ℤ) ≤ (↑deg - 2 * (↑l : ℤ) - 2) := by omega
  have cast_comp_general : ∀ {A B C : Type} (h₁ : A = B) (h₂ : B = C) (x : A),
      Eq.mp h₂ (Eq.mp h₁ x) = Eq.mp (h₁.trans h₂) x := by
    intro A B C h₁ h₂ x
    cases h₁
    cases h₂
    rfl
  have eqToHom_comp : ∀ {M N P : ModuleCat ℚ} (h₁ : M = N) (h₂ : N = P) (x : (M : Type)),
      (eqToHom h₂).hom ((eqToHom h₁).hom x) = (eqToHom (h₁.trans h₂)).hom x := by
    intro M N P h₁ h₂ x
    cases h₁
    cases h₂
    rfl
  have eqToHom_self : ∀ {M : ModuleCat ℚ} (h : M = M) (x : (M : Type)),
      (eqToHom h).hom x = x := by
    intro M h x
    cases h
    rfl
  have cup_cast : ∀ {T : TopCat.{0}} {a a' b b' : ℕ} (ha : a = a') (hb : b = b')
      (h : a + b = a' + b') (u : Cohomology ℚ T a) (v : Cohomology ℚ T b),
      Eq.mp (congrArg (fun j => (Cohomology ℚ T j : Type)) h)
          (rationalCohomologyCupOnHC T a b u v)
        = rationalCohomologyCupOnHC T a' b'
            (Eq.mp (congrArg (fun j => (Cohomology ℚ T j : Type)) ha) u)
            (Eq.mp (congrArg (fun j => (Cohomology ℚ T j : Type)) hb) v) := by
    intro T a a' b b' ha hb h u v
    cases ha
    cases hb
    rfl
  dsimp only [mulPPowC, τmul, τd]
  simp only [dite_eq_left hm_nonneg]
  rw [eqToHom_comp, eqToHom_self]
  by_cases ht : t = 0
  · subst ht
    rw [dite_eq_left rfl, dite_eq_left rfl]
    simp only [cast_comp_general]
  · rw [dite_eq_right ht, dite_eq_right ht, hpowC, cast_comp_general]
    have hcup := cup_cast (T := TD) rfl
      (show ((↑deg : ℤ) - 2 * (↑l : ℤ) - 2).toNat = d by dsimp only [d]; omega)
      (show 2 * t + (↑deg - 2 * (↑l : ℤ) - 2).toNat = 2 * t + d by
        dsimp only [d]; omega)
      (Eq.mp (congrArg (fun j => (Cohomology ℚ TD j : Type))
        (show 2 * ((t - 1) + 1) = 2 * t by omega)) (pPow (t - 1)))
      ((@eqToHom (ModuleCat ℚ) _ _ _ (dite_eq_left hm_nonneg)).hom x)
    exact hcup

end HodgeAtoms
