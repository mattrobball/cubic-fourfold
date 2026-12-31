module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value
public import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_quantum_d_module_public.novikovCurveDegree
public import HodgeAtoms.Nodes.def.iritani.equivariant_fundamental_solution_coefficient.integral_degree
public import HodgeAtoms.Nodes.«def».iritani.borel_loop_integer_grading.api
public import HodgeAtoms.Nodes.def.iritani.borel_loop_integer_grading_public.borelIntegerGrading.api
public import HodgeAtoms.Nodes.def.iritani.borel_cohomology_ring_carriers_public.borelLambda

public noncomputable section

open AlgebraicGeometry CategoryTheory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj

namespace HodgeAtoms

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

section

variable (Y : SmoothProjectiveComplexVariety) [ModObj (T).X Y.over]
  [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]

/-- If both insertions of a geometric Borel descendant pairing are pure of degrees `w` and
`j'`, the pairing polynomial can only have a nonzero coefficient in a single position, and its
degree equation reads `2 r = w + j' - 2 dimY`. -/
theorem borelDescendantPairing_pure_coeff_eq
    :
    let H := BorelCohomologyRing (ComplexPoint Y.over) ℂ
    letI : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
      (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
    ∀ (pairing : H ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) H)
      (hinPair : ∀ x y : H,
        IsGeometricBorelDescendantValue Y 3 0 ![x, y, 1] (fun _ => 0) (pairing x y))
      (w j' : ℕ) (x b : H)
      (hx : ∀ k, x k ≠ 0 → k = w) (hb : ∀ k, b k ≠ 0 → k = j')
      (r : ℕ) (hr : (pairing x b).coeff r ≠ 0),
    2 * (r : ℤ) = (w : ℤ) + (j' : ℤ) - 2 * (TopologicalSpace.dim Y.over.left : ℤ) := by
  intro H
  letI : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
    (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
  intro pairing hinPair w j' x b hx hb r hr
  have hins : ∀ i k, (![x, b, 1] i : BorelCohomologyRing (ComplexPoint Y.over) ℂ) k ≠ 0 →
      k = ![w, j', 0] i := by
    intro i k hk
    fin_cases i
    · exact hx k hk
    · exact hb k hk
    · have hk' : (1 : H) k ≠ 0 := hk
      by_contra hk0
      apply hk'
      show (1 : H) k = 0
      rw [DirectSum.one_def]
      exact DirectSum.of_eq_of_ne _ _ _ hk0
  have h := integral_coeff_eq Y 3 0 ![x, b, 1] ![w, j', 0] (fun _ => 0) (pairing x b)
    (hinPair x b) hins r hr
  have h0 : novikovCurveDegree Y (0 : effectiveNumericalCurveClasses Y.structureMap) = 0 :=
    map_zero _
  rw [h0] at h
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h
  push_cast at h
  omega

/-- A dual Borel class whose values on pure inputs have no coefficient outside a single
position is pure of the expected degree. -/
theorem pairingSymmDual_mem_borelIntegerDegree
    :
    let H := BorelCohomologyRing (ComplexPoint Y.over) ℂ
    letI : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
      (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
    ∀ (pairing : H ≃ₗ[Polynomial ℂ] Module.Dual (Polynomial ℂ) H)
      (hinPair : ∀ x y : H,
        IsGeometricBorelDescendantValue Y 3 0 ![x, y, 1] (fun _ => 0) (pairing x y))
      (δ : Module.Dual (Polynomial ℂ) H) (t₀ : ℤ)
      (hδ : ∀ (j' : ℕ) (b : H),
        (∀ k : ℕ, (k : ℤ) ≠ (j' : ℤ) → b k = 0) →
        ∀ r : ℕ, (δ b).coeff r ≠ 0 → 2 * (r : ℤ) = (j' : ℤ) + t₀),
    pairing.symm δ ∈ borelIntegerDegree (ComplexPoint Y.over)
      (2 * (TopologicalSpace.dim Y.over.left : ℤ) + t₀) := by
  intro H
  letI : Module (Polynomial ℂ) H := Module.compHom H (Polynomial.aeval (R := ℂ)
    (borelLambda (ComplexPoint Y.over) ℂ)).toRingHom
  intro pairing hinPair δ t₀ hδ
  classical
  rw [mem_borelIntegerDegree_iff]
  intro k hk
  by_contra hne
  set z := pairing.symm δ with hz
  let β : ℕ → Type := fun i =>
    (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint Y.over) i : Type)
  have of_pure : ∀ (w' : ℕ) (c : β w') (m : ℕ),
      m ≠ w' → (DirectSum.of β w' c) m = 0 := by
    intro w' c m hm
    exact DirectSum.of_eq_of_ne w' m c hm
  have hzk : z k ≠ 0 := hne
  have hzsum : z = ∑ w ∈ z.support, DirectSum.of _ w (z w) :=
    (DirectSum.sum_support_of z).symm
  -- the pure `k`-component of `z`
  set x : BorelCohomologyRing (ComplexPoint Y.over) ℂ := DirectSum.of _ k (z k) with hxdef
  have hx : ∀ m, x m ≠ 0 → m = k := by
    intro m hm
    by_contra hmk
    exact hm (by rw [hxdef]; exact of_pure k (z k) m hmk)
  have hxne : x ≠ 0 := by
    rw [hxdef]
    intro hzero
    apply hzk
    have h := DFunLike.congr_fun hzero k
    rw [DirectSum.of_eq_same (β := β) k (z k)] at h
    exact h.trans (DirectSum.zero_apply (β := β) k)
  have hpair : pairing x ≠ 0 := by
    intro hzero
    exact hxne (pairing.injective (hzero.trans (map_zero pairing).symm))
  obtain ⟨b, hb0⟩ : ∃ b, pairing x b ≠ 0 := by
    by_contra h
    push_neg at h
    exact hpair (LinearMap.ext fun b => h b)
  -- some pure component of `b` pairs nontrivially with `x`
  have hbsum : b = ∑ j' ∈ b.support, DirectSum.of _ j' (b j') :=
    (DirectSum.sum_support_of b).symm
  obtain ⟨j', hj's, hb'ne⟩ : ∃ j' ∈ b.support, pairing x (DirectSum.of _ j' (b j')) ≠ 0 := by
    by_contra h
    push_neg at h
    apply hb0
    rw [hbsum, map_sum]
    exact Finset.sum_eq_zero fun j' hj' => h j' hj'
  set b' : BorelCohomologyRing (ComplexPoint Y.over) ℂ := DirectSum.of _ j' (b j') with hb'def
  have hb' : ∀ m, b' m ≠ 0 → m = j' := by
    intro m hm
    by_contra hmj
    exact hm (by rw [hb'def, DirectSum.of_eq_of_ne _ _ _ hmj])
  obtain ⟨r, hr⟩ : ∃ r, (pairing x b').coeff r ≠ 0 := by
    by_contra h
    push_neg at h
    exact hb'ne (Polynomial.ext fun n => by simpa using h n)
  -- the degree equation for the pair `(x, b')`
  have hdeg := borelDescendantPairing_pure_coeff_eq Y pairing hinPair k j' x b' hx hb' r hr
  -- the coefficient `r` of `δ b'` sees only the `k`-summand
  have hδcoeff : (δ b').coeff r ≠ 0 := by
    have h1 : δ b' = ∑ w ∈ z.support, pairing (DirectSum.of _ w (z w)) b' := by
      calc δ b' = pairing z b' := by
            rw [hz, LinearEquiv.apply_symm_apply]
        _ = ∑ w ∈ z.support, pairing (DirectSum.of _ w (z w)) b' := by
            conv_lhs => rw [hzsum]
            rw [map_sum]
            exact LinearMap.sum_apply z.support _ b'
    have hcoeff : (δ b').coeff r =
        ∑ w ∈ z.support, (pairing (DirectSum.of _ w (z w)) b').coeff r := by
      rw [h1]
      simp only [← Polynomial.lcoeff_apply]
      exact map_sum (Polynomial.lcoeff ℂ r) _ _
    have hsingle : ∑ w ∈ z.support, (pairing (DirectSum.of _ w (z w)) b').coeff r =
        (pairing (DirectSum.of _ k (z k)) b').coeff r := by
      apply Finset.sum_eq_single k
      · intro w' hw' hne'
        by_contra h0
        have hw'pure : ∀ m, (DirectSum.of β w' (z w')) m ≠ 0 → m = w' := by
          intro m hm
          by_contra hmw
          exact hm (of_pure w' (z w') m hmw)
        have hdeg' := borelDescendantPairing_pure_coeff_eq Y pairing hinPair w' j'
          (DirectSum.of _ w' (z w')) b' hw'pure hb' r h0
        omega
      · intro hks
        have zk0 : z k = 0 := by
          by_contra h'
          exact hks (DFinsupp.mem_support_iff.mpr h')
        have : pairing (DirectSum.of _ k (z k)) b' = 0 := by
          rw [zk0]
          simp
        rw [this, Polynomial.coeff_zero]
    rw [hcoeff, hsingle, ← hxdef]
    exact hr
  have hbpure : ∀ m : ℕ, (m : ℤ) ≠ (j' : ℤ) → b' m = 0 := by
    intro m hm
    by_contra h0
    exact hm (by exact_mod_cast hb' m h0)
  have hcontra := hδ j' b' hbpure r hδcoeff
  omega

end

end HodgeAtoms
