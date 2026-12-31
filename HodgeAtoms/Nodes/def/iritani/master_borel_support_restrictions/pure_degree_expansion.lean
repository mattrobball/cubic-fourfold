module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.BorelCohomologyRing
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv_public.ordinaryToBorelCohomology
import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_polynomial.kunneth_generator

public noncomputable section

open CategoryTheory MonoidalCategory

namespace HodgeAtoms

/-- If a stabilized Borel class on a trivial-action space is pure of even degree `2 * r`,
it has a polynomial expansion in the equivariant parameter with coefficients pure
ordinary classes of degree `2 * i`; with the sign convention `(-borelLambda)^(r - i)`. -/
theorem trivialAction_borel_pure_degree_expansion
    (F : Type) [TopologicalSpace F] [MulAction ℂˣ F] [ContinuousSMul ℂˣ F]
    (htriv : ∀ (t : ℂˣ) (x : F), t • x = x) (r : ℕ)
    (U : BorelCohomologyRing F ℂ)
    (hU : U = DirectSum.of (fun k : ℕ =>
      (borelCohomology (ModuleCat.of ℂ ℂ) F k : Type)) (2 * r) (U (2 * r))) :
    ∃ u : Fin (r + 1) → OrdinaryCohomologyRing F ℂ,
      (∀ i : Fin (r + 1), ∃ α : (TopCat.of F).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (2 * i.val),
        u i = DirectSum.of (fun k : ℕ => ((TopCat.of F).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k : Type)) (2 * i.val) α) ∧
      U = ∑ i : Fin (r + 1),
        ordinaryToBorelCohomology F htriv (u i) *
          (-borelLambda F ℂ) ^ (r - i.val) := by
  classical
  let HZ : ℕ → Type := fun k =>
    (TopCat.of F).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k
  let BZ : ℕ → Type := fun k =>
    (borelCohomology (ModuleCat.of ℂ ℂ) F k : Type)
  let J := {j : ℕ // j ≤ 2 * r ∧ 2 * j ≤ 2 * r}
  let GZ : J → Type := fun j => HZ (2 * r - 2 * j.1)
  let KZ := (kunnethMapBijective F htriv ℂ (RingEquiv.refl ℂ)).choose (2 * r) (2 * r)
  let a : DirectSum J GZ := KZ.symm (U (2 * r))
  let jIdx (i : Fin (r + 1)) : J :=
    ⟨r - i.val, by have := i.isLt; omega, by have := i.isLt; omega⟩
  let iOfJ (j : J) : Fin (r + 1) :=
    ⟨r - j.val, by have := j.2.2; omega⟩
  have hleftInv : ∀ i : Fin (r + 1), iOfJ (jIdx i) = i := by
    intro i
    ext
    simp [iOfJ, jIdx]
    have := i.isLt
    omega
  have hrightInv : ∀ j : J, jIdx (iOfJ j) = j := by
    intro j
    ext
    simp [jIdx, iOfJ]
    have := j.2.2
    omega
  let eJ : Fin (r + 1) ≃ J :=
    { toFun := jIdx, invFun := iOfJ, left_inv := hleftInv, right_inv := hrightInv }
  haveI : Fintype J := Fintype.ofEquiv (Fin (r + 1)) eJ
  have hcast : ∀ i : Fin (r + 1), 2 * r - 2 * (jIdx i).val = 2 * i.val := by
    intro i
    simp [jIdx]
    omega
  let alpha (i : Fin (r + 1)) : HZ (2 * i.val) := hcast i ▸ a (jIdx i)
  let u : Fin (r + 1) → OrdinaryCohomologyRing F ℂ := fun i =>
    DirectSum.of HZ (2 * i.val) (((-1 : ℂ) ^ (r - i.val)) • alpha i)
  refine ⟨u, ?_, ?_⟩
  · intro i
    exact ⟨((-1 : ℂ) ^ (r - i.val)) • alpha i, rfl⟩
  · have hsum_a : a = ∑ i : Fin (r + 1), DirectSum.of GZ (jIdx i) (a (jIdx i)) := by
      have hsumJ : ∑ j : J, DirectSum.of GZ j (a j) = a := DirectSum.sum_univ_of a
      have hsumI : ∑ i : Fin (r + 1), DirectSum.of GZ (jIdx i) (a (jIdx i)) =
          ∑ j : J, DirectSum.of GZ j (a j) :=
        Fintype.sum_equiv eJ _ _ (fun _ => rfl)
      rw [hsumI, hsumJ]
    have hUstage : U (2 * r) =
        ∑ i : Fin (r + 1), KZ (DirectSum.of GZ (jIdx i) (a (jIdx i))) := by
      have h1 : U (2 * r) = KZ a := (KZ.apply_symm_apply (U (2 * r))).symm
      have h2 : KZ a = KZ (∑ i : Fin (r + 1),
          DirectSum.of GZ (jIdx i) (a (jIdx i))) := congrArg KZ hsum_a
      have h3 : KZ (∑ i : Fin (r + 1),
          DirectSum.of GZ (jIdx i) (a (jIdx i))) =
          ∑ i : Fin (r + 1), KZ (DirectSum.of GZ (jIdx i) (a (jIdx i))) :=
        map_sum KZ (fun i : Fin (r + 1) =>
          DirectSum.of GZ (jIdx i) (a (jIdx i))) Finset.univ
      exact (h1.trans h2).trans h3
    have hterm : ∀ i : Fin (r + 1),
        DirectSum.of BZ (2 * r) (KZ (DirectSum.of GZ (jIdx i) (a (jIdx i)))) =
          ordinaryToBorelCohomology F htriv
              (DirectSum.of HZ (2 * r - 2 * (jIdx i).val) (a (jIdx i))) *
            borelLambda F ℂ ^ (jIdx i).val :=
      fun i => kunnethMapBijective_choose_of F htriv (2 * r) (jIdx i)
        (a (jIdx i))
    have hcast_of (i : Fin (r + 1)) :
        DirectSum.of HZ (2 * r - 2 * (jIdx i).val) (a (jIdx i)) =
          DirectSum.of HZ (2 * i.val) (alpha i) := by
      have hof_cast : ∀ {m n : ℕ} (h : m = n) (x : HZ m),
          DirectSum.of HZ m x = DirectSum.of HZ n (h ▸ x) := by
        intro m n h x
        cases h
        rfl
      exact hof_cast (hcast i) (a (jIdx i))
    have hscalar : ∀ (k : ℕ) (x : BorelCohomologyRing F ℂ),
        (((-1 : ℂ) ^ k) • x) * (-borelLambda F ℂ) ^ k =
          x * borelLambda F ℂ ^ k := by
      intro k x
      let A := BorelCohomologyRing F ℂ
      let s : A := (-1 : A) ^ k
      have hmap : algebraMap ℂ A ((-1 : ℂ) ^ k) = s := by
        simp [s, map_pow]
      have hL : (-borelLambda F ℂ) ^ k = s * borelLambda F ℂ ^ k := by
        simpa [s] using neg_pow (borelLambda F ℂ) k
      have h2 : s * s = 1 := by
        rcases neg_one_pow_eq_or (R := A) k with h | h <;> simp [s, h]
      have hs_comm : ∀ y : A, s * y = y * s := by
        intro y
        rw [← hmap]
        exact Algebra.commutes _ _
      calc (((-1 : ℂ) ^ k) • x) * (-borelLambda F ℂ) ^ k
          = (algebraMap ℂ A ((-1 : ℂ) ^ k) * x) * (-borelLambda F ℂ) ^ k := by
            rw [Algebra.smul_def]
        _ = (s * x) * (s * borelLambda F ℂ ^ k) := by rw [hmap, hL]
        _ = s * (x * (s * borelLambda F ℂ ^ k)) := by rw [mul_assoc]
        _ = s * ((x * s) * borelLambda F ℂ ^ k) := by
            rw [← mul_assoc x s (borelLambda F ℂ ^ k)]
        _ = s * ((s * x) * borelLambda F ℂ ^ k) := by rw [hs_comm x]
        _ = (s * (s * x)) * borelLambda F ℂ ^ k := by
            rw [← mul_assoc s (s * x) (borelLambda F ℂ ^ k)]
        _ = ((s * s) * x) * borelLambda F ℂ ^ k := by rw [← mul_assoc s s x]
        _ = (s * s) * (x * borelLambda F ℂ ^ k) := by
            rw [mul_assoc (s * s) x (borelLambda F ℂ ^ k)]
        _ = 1 * (x * borelLambda F ℂ ^ k) := by rw [h2]
        _ = x * borelLambda F ℂ ^ k := by rw [one_mul]
    have hterm' : ∀ i : Fin (r + 1),
        DirectSum.of BZ (2 * r) (KZ (DirectSum.of GZ (jIdx i) (a (jIdx i)))) =
          ordinaryToBorelCohomology F htriv (u i) *
            (-borelLambda F ℂ) ^ (r - i.val) := by
      intro i
      rw [hterm i, hcast_of i]
      have hjiv : (jIdx i).val = r - i.val := rfl
      rw [hjiv]
      have hu : ordinaryToBorelCohomology F htriv (u i) =
          ((-1 : ℂ) ^ (r - i.val)) • ordinaryToBorelCohomology F htriv
            (DirectSum.of HZ (2 * i.val) (alpha i)) := by
        change ordinaryToBorelCohomology F htriv
            (DirectSum.of HZ (2 * i.val) (((-1 : ℂ) ^ (r - i.val)) • alpha i)) = _
        rw [DirectSum.of_smul, map_smul]
      rw [hu]
      exact (hscalar (r - i.val) _).symm
    calc U = DirectSum.of (fun k : ℕ =>
          (borelCohomology (ModuleCat.of ℂ ℂ) F k : Type)) (2 * r) (U (2 * r)) := hU
      _ = DirectSum.of (fun k : ℕ =>
          (borelCohomology (ModuleCat.of ℂ ℂ) F k : Type)) (2 * r)
            (∑ i : Fin (r + 1), KZ (DirectSum.of GZ (jIdx i) (a (jIdx i)))) := by
            rw [hUstage]
            rfl
      _ = ∑ i : Fin (r + 1), DirectSum.of (fun k : ℕ =>
          (borelCohomology (ModuleCat.of ℂ ℂ) F k : Type)) (2 * r)
            (KZ (DirectSum.of GZ (jIdx i) (a (jIdx i)))) :=
            map_sum (DirectSum.of (fun k : ℕ =>
              (borelCohomology (ModuleCat.of ℂ ℂ) F k : Type)) (2 * r))
              (fun i : Fin (r + 1) => KZ (DirectSum.of GZ (jIdx i) (a (jIdx i))))
              Finset.univ
      _ = ∑ i : Fin (r + 1),
          ordinaryToBorelCohomology F htriv (u i) *
            (-borelLambda F ℂ) ^ (r - i.val) :=
            Finset.sum_congr rfl fun i _ => hterm' i

end HodgeAtoms
