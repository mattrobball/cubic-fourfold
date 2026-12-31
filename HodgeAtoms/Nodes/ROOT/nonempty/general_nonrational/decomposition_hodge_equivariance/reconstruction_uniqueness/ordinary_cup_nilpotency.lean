module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.borel_trivial_action_localized_equiv
public import HodgeAtoms.Nodes.«def».iritani.ordinary_cohomology_ring_even_comm
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
public import Mathlib.Algebra.DirectSum.Module

/-!
# Nilpotency of a homogeneous class of positive degree in a finitely based cohomology ring

If the ordinary cohomology ring of a space admits a basis indexed by a finite type, then a
homogeneous class of positive degree is nilpotent: its powers land in the degrees
`q, 2q, 3q, ...`, in disjoint degree pieces, so a finite-dimensional space cannot hold more of
them than its dimension.
-/
public noncomputable section

open CategoryTheory MonoidalCategory

namespace HodgeAtoms

set_option quotPrecheck false

local notation "Hℂ" => fun (B : TopCat) (n : ℕ) =>
  B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n

/-- A homogeneous class of positive degree in a finitely based ordinary cohomology ring is
nilpotent. -/
theorem ordinaryCohomologyRing_of_pow_eq_zero (F : Type) [TopologicalSpace F]
    {ι : Type} [Fintype ι] (b : Module.Basis ι ℂ (OrdinaryCohomologyRing F ℂ))
    {q : ℕ} (hq : 0 < q)
    (uq : (TopCat.of F).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q) :
    ∃ s : ℕ, (DirectSum.of (fun d : ℕ =>
      ((TopCat.of F).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) d : Type))
      q uq) ^ s = 0 := by
  classical
  let u : OrdinaryCohomologyRing F ℂ := DirectSum.of (fun d : ℕ =>
    ((TopCat.of F).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) d : Type))
    q uq
  -- Powers of `u` are homogeneous.
  have hom : ∀ j : ℕ, ∃ g : (TopCat.of F).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
      (ModuleCat.of ℂ ℂ) (q * (j + 1)),
      u ^ (j + 1) = DirectSum.of (fun d : ℕ =>
        ((TopCat.of F).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) d : Type))
        (q * (j + 1)) g := by
    intro j
    induction j with
    | zero =>
      have hq01 : q * (0 + 1) = q := by simp
      rw [hq01]
      refine ⟨uq, ?_⟩
      rw [pow_one]
    | succ j ih =>
      obtain ⟨g, hg⟩ := ih
      have h' : q * (j + 1) + q = q * (j + 1 + 1) := (Nat.mul_succ q (j + 1)).symm
      refine ⟨(TopCat.of F).singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv
        (λ_ (ModuleCat.of ℂ ℂ)).hom (q * (j + 1)) q (q * (j + 1 + 1)) h' g uq, ?_⟩
      rw [pow_succ, hg]
      exact ordinaryCohomologyRing_of_mul_of F h' g uq
  -- Choose homogeneous representatives `g j` of the positive-degree powers.
  choose g hg using hom
  have hg_ne : ∀ j : ℕ, u ^ (j + 1) ≠ 0 → g j ≠ 0 := by
    intro j hne hgj
    apply hne
    rw [hg j, hgj, map_zero]
  -- The (card ι + 1)-st power cannot be nonzero: its positive-degree factors below it
  -- would be nonzero homogeneous classes in disjoint degrees.
  by_contra hmain
  have hu_ne : u ^ (Fintype.card ι + 1) ≠ 0 := fun h => hmain ⟨Fintype.card ι + 1, h⟩
  have hpow_ne : ∀ j : ℕ, j + 1 ≤ Fintype.card ι + 1 → u ^ (j + 1) ≠ 0 := by
    intro j hj hzero
    apply hu_ne
    have hu1 : Fintype.card ι + 1 = (Fintype.card ι + 1 - (j + 1)) + (j + 1) :=
      (Nat.sub_add_cancel hj).symm
    rw [hu1, pow_add, hzero, mul_zero]
  -- Nonzero homogeneous classes of distinct degrees are linearly independent.
  have hli : LinearIndependent ℂ
      (fun j : Fin (Fintype.card ι + 1) => u ^ (j.val + 1)) := by
    rw [linearIndependent_iff']
    intro s c hsum i hi
    have hsum' := congrArg (DirectSum.component ℂ ℕ
      (fun n : ℕ =>
        ((TopCat.of F).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
          (ModuleCat.of ℂ ℂ) n : Type)) (q * (i.val + 1))) hsum
    rw [map_sum, map_zero] at hsum'
    simp_rw [map_smul] at hsum'
    have heach : ∀ j ∈ s,
        c j • (DirectSum.component ℂ ℕ
          (fun n : ℕ =>
            ((TopCat.of F).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
              (ModuleCat.of ℂ ℂ) n : Type)) (q * (i.val + 1)) (u ^ (j.val + 1)))
        = if j = i then c i • g i.val else 0 := by
      intro j hj
      rw [hg j.val]
      by_cases hji : j = i
      · subst hji
        rw [ite_eq_left rfl,
          show DirectSum.of (fun d : ℕ =>
              ((TopCat.of F).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
                (ModuleCat.of ℂ ℂ) d : Type)) (q * (j.val + 1)) (g j.val) =
            DirectSum.lof ℂ ℕ _ (q * (j.val + 1)) (g j.val) from rfl,
          DirectSum.component.lof_self]
      · rw [ite_eq_right hji]
        have hcomp : DirectSum.component ℂ ℕ
            (fun n : ℕ =>
              ((TopCat.of F).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
                (ModuleCat.of ℂ ℂ) n : Type)) (q * (i.val + 1))
            (DirectSum.of (fun d : ℕ =>
              ((TopCat.of F).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
                (ModuleCat.of ℂ ℂ) d : Type)) (q * (j.val + 1)) (g j.val)) = 0 := by
          rw [show DirectSum.of (fun d : ℕ =>
                ((TopCat.of F).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
                  (ModuleCat.of ℂ ℂ) d : Type)) (q * (j.val + 1)) (g j.val) =
              DirectSum.lof ℂ ℕ _ (q * (j.val + 1)) (g j.val) from rfl,
            DirectSum.component.of]
          exact dite_eq_right (fun h => hji (Fin.ext (by
            have h' := Nat.mul_left_cancel hq h
            omega)))
        rw [hcomp, smul_zero]
    rw [Finset.sum_congr rfl heach] at hsum'
    rw [Finset.sum_ite_eq' s i (fun _ => c i • g i.val)] at hsum'
    simp only [hi, ite_true] at hsum'
    have hgi : g i.val ≠ 0 := hg_ne i.val (hpow_ne i.val (by omega))
    rcases smul_eq_zero.mp hsum' with hc | hg0
    · exact hc
    · exact absurd hg0 hgi
  -- Count dimensions.
  haveI : Module.Finite ℂ (OrdinaryCohomologyRing F ℂ) := Module.Finite.of_basis b
  have hcard := hli.fintype_card_le_finrank
  rw [Module.finrank_eq_card_basis b] at hcard
  simp at hcard

end HodgeAtoms
