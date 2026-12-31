module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_section_factor.bicharacter_euler
public import HodgeAtoms.Nodes.«def».inverse_equivariant_euler_index.euler_class.api
public import HodgeAtoms.Nodes.«def».iritani.master_normal_chern_factors_public.embedOrdinaryToLocalized.api
public import HodgeAtoms.Nodes.«def».algebraic_bundle_chern_class
public import HodgeAtoms.Nodes.«def».algebraic_bundle_singular_chern_character
public import HodgeAtoms.Nodes.«def».singular_chern_character.api
public import HodgeAtoms.Nodes.«def».topological_vector_bundle_on_points.api
public import TauCeti.Algebra.Polynomial.Laurent.Coeff
public import Mathlib.Algebra.Polynomial.Laurent

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open scoped BigOperators

namespace HodgeAtoms

/-- The weight `(-1,b)` Euler unit of a bundle is the weight `-1` normal Chern factor formed
from its singular Chern classes. -/
theorem seidelBundleEulerUnit_neg_one_eq_masterNormalFactorZNeg
    (F : SmoothProjectiveComplexVariety) (V : FiniteLocallyFreeSheaf F.scheme)
    (b : ℤ) (hχ : (-1 : ℤ) ≠ 0 ∨ b ≠ 0) :
    letI : MulAction ℂˣ (ComplexPoint F.over) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint F.over))
    letI : ContinuousSMul ℂˣ (ComplexPoint F.over) :=
      trivialTorusAction_continuousSMul (ComplexPoint F.over)
    (seidelBundleEulerUnit F V (-1) b hχ).val.val =
      masterNormalFactorZNeg (ComplexPoint F.over) (V.rank (genericPoint F.scheme))
        (fun i => DirectSum.of (fun n : ℕ =>
            ((TopCat.of (ComplexPoint F.over)).singularCohomology
              (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type))
          (2 * i.1)
          ((algebraicBundleSingularChernCharacter F.over (V.rank (genericPoint F.scheme))
            ⟨V, isConstantRank_rank_genericPoint V⟩ ℂ).1 i.1)) b := by
  let : MulAction ℂˣ (ComplexPoint F.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint F.over))
  let : ContinuousSMul ℂˣ (ComplexPoint F.over) :=
    trivialTorusAction_continuousSMul (ComplexPoint F.over)
  let r : ℕ := V.rank (genericPoint F.scheme)
  let H : ℕ → Type := fun n =>
    ((TopCat.of (ComplexPoint F.over)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type)
  let c : (i : ℕ) → H (2 * i) := fun i =>
    (algebraicBundleSingularChernCharacter F.over r
      ⟨V, isConstantRank_rank_genericPoint V⟩ ℂ).1 i
  let P : LocalizedBorelLoopCohomology (ComplexPoint F.over) ℂ :=
    -(localizedLambda (ComplexPoint F.over)) + (b : ℂ) • localizedZ (ComplexPoint F.over)
  have hcoeff_add : ∀ (x y : LaurentPolynomial (OrdinaryCohomologyRing (ComplexPoint F.over) ℂ))
      (m : ℤ), (x + y).coeff m = x.coeff m + y.coeff m := fun _ _ _ => rfl
  have hcoeff_sum : ∀ (s : Finset ℕ)
      (f : ℕ → LaurentPolynomial (OrdinaryCohomologyRing (ComplexPoint F.over) ℂ)) (m : ℤ),
      (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := by
    intro s f m
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, hcoeff_add, ih]
  have hcoeff : ∀ j : ℕ, j ≤ r →
      (gradedBundleEquivariantEulerClass F {1} (fun _ => V)).coeff (j : ℤ) =
        DirectSum.of H (2 * (r - j)) (c (r - j)) := by
    intro j hj
    rw [gradedBundleEquivariantEulerClass_singleton_one F V, hcoeff_sum]
    rw [Finset.sum_eq_single (r - j)]
    · rw [LaurentPolynomial.coeff_C_mul_T]
      have hcond : ((V.rank (genericPoint F.scheme) - (r - j) : ℕ) : ℤ) = (j : ℤ) := by
        show ((r - (r - j) : ℕ) : ℤ) = (j : ℤ)
        rw [Nat.sub_sub_self hj]
      rw [if_pos hcond]
      simp
      rfl
    · intro i hi hne
      rw [LaurentPolynomial.coeff_C_mul_T]
      apply ite_eq_right
      intro h
      apply hne
      have hi' : i ≤ r := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      have hri : r - i = j := by exact_mod_cast h
      omega
    · intro hcon
      exact absurd (Finset.mem_range.mpr (by omega)) hcon
  calc
    (seidelBundleEulerUnit F V (-1) b hχ).val.val
        = ∑ j ∈ Finset.range (r + 1),
            embedOrdinaryToLocalized (ComplexPoint F.over)
              ((gradedBundleEquivariantEulerClass F {1} (fun _ => V)).coeff (j : ℤ)) *
              P ^ j := by
          rw [seidelBundleEulerUnit_spec]
          refine Finset.sum_congr rfl fun j _ => ?_
          congr 1
          rw [show ((-1 : ℤ) : ℂ) = (-1 : ℂ) by norm_num]
          exact congrArg (fun x => (x + (b : ℂ) • localizedZ (ComplexPoint F.over)) ^ j)
            (neg_one_smul ℂ (localizedLambda (ComplexPoint F.over)))
    _ = ∑ j ∈ Finset.range (r + 1),
            embedOrdinaryToLocalized (ComplexPoint F.over)
              (DirectSum.of H (2 * (r - j)) (c (r - j))) * P ^ j := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hj' : j ≤ r := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
          rw [hcoeff j hj']
    _ = ∑ i ∈ Finset.range (r + 1),
            embedOrdinaryToLocalized (ComplexPoint F.over)
              (DirectSum.of H (2 * i) (c i)) * P ^ (r - i) := by
          have hrefl := Finset.sum_range_reflect
            (fun i => embedOrdinaryToLocalized (ComplexPoint F.over)
              (DirectSum.of H (2 * i) (c i)) * P ^ (r - i)) (r + 1)
          rw [← hrefl]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjr : j ≤ r := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
          have hsub : r + 1 - 1 - j = r - j := by omega
          rw [hsub, Nat.sub_sub_self hjr]
    _ = masterNormalFactorZNeg (ComplexPoint F.over) r
          (fun i : Fin (r + 1) => DirectSum.of H (2 * i.1) (c i.1)) b := by
          rw [(embedOrdinaryToLocalized_spec).2.1 (ComplexPoint F.over) r _ b]
          rw [Finset.sum_fin_eq_sum_range]
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [dif_pos (Finset.mem_range.mp hi)]

/-- The weight `-1` normal Chern factor built from the singular Chern classes of a fixed-rank
bundle equals the one built from its algebraic Chern classes. -/
theorem masterNormalFactorZNeg_singular_eq_algebraic
    (F : SmoothProjectiveComplexVariety) (r : ℕ)
    (V : FiniteLocallyFreeSheaf.FixedRank F.scheme r) (b : ℤ) :
    letI : MulAction ℂˣ (ComplexPoint F.over) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint F.over))
    letI : ContinuousSMul ℂˣ (ComplexPoint F.over) :=
      trivialTorusAction_continuousSMul (ComplexPoint F.over)
    masterNormalFactorZNeg (ComplexPoint F.over) r
      (fun i => DirectSum.of (fun n : ℕ =>
          ((TopCat.of (ComplexPoint F.over)).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type))
        (2 * i.1)
        ((algebraicBundleSingularChernCharacter F.over r V ℂ).1 i.1)) b =
      masterNormalFactorZNeg (ComplexPoint F.over) r
        (fun i => algebraicBundleChernClass F.over r V ℂ
          (i.cast (congrArg (· + 1) (Module.finrank_fin_fun ℂ).symm))) b := by
  let : MulAction ℂˣ (ComplexPoint F.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint F.over))
  let : ContinuousSMul ℂˣ (ComplexPoint F.over) :=
    trivialTorusAction_continuousSMul (ComplexPoint F.over)
  rw [(embedOrdinaryToLocalized_spec).2.1 (ComplexPoint F.over) r _ b,
    (embedOrdinaryToLocalized_spec).2.1 (ComplexPoint F.over) r _ b]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  congr 1
  let H : ℕ → Type := fun n =>
    ((TopCat.of (ComplexPoint F.over)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n : Type)
  let a := (exists_topologicalVectorBundleOnPointsAtlas F.over r V).some
  let j : Fin (Module.finrank ℂ (Fin r → ℂ) + 1) :=
    i.cast (congrArg (· + 1) (Module.finrank_fin_fun ℂ).symm)
  have hsing := algebraicBundleSingularChernCharacter_eq F.over r V a ℂ
  have hfst : (algebraicBundleSingularChernCharacter F.over r V ℂ).1 i.1 =
      (singularChernCharacter (ComplexPoint F.over) (Fin r → ℂ)
        (topologicalVectorBundleOnPoints F.over r V a).Fiber ℂ).1 i.1 :=
    congrFun (congrArg Prod.fst hsing) i.1
  rw [hfst]
  exact (singularChernCharacter_fst_of_le (ComplexPoint F.over) (Fin r → ℂ)
      (topologicalVectorBundleOnPoints F.over r V a).Fiber ℂ j).trans
    (congrFun (algebraicBundleChernClass_eq F.over r V a ℂ).symm j)

end HodgeAtoms

end

