module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.discrete_fourier_support.finite_actual_chamber_support.frame_basis_dbc
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.discrete_fourier_support.finite_actual_chamber_support.correlator_slot
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.discrete_fourier_support.finite_actual_chamber_support.correlator_slot_smul

public noncomputable section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

attribute [local instance] Classical.propDecidable

/-- Expand a word of bulk letters into a finitely supported linear combination of
basis-index words, using the coordinate coefficients in a fixed basis. -/
def expandBasisWord {N : ℕ} {J : Type*} (bc : J → Fin N →₀ Polynomial ℂ) :
    List J → (List (Fin N) →₀ Polynomial ℂ)
  | [] => Finsupp.single [] 1
  | j :: w =>
    (bc j).sum (fun i c => c • Finsupp.mapDomain (List.cons i) (expandBasisWord bc w))

variable {Z : Type} [TopologicalSpace Z] [MulAction ℂˣ Z] [ContinuousSMul ℂˣ Z]

/-- An evaluation on lists of Borel classes that is additive and homogeneous in any
insertion slot evaluates a bulk word as the expanded basis-word sum. -/
theorem eval_expandBasisWord {N : ℕ} {J : Type*} :
    letI : Module (Polynomial ℂ) (BorelCohomologyRing Z ℂ) := Module.compHom (BorelCohomologyRing Z ℂ) (Polynomial.aeval (R := ℂ)
      (borelLambda Z ℂ)).toRingHom
    ∀ (basis : Fin N → (BorelCohomologyRing Z ℂ))
      (E : List (BorelCohomologyRing Z ℂ) → Module.Dual (Polynomial ℂ) (BorelCohomologyRing Z ℂ))
      (hadd : ∀ (pre post : List (BorelCohomologyRing Z ℂ)) (x y : (BorelCohomologyRing Z ℂ)),
        E (pre ++ (x + y) :: post) = E (pre ++ x :: post) + E (pre ++ y :: post))
      (hsmul : ∀ (pre post : List (BorelCohomologyRing Z ℂ)) (c : Polynomial ℂ) (x : (BorelCohomologyRing Z ℂ)),
        E (pre ++ (c • x) :: post) = c • E (pre ++ x :: post))
      (bulk : J → (BorelCohomologyRing Z ℂ)) (bc : J → Fin N →₀ Polynomial ℂ)
      (hbc : ∀ j, bulk j = (bc j).sum (fun i c => c • basis i))
      (pre : List (BorelCohomologyRing Z ℂ)) (w : List J),
      E (pre ++ w.map bulk) =
        (expandBasisWord bc w).sum (fun y c => c • E (pre ++ y.map basis)) := by
  letI : Module (Polynomial ℂ) (BorelCohomologyRing Z ℂ) := Module.compHom (BorelCohomologyRing Z ℂ) (Polynomial.aeval (R := ℂ)
    (borelLambda Z ℂ)).toRingHom
  intro basis E hadd hsmul bulk bc hbc pre w
  classical
  have slot_zero : ∀ (pre post : List (BorelCohomologyRing Z ℂ)), E (pre ++ (0 : (BorelCohomologyRing Z ℂ)) :: post) = 0 := by
    intro pre post
    have h := hsmul pre post (0 : Polynomial ℂ) (0 : (BorelCohomologyRing Z ℂ))
    simpa using h
  have slot_sum : ∀ (f : Fin N →₀ Polynomial ℂ) (pre post : List (BorelCohomologyRing Z ℂ)),
      E (pre ++ (f.sum (fun i c => c • basis i)) :: post) =
        f.sum (fun i c => c • E (pre ++ basis i :: post)) := by
    intro f pre post
    induction f using Finsupp.induction_linear with
    | zero =>
      simpa [Finsupp.sum_zero_index] using slot_zero pre post
    | add f g ihf ihg =>
      have hfg : (f + g).sum (fun i c => c • basis i) =
          f.sum (fun i c => c • basis i) + g.sum (fun i c => c • basis i) := by
        rw [Finsupp.sum_add_index']
        · intro i
          simp
        · intro i b1 b2
          rw [add_smul]
      have hfgR : (f + g).sum (fun i c => c • E (pre ++ basis i :: post)) =
          f.sum (fun i c => c • E (pre ++ basis i :: post)) +
            g.sum (fun i c => c • E (pre ++ basis i :: post)) := by
        rw [Finsupp.sum_add_index']
        · intro i
          simp
        · intro i b1 b2
          rw [add_smul]
      rw [hfg, hadd, ihf, ihg, hfgR]
    | single a b =>
      rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
      exact hsmul pre post b (basis a)
  induction w generalizing pre with
  | nil =>
    rw [expandBasisWord]
    simp only [List.map_nil]
    rw [Finsupp.sum_single_index (by simp)]
    simp
  | cons j w ih =>
    have h1 : E (pre ++ (j :: w).map bulk) =
        (bc j).sum (fun i c => c • E (pre ++ basis i :: w.map bulk)) := by
      change E (pre ++ bulk j :: w.map bulk) =
        (bc j).sum (fun i c => c • E (pre ++ basis i :: w.map bulk))
      rw [hbc j]
      exact slot_sum (bc j) pre (w.map bulk)
    rw [h1, expandBasisWord]
    let Hpre : List (Fin N) → Polynomial ℂ → Module.Dual (Polynomial ℂ) (BorelCohomologyRing Z ℂ) :=
      fun y c => c • E (pre ++ y.map basis)
    have Hlin0 : ∀ y : List (Fin N), Hpre y 0 = 0 := by
      intro y; simp [Hpre]
    have Hlinadd : ∀ (y : List (Fin N)) (a b : Polynomial ℂ),
        Hpre y (a + b) = Hpre y a + Hpre y b := by
      intro y a b; simp [Hpre, add_smul]
    have hsum_smul_c : ∀ (g : List (Fin N) →₀ Polynomial ℂ) (c : Polynomial ℂ),
        g.sum (fun y d => c • Hpre y d) = c • g.sum Hpre := by
      intro g c
      rw [Finsupp.sum, Finsupp.sum, Finset.smul_sum]
    rw [Finsupp.sum_sum_index (h := Hpre) Hlin0 Hlinadd]
    apply Finsupp.sum_congr
    intro i _
    let c := (bc j) i
    change c • E (pre ++ basis i :: w.map bulk) =
      (c • Finsupp.mapDomain (List.cons i) (expandBasisWord bc w)).sum Hpre
    rw [Finsupp.sum_smul_index (h := Hpre) (by intro y; exact Hlin0 y)]
    have hfun : (fun y d => Hpre y (c * d)) = fun y d => c • Hpre y d := by
      funext y d
      dsimp only [Hpre]
      rw [mul_smul]
    rw [hfun, hsum_smul_c,
      Finsupp.sum_mapDomain_index (h := Hpre) Hlin0 Hlinadd]
    congr 1
    rw [show pre ++ basis i :: w.map bulk = (pre ++ [basis i]) ++ w.map bulk by simp,
      ih (pre ++ [basis i])]
    apply Finsupp.sum_congr
    intro y _
    dsimp only [Hpre]
    congr 2
    simp [List.append_assoc]

/-- The normalized bulk coefficient of a bulk word expands as a finite linear combination
of basis-word evaluations with the same coefficients. -/
theorem descendantBulkCoefficient_basis_expand {N : ℕ} {J : Type*} [LinearOrder J] :
    letI : Module (Polynomial ℂ) (BorelCohomologyRing Z ℂ) := Module.compHom (BorelCohomologyRing Z ℂ) (Polynomial.aeval (R := ℂ)
      (borelLambda Z ℂ)).toRingHom
    ∀ (basis : Fin N → (BorelCohomologyRing Z ℂ))
      (E : List (BorelCohomologyRing Z ℂ) → Module.Dual (Polynomial ℂ) (BorelCohomologyRing Z ℂ))
      (hadd : ∀ (pre post : List (BorelCohomologyRing Z ℂ)) (x y : (BorelCohomologyRing Z ℂ)),
        E (pre ++ (x + y) :: post) = E (pre ++ x :: post) + E (pre ++ y :: post))
      (hsmul : ∀ (pre post : List (BorelCohomologyRing Z ℂ)) (c : Polynomial ℂ) (x : (BorelCohomologyRing Z ℂ)),
        E (pre ++ (c • x) :: post) = c • E (pre ++ x :: post))
      (bulk : J → (BorelCohomologyRing Z ℂ)) (bc : J → Fin N →₀ Polynomial ℂ)
      (hbc : ∀ j, bulk j = (bc j).sum (fun i c => c • basis i))
      (odd : J → Bool) (m : J →₀ ℕ)
      (hno : ¬ ∃ j ∈ m.support, odd j = true ∧ 1 < m j)
      (pre : List (BorelCohomologyRing Z ℂ)),
      descendantBulkCoefficient odd m (fun w => E (pre ++ w.map bulk)) =
        (∑ w ∈ (Finsupp.toMultiset m).toList.permutations.toFinset,
          algebraMap ℚ (Polynomial ℂ)
            ((((Finsupp.toMultiset m).toList.length.factorial : ℚ)⁻¹) *
              ((-1 : ℚ) ^ ((Finsupp.toMultiset m).toList.countP odd *
                ((Finsupp.toMultiset m).toList.countP odd - 1) / 2 +
                  monomialInversionCount odd w)))
            • expandBasisWord bc w).sum
          (fun y c => c • E (pre ++ y.map basis)) := by
  letI : Module (Polynomial ℂ) (BorelCohomologyRing Z ℂ) := Module.compHom (BorelCohomologyRing Z ℂ) (Polynomial.aeval (R := ℂ)
    (borelLambda Z ℂ)).toRingHom
  intro basis E hadd hsmul bulk bc hbc odd m hno pre
  classical
  letI : DecidableEq J := Classical.decEq J
  letI : DecidableEq (List J) := Classical.decEq (List J)
  have hEval : ∀ w : List J, E (pre ++ w.map bulk) =
      (expandBasisWord bc w).sum (fun y c => c • E (pre ++ y.map basis)) := fun w =>
    eval_expandBasisWord (Z := Z) basis E hadd hsmul bulk bc hbc pre w
  have rat_smul_eqal : ∀ (r : ℚ) (x : Module.Dual (Polynomial ℂ) (BorelCohomologyRing Z ℂ)),
      r • x = algebraMap ℚ (Polynomial ℂ) r • x := fun r x =>
    (IsScalarTower.algebraMap_smul (Polynomial ℂ) r x).symm
  have hlam0 : ∀ y : List (Fin N),
      (fun c : Polynomial ℂ => c • E (pre ++ y.map basis)) 0 = 0 := by
    intro y; simp
  have hlamadd : ∀ (y : List (Fin N)) (a b : Polynomial ℂ),
      (fun c : Polynomial ℂ => c • E (pre ++ y.map basis)) (a + b) =
        (fun c : Polynomial ℂ => c • E (pre ++ y.map basis)) a +
          (fun c : Polynomial ℂ => c • E (pre ++ y.map basis)) b := by
    intro y a b; simp [add_smul]
  have hsum_smul_f : ∀ (f : (List (Fin N)) →₀ Polynomial ℂ) (c : Polynomial ℂ),
      (c • f).sum (fun y c => c • E (pre ++ y.map basis)) =
        c • f.sum (fun y c => c • E (pre ++ y.map basis)) := by
    intro f c
    have h0 : ∀ y : List (Fin N),
        (fun (y : List (Fin N)) (c : Polynomial ℂ) => c • E (pre ++ y.map basis)) y 0 = 0 := by
      intro y; simp
    rw [Finsupp.sum_smul_index (g := f) (b := c)
      (h := fun (y : List (Fin N)) (d : Polynomial ℂ) => d • E (pre ++ y.map basis)) h0]
    have hfun : (fun (y : List (Fin N)) (d : Polynomial ℂ) =>
          (c * d) • E (pre ++ y.map basis)) =
        fun (y : List (Fin N)) (d : Polynomial ℂ) =>
          c • (d • E (pre ++ y.map basis)) := by
      funext y d
      rw [mul_smul]
    rw [hfun, Finsupp.sum, Finsupp.sum, Finset.smul_sum]
  have hsum_finset : ∀ (s : Finset (List J))
      (f : List J → (List (Fin N)) →₀ Polynomial ℂ),
      (∑ w ∈ s, f w).sum (fun y c => c • E (pre ++ y.map basis)) =
        ∑ w ∈ s, (f w).sum (fun y c => c • E (pre ++ y.map basis)) := by
    intro s f
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      rw [Finsupp.sum_add_index']
      · rw [ih]
      · intro y; exact hlam0 y
      · intro y b1 b2; exact hlamadd y b1 b2
  rw [descendantBulkCoefficient_eq_sum_words odd m (fun w => E (pre ++ w.map bulk)) hno]
  rw [rat_smul_eqal ((Finsupp.toMultiset m).toList.length.factorial : ℚ)⁻¹]
  rw [Finset.smul_sum]
  rw [hsum_finset]
  apply Finset.sum_congr (ι := List J)
    (M := Module.Dual (Polynomial ℂ) (BorelCohomologyRing Z ℂ))
  · ext x; simp
  · intro x hx
    rw [rat_smul_eqal ((-1 : ℚ) ^ ((Finsupp.toMultiset m).toList.countP odd *
        ((Finsupp.toMultiset m).toList.countP odd - 1) / 2 +
          monomialInversionCount odd x)), smul_smul, ← map_mul]
    rw [hEval x, hsum_smul_f]

end HodgeAtoms
