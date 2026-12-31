module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_inputs
public import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.borel_stage_restriction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_stage_lines
import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient.degree.api

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_stage_uniform
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_stage_cap_transfer
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_cap_reindex
import HodgeAtoms.Nodes.change.finite_borel_descendant_coefficient.contact.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.descendant_divisor.section_pairing
import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback.api

public section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory
open HodgeAtoms.Stack TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped BigOperators MonObj

namespace HodgeAtoms

attribute [local instance] Classical.propDecidable

local notation "T1" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Hβ" ":" X =>
  (fun j => (TopCat.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) X j : Type))

set_option backward.isDefEq.respectTransparency false in
/-- Multiplying the final insertion by two powers of degree-two classes multiplies
the external product by the corresponding powers of their pullbacks, in order. -/
theorem contact_external_product_powers {X Y : TopCat.{0}} (n : ℕ)
    (pr : Fin (n + 1) → (X ⟶ Y)) (gam : Fin (n + 1) → OrdinaryCohomologyRing Y ℂ)
    (c d : (Hβ : Y) 2) (l r : ℕ) :
    let pull := (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
      (M := ModuleCat.of ℂ ℂ) (pr (Fin.last n)) 2).hom
    externalCupProduct ℂ (n + 1) pr (Function.update gam (Fin.last n)
      (DirectSum.of (Hβ : Y) 2 c ^ l * DirectSum.of (Hβ : Y) 2 d ^ r * gam (Fin.last n))) =
      DirectSum.of (Hβ : X) 2 (pull c) ^ l * DirectSum.of (Hβ : X) 2 (pull d) ^ r *
        externalCupProduct ℂ (n + 1) pr gam := by
  intro pull
  let last := Fin.last n
  have one (u : (Hβ : Y) 2) (a : ℕ) (v : Fin (n + 1) → OrdinaryCohomologyRing Y ℂ) :
      externalCupProduct ℂ (n + 1) pr (Function.update v last
        (DirectSum.of (Hβ : Y) 2 u ^ a * v last)) =
        DirectSum.of (Hβ : X) 2 (pull u) ^ a * externalCupProduct ℂ (n + 1) pr v := by
    induction a with
    | zero => simp
    | succ a ih =>
      have h := externalCupProduct_update_mul_even ℂ (n + 1) pr last even_two u
        (Function.update v last (DirectSum.of (Hβ : Y) 2 u ^ a * v last))
      have hp : ordinaryCohomologyPullback ℂ (pr last).hom (DirectSum.of (Hβ : Y) 2 u) =
          DirectSum.of (Hβ : X) 2 (pull u) := by
        change (ordinaryCohomologyPullback ℂ (pr last).hom).toLinearMap _ = _
        rw [ordinaryCohomologyPullback_toLinearMap, ← DirectSum.lof_eq_of ℂ, DirectSum.lmap_lof]
        rfl
      rw [Function.update_self, Function.update_idem, hp, ih] at h
      rw [pow_succ', pow_succ', mul_assoc, mul_assoc]
      exact h
  have h := one c l (Function.update gam last (DirectSum.of (Hβ : Y) 2 d ^ r * gam last))
  rw [Function.update_self, Function.update_idem, one d r gam] at h
  rw [mul_assoc, mul_assoc]
  exact h

/-- Shift the contact word by q cotangent caps and an extra character cap,
and put the resulting linear relation in the common degree used for integration. -/
theorem contact_shifted_chow_word_last {Y B : TopCat} {n st b : ℕ}
    {F : FiniteBorelDescendantStage PUnit.{1} (n + 1) st b Y B}
    {ESt lamSt : DirectSum ℕ (Hβ : Y)} (O : ContactStageOperators F ESt lamSt)
    (K : Finset ℕ) (l e : ℕ) (N : ℕ → ℕ)
    (s : Finset ℕ) (k i a : ℕ → ℕ)
    (hnat : (MvPolynomial.X false ^ e *
        ∏ r ∈ K, (MvPolynomial.X true + r • MvPolynomial.X false) ^ N r :
          MvPolynomial Bool ℕ) =
      ∑ j ∈ s, a j • (MvPolynomial.X true ^ i j * MvPolynomial.X false ^ k j))
    (hdeg : ∀ j ∈ s, i j + k j = e + ∑ r ∈ K, N r)
    (hw : O.divisor.op * O.weight.op ^ l * O.psi ^ e *
      ((K.sort (· ≤ ·)).map fun r : ℕ => (O.divisor.op + (r : ℚ) • O.psi) ^ N r).prod = 0)
    (q : ℕ) (m : ℤ) (vir : rationalChowGroup (F.M PUnit.unit).X m)
    (m₀ : ℤ) (h₀ : m₀ = m - q - ((l + 1 + 1 + (e + ∑ r ∈ K, N r) : ℕ) : ℤ))
    (hd : ∀ j : ↥s, m - ((q + k j.1 : ℕ) : ℤ) =
      m₀ + ((l + 1 : ℕ) : ℤ) + ((i j.1 + 1 : ℕ) : ℤ)) :
    letI := O.inv
    letI := O.divisor.inv
    letI := O.weight.inv
    let M := F.M PUnit.unit
    let hM := F.hM PUnit.unit
    ∑ j ∈ s.attach, (a j.1 : ℚ) • rationalChowReindex
      (show m₀ + ((l + 1 : ℕ) : ℤ) + ((i j.1 + 1 : ℕ) : ℤ) -
        ((i j.1 + 1 : ℕ) : ℤ) - ((l + 1 : ℕ) : ℤ) = m₀ by omega)
      (firstChernChowOperationIter M hM O.weight.line (l + 1)
        (m₀ + ((l + 1 : ℕ) : ℤ) + ((i j.1 + 1 : ℕ) : ℤ) - ((i j.1 + 1 : ℕ) : ℤ))
        (firstChernChowOperationIter M hM O.divisor.line (i j.1 + 1)
          (m₀ + ((l + 1 : ℕ) : ℤ) + ((i j.1 + 1 : ℕ) : ℤ))
          (rationalChowReindex (hd j)
            (firstChernChowOperationIter M hM O.cot (q + k j.1) m vir)))) = 0 := by
  subst m₀
  let := O.inv
  let := O.divisor.inv
  let := O.weight.inv
  intro M hM
  let D := e + ∑ r ∈ K, N r
  have hp := O.apply
  rw [O.mark] at hp
  have hw' : O.divisor.op * O.weight.op ^ (l + 1) * O.psi ^ e *
      ((K.sort (· ≤ ·)).map fun r : ℕ => (O.divisor.op + (r : ℚ) • O.psi) ^ N r).prod = 0 := by
    rw [pow_succ', ← mul_assoc, O.commute.2.1.eq]
    simp only [mul_assoc]
    simpa only [mul_assoc, mul_zero] using congrArg (O.weight.op * ·) hw
  have hsum := contact_chow_expansion_of_word M hM O.divisor.line O.cot O.weight.line
    K (l + 1) e N s k i a hnat hdeg O.divisor.op O.psi O.weight.op
    O.divisor.apply hp O.weight.apply hw' (m - q)
    (firstChernChowOperationIter M hM O.cot q m vir)
  refine Eq.trans ?_ hsum
  apply Finset.sum_congr rfl
  intro j _
  exact congrArg ((a j.1 : ℚ) • ·) (contact_cap_reindex M hM O.divisor.line O.cot
    O.weight.line m vir q (k j.1) (i j.1) (l + 1) D (hdeg _ j.2)).symm

/-- On a singleton stage the contact word annihilates every shifted coefficient sum
with both the character and the divisor inserted at the final mark. -/
theorem contact_transfer_singleton_last {Dg : Type*} [Zero Dg] {Y B : TopCat}
    (δ : Dg) (n st b : ℕ) (F : FiniteBorelDescendantStage PUnit.{1} (n + 1) st b Y B)
    {ESt lamSt : DirectSum ℕ (Hβ : Y)} (O : ContactStageOperators F ESt lamSt)
    (K : Finset ℕ) (l e : ℕ) (N : ℕ → ℕ)
    (s : Finset ℕ) (k i a : ℕ → ℕ)
    (hnat : (MvPolynomial.X false ^ e *
        ∏ r ∈ K, (MvPolynomial.X true + r • MvPolynomial.X false) ^ N r :
          MvPolynomial Bool ℕ) =
      ∑ j ∈ s, a j • (MvPolynomial.X true ^ i j * MvPolynomial.X false ^ k j))
    (hdeg : ∀ j ∈ s, i j + k j = e + ∑ r ∈ K, N r)
    (hw : O.divisor.op * O.weight.op ^ l * O.psi ^ e *
      ((K.sort (· ≤ ·)).map fun r : ℕ => (O.divisor.op + (r : ℚ) • O.psi) ^ N r).prod = 0)
    (hst : ¬ (δ = 0 ∧ n + 1 < 3))
    (q : ℕ) (gam : Fin (n + 1) → DirectSum ℕ (Hβ : Y)) :
    ∑ j ∈ s, (a j : ℂ) •
      finiteBorelDescendantCoefficient δ (Finset.univ : Finset PUnit.{1})
        (fun _ => δ) (fun _ => True) (by intro _; simp)
        (F.reindex (fun x : ↥(Finset.univ : Finset PUnit.{1}) => x.1))
        (Function.update gam (Fin.last n)
          (lamSt ^ (l + 1) * ESt ^ (i j + 1) * gam (Fin.last n)))
        (fun idx => if idx.val = n then q + k j else 0) = 0 := by
  classical
  let := F.hausdorff
  let := F.charts
  let := F.compact
  let := F.integral
  let := F.noetherian
  let := F.projective
  let := F.finiteType
  let := O.smooth
  let := O.sep
  let := O.countable
  let := O.inv
  let := O.divisor.inv
  let := O.weight.inv
  let M := F.M PUnit.unit
  let hM := F.hM PUnit.unit
  let m := F.v PUnit.unit + (st : ℤ)
  let vir : rationalChowGroup M.X m :=
    (Equiv.ofBijective _ (F.homotopy PUnit.unit)).symm (F.cone PUnit.unit)
  let D := e + ∑ r ∈ K, N r
  let m₀ := m - q - ((l + 1 + 1 + D : ℕ) : ℤ)
  let dim := fun j : ↥s => m₀ + ((l + 1 : ℕ) : ℤ) + ((i j.1 + 1 : ℕ) : ℤ)
  have hd (j : ↥s) : m - ((q + k j.1 : ℕ) : ℤ) = dim j := by
    have hj : i j.1 + k j.1 = D := hdeg _ j.2
    unfold dim m₀
    omega
  let y := fun j : ↥s => rationalChowReindex (hd j)
    (firstChernChowOperationIter M hM O.cot (q + k j.1) m vir)
  have hsum := contact_shifted_chow_word_last O K l e N s k i a hnat hdeg hw q m vir m₀ rfl hd
  let P := StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map F.P.hom))
  have hP : IsSeparatedDMFiniteType P := F.hP
  let E : StackFiniteLocallyFreeModule P.X := O.divisor.bundle
  let W : StackFiniteLocallyFreeModule P.X := O.weight.bundle
  have iE := etaleModuleHasRank_one_isInvertible _
    (stackFiniteLocallyFree_toEtale_hasRank hP.1 E 1 O.divisor.rank)
  have iW := etaleModuleHasRank_one_isInvertible _
    (stackFiniteLocallyFree_toEtale_hasRank hP.1 W 1 O.weight.rank)
  let pull := (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
      (M := ModuleCat.of ℂ ℂ) (F.pr (Fin.last n)) 2).hom
  have p₀ := @virtualBorelPushforward_of_chow_contact_relation F.P
    F.integral F.noetherian F.projective F.finiteType O.d O.smooth O.sep O.countable hP
  have p₁ := @p₀ O.divisor.bundle O.weight.bundle O.divisor.rank O.weight.rank iE iW
    O.divisor.ambient O.weight.ambient O.divisor.identify O.weight.identify
  have p₂a := @p₁ M hM (F.ev PUnit.unit) (F.proper PUnit.unit)
  have p₂b := @p₂a O.divisor.line O.weight.line O.divisor.inv O.weight.inv
  have p₂ := @p₂b (by exact O.divisor.pull) (by exact O.weight.pull)
  have p₃ := @p₂ B inferInstance F.hausdorff b F.charts F.compact F.orientation F.p
    (pull O.divisor.c) (pull O.weight.c) O.divisor.chern O.weight.chern
  have p₄ := @p₃ (externalCupProduct ℂ (n + 1) F.pr gam) m₀ (↥s) s.attach
    (fun _ => l + 1) (fun j => i j.1 + 1) (fun j => (a j.1 : ℚ)) y
  have hpush := p₄ hsum
  rw [← Finset.sum_attach]
  refine Eq.trans ?_ hpush
  apply Finset.sum_congr rfl
  intro j _
  have he : DirectSum.of (Hβ : Y) 2 O.divisor.c =
      ESt := O.divisor.degree
  have hl : DirectSum.of (Hβ : Y) 2 O.weight.c =
      lamSt := O.weight.degree
  conv_lhs =>
    rw [← he]
    rw (occs := .pos [1]) [← hl]
    rw [contact_coefficient_of_last_cap δ hst F O.cot O.mark _ _ (dim j) (hd j)]
  simp only [contact_external_product_powers, Rat.cast_natCast]
  rfl

/-- Shift the contact word by q cotangent caps and an extra character cap,
and put the resulting linear relation in the common degree used for integration. -/
theorem contact_shifted_chow_word {Y B : TopCat} {n st b : ℕ}
    {F : FiniteBorelDescendantStage PUnit.{1} (n + 2) st b Y B}
    {ESt lamSt : DirectSum ℕ (Hβ : Y)} (O : ContactStageOperators F ESt lamSt)
    (K : Finset ℕ) (l e : ℕ) (N : ℕ → ℕ)
    (s : Finset ℕ) (k i a : ℕ → ℕ)
    (hnat : (MvPolynomial.X false ^ e *
        ∏ r ∈ K, (MvPolynomial.X true + r • MvPolynomial.X false) ^ N r :
          MvPolynomial Bool ℕ) =
      ∑ j ∈ s, a j • (MvPolynomial.X true ^ i j * MvPolynomial.X false ^ k j))
    (hdeg : ∀ j ∈ s, i j + k j = e + ∑ r ∈ K, N r)
    (hw : O.divisor.op * O.weight.op ^ l * O.psi ^ e *
      ((K.sort (· ≤ ·)).map fun r : ℕ => (O.divisor.op + (r : ℚ) • O.psi) ^ N r).prod = 0)
    (q : ℕ) (m : ℤ) (vir : rationalChowGroup (F.M PUnit.unit).X m)
    (m₀ : ℤ) (h₀ : m₀ = m - q - ((l + 1 + 1 + (e + ∑ r ∈ K, N r) : ℕ) : ℤ))
    (hd : ∀ j : ↥s, m - ((q + k j.1 : ℕ) : ℤ) =
      m₀ + ((l + 1 : ℕ) : ℤ) + ((i j.1 + 1 : ℕ) : ℤ)) :
    letI := O.inv
    letI := O.divisor.inv
    letI := O.weight.inv
    let M := F.M PUnit.unit
    let hM := F.hM PUnit.unit
    ∑ j ∈ s.attach, (a j.1 : ℚ) • rationalChowReindex
      (show m₀ + ((l + 1 : ℕ) : ℤ) + ((i j.1 + 1 : ℕ) : ℤ) -
        ((i j.1 + 1 : ℕ) : ℤ) - ((l + 1 : ℕ) : ℤ) = m₀ by omega)
      (firstChernChowOperationIter M hM O.weight.line (l + 1)
        (m₀ + ((l + 1 : ℕ) : ℤ) + ((i j.1 + 1 : ℕ) : ℤ) - ((i j.1 + 1 : ℕ) : ℤ))
        (firstChernChowOperationIter M hM O.divisor.line (i j.1 + 1)
          (m₀ + ((l + 1 : ℕ) : ℤ) + ((i j.1 + 1 : ℕ) : ℤ))
          (rationalChowReindex (hd j)
            (firstChernChowOperationIter M hM O.cot (q + k j.1) m vir)))) = 0 := by
  exact contact_shifted_chow_word_last O K l e N s k i a hnat hdeg hw q m vir m₀ h₀ hd

/-- On a singleton stage the contact word annihilates every shifted coefficient sum
with both the character and the divisor inserted at the final mark. -/
theorem contact_transfer_singleton {Dg : Type*} [Zero Dg] {Y B : TopCat}
    (δ : Dg) (n st b : ℕ) (F : FiniteBorelDescendantStage PUnit.{1} (n + 2) st b Y B)
    {ESt lamSt : DirectSum ℕ (Hβ : Y)} (O : ContactStageOperators F ESt lamSt)
    (K : Finset ℕ) (l e : ℕ) (N : ℕ → ℕ)
    (s : Finset ℕ) (k i a : ℕ → ℕ)
    (hnat : (MvPolynomial.X false ^ e *
        ∏ r ∈ K, (MvPolynomial.X true + r • MvPolynomial.X false) ^ N r :
          MvPolynomial Bool ℕ) =
      ∑ j ∈ s, a j • (MvPolynomial.X true ^ i j * MvPolynomial.X false ^ k j))
    (hdeg : ∀ j ∈ s, i j + k j = e + ∑ r ∈ K, N r)
    (hw : O.divisor.op * O.weight.op ^ l * O.psi ^ e *
      ((K.sort (· ≤ ·)).map fun r : ℕ => (O.divisor.op + (r : ℚ) • O.psi) ^ N r).prod = 0)
    (hst : ¬ (δ = 0 ∧ n + 2 < 3))
    (q : ℕ) (gam : Fin (n + 2) → DirectSum ℕ (Hβ : Y)) :
    ∑ j ∈ s, (a j : ℂ) •
      finiteBorelDescendantCoefficient δ (Finset.univ : Finset PUnit.{1})
        (fun _ => δ) (fun _ => True) (by intro _; simp)
        (F.reindex (fun x : ↥(Finset.univ : Finset PUnit.{1}) => x.1))
        (Function.update gam (Fin.last (n + 1))
          (lamSt ^ (l + 1) * ESt ^ (i j + 1) * gam (Fin.last (n + 1))))
        (fun idx => if idx.val = n + 1 then q + k j else 0) = 0 := by
  exact contact_transfer_singleton_last δ (n+1) st b F O K l e N s k i a hnat hdeg hw hst q gam

/-- Transfer an annihilating product on one mixed Chow group through the evaluation map. -/
theorem contact_stage_transfer_of_word
    (Y : SmoothProjectiveComplexVariety)
    [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (δ : effectiveNumericalCurveClasses Y.structureMap) (n st : ℕ)
    (E : BorelCohomologyRing (ComplexPoint Y.over) ℂ)
    (F : FiniteBorelDescendantStage PUnit.{1} (n + 2) st (2 * st)
      (borelApproximation (ComplexPoint Y.over) st) (borelApproximation PUnit.{1} st))
    (O : ContactStageOperators F
      (borelStageRestriction (ComplexPoint Y.over) st E)
      (borelStageRestriction (ComplexPoint Y.over) st (borelLambda (ComplexPoint Y.over) ℂ)))
    (K : Finset ℕ) (l e : ℕ) (N : ℕ → ℕ)
    (s : Finset ℕ) (k i a : ℕ → ℕ)
    (hnat : (MvPolynomial.X false ^ e *
        ∏ r ∈ K, (MvPolynomial.X true + r • MvPolynomial.X false) ^ N r :
          MvPolynomial Bool ℕ) =
      ∑ j ∈ s, a j • (MvPolynomial.X true ^ i j * MvPolynomial.X false ^ k j))
    (hdeg : ∀ j ∈ s, i j + k j = e + ∑ r ∈ K, N r)
    (hw : O.divisor.op * O.weight.op ^ l * O.psi ^ e *
      ((K.sort (· ≤ ·)).map fun r : ℕ => (O.divisor.op + (r : ℚ) • O.psi) ^ N r).prod = 0)
    (hst : ¬ (δ = 0 ∧ n + 2 < 3))
    (q : ℕ) (gam : Fin (n + 2) → DirectSum ℕ (Hβ : borelApproximation (ComplexPoint Y.over) st)) :
    let lamSt := borelStageRestriction (ComplexPoint Y.over) st (borelLambda (ComplexPoint Y.over) ℂ)
    let ESt := borelStageRestriction (ComplexPoint Y.over) st E
    ∑ j ∈ s, (a j : ℂ) •
      finiteBorelDescendantCoefficient δ (Finset.univ : Finset PUnit.{1})
        (fun _ => δ) (fun _ => True) (by intro _; simp)
        (F.reindex (fun x : ↥(Finset.univ : Finset PUnit.{1}) => x.1))
        (Function.update gam (Fin.last (n + 1))
          (lamSt ^ (l + 1) * ESt ^ (i j + 1) * gam (Fin.last (n + 1))))
        (fun idx => if idx.val = n + 1 then q + k j else 0) = 0 := by
  exact contact_transfer_singleton δ n st (2 * st) F O K l e N s k i a hnat hdeg hw hst q gam

end HodgeAtoms
