module

public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_convergent_value
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.family_ring
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.family_value
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.twist_hom
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.solution_degree
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.solution_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_tangent_first_chern_degree
import HodgeAtoms.Nodes.«def».iritani.center_substitution.marked_factor_pair
import HodgeAtoms.Nodes.«def».iritani.center_substitution.marked_slices
import HodgeAtoms.Nodes.«def».iritani.center_substitution.marked_cone
import HodgeAtoms.Nodes.«def».iritani.center_substitution.convergent_of_marked
import HodgeAtoms.Nodes.«def».iritani.center_substitution.marked_kernel
import HodgeAtoms.Nodes.«def».iritani.center_substitution.marked_push
import HodgeAtoms.Nodes.«def».iritani.center_substitution.pushed_pair
import HodgeAtoms.Nodes.«def».iritani.center_substitution.extend_exponents
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.solution_value_eq
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.solution_link
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.solution_data_exists

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical DirectSum

namespace HodgeAtoms

set_option cleanup.letToHave false

/-- A change of exponents carries a convergent value of `M(τ)v`, with a constant coefficient of
degree two, to the convergent value for the pushed series. -/
theorem OrdinaryFourierSolutionConvergentValue.push (Y : SmoothProjectiveComplexVariety)
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom]
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.structureMap]
    [IsProper (Y.over.left ↘ Spec (.of Complex))]
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left)
      (Y.over.left ↘ Spec (.of Complex))]
    {L L' J J' : Type} [AddCommGroup L] [AddCommGroup L'] [LinearOrder J] [LinearOrder J']
    (θ : J → ℤ) (θ' : J' → ℤ)
    (A : AddSubmonoid (L × (J →₀ ℕ))) (A' : AddSubmonoid (L' × (J' →₀ ℕ)))
    (hA : ∀ x ∈ A, {fs : List (L × (J →₀ ℕ)) |
      (∀ y ∈ fs, y ∈ A ∧ y ≠ 0) ∧ fs.sum = x}.Finite)
    (hA' : ∀ x ∈ A', {fs : List (L' × (J' →₀ ℕ)) |
      (∀ y ∈ fs, y ∈ A' ∧ y ≠ 0) ∧ fs.sum = x}.Finite)
    (e : effectiveNumericalCurveClasses Y.structureMap →+ L)
    (e' : effectiveNumericalCurveClasses Y.structureMap →+ L')
    (he : ∀ d, (e d, 0) ∈ A) (he' : ∀ d, (e' d, 0) ∈ A')
    (hinj : ∀ d, d ≠ 0 → e d ≠ 0)
    (hfib : ∀ x, {d | e d = x}.Finite) (hfib' : ∀ x, {d | e' d = x}.Finite)
    (wt rk : L × (J →₀ ℕ) →+ ℤ) (wt' : L' × (J' →₀ ℕ) →+ ℤ)
    (hrk : ∀ p ∈ A, p ≠ 0 → 0 < rk p)
    (hwt : ∀ d, wt (e d, 0) = 2 * numericalTangentFirstChernDegree
      (k := Complex) (X := Y.over.left) (TopologicalSpace.dim Y.over.left) d)
    (hwt' : ∀ l m, Even (wt' (l, m) - m.sum fun j k => (k : ℤ) * θ' j))
    (Φ : TwistKernel (familyTwist θ A hA) (familyTwist θ' A' hA'))
    (hΦwt : ∀ p q, p ∈ A → Φ.ker p q ≠ 0 → wt p = wt' q)
    (hΦzero : ∀ p, p ∈ A → Φ.ker p 0 ≠ 0 → p = 0)
    (hΦe : ∀ d, Φ.hom (novikovSeries θ A hA e (fun _ => 1) d) =
      novikovSeries θ' A' hA' e' (fun _ => 1) d)
    (a : J') (ha : (0, Finsupp.single a 1) ∈ A')
    (τ : L → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (v : L → (J →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (out : L → (J →₀ ℕ) → ℤ → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (c : ℂ) (h2 : τ 0 0 ∈ integerDegreePart ℂ
      (fun k : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k)) 2)
    (hp : FactorPair (familyTwist θ A hA) (integerDegreePart ℂ
      (fun k : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k))) wt c
      (fun s => if s = 0 then 0 else τ s.1 s.2) (fun s => v s.1 s.2))
    (h : OrdinaryFourierSolutionConvergentValue Y θ e τ v out) :
    OrdinaryFourierSolutionConvergentValue Y θ' e'
      (fun l m => if (l, m) ∈ (familyTwist θ' A' hA').K ∧ (familyTwist θ' A' hA').good (l, m) then
        ∑ p ∈ Φ.src (l, m), Φ.ker p (l, m) • τ p.1 p.2 else 0)
      (fun l m => if (l, m) ∈ (familyTwist θ' A' hA').K ∧ (familyTwist θ' A' hA').good (l, m) then
        ∑ p ∈ Φ.src (l, m), Φ.ker p (l, m) • v p.1 p.2 else 0)
      (fun l m z => if (l, m) ∈ (familyTwist θ' A' hA').K ∧
          (familyTwist θ' A' hA').good (l, m) then
        ∑ p ∈ Φ.src (l, m), Φ.ker p (l, m) • out p.1 p.2 z else 0) := by
  let H := OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ
  let Hc : ℤ → Submodule ℂ H := fun w => integerDegreePart ℂ
    (fun k : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k)) w
  let T : TwistData (L × (J →₀ ℕ)) := familyTwist θ A hA
  let T' : TwistData (L' × (J' →₀ ℕ)) := familyTwist θ' A' hA'
  obtain ⟨parts, hval, hsum⟩ :=
    (ordinaryFourierSolutionConvergentValue_iff Y θ e τ v out).mp h
  -- Mark the source exponent group by an integer mark.
  let eM : ((L × ℤ) × (J →₀ ℕ)) ≃+ ((L × (J →₀ ℕ)) × ℤ) :=
    { toFun := fun x => ((x.1.1, x.2), x.1.2)
      invFun := fun y => ((y.1.1, y.2), y.1.2)
      left_inv := fun x => by rcases x with ⟨⟨l, n⟩, m⟩; rfl
      right_inv := fun y => by rcases y with ⟨⟨l, m⟩, n⟩; rfl
      map_add' := fun x y => by
        rcases x with ⟨⟨l1, n1⟩, m1⟩
        rcases y with ⟨⟨l2, n2⟩, m2⟩
        rfl }
  let B : AddSubmonoid ((L × ℤ) × (J →₀ ℕ)) :=
    { carrier := {x | (eM x).1 ∈ A ∧ 0 ≤ (eM x).2}
      zero_mem' := by
        constructor
        · simpa using A.zero_mem
        · exact le_refl 0
      add_mem' := by
        rintro x y ⟨hx, hx0⟩ ⟨hy, hy0⟩
        constructor
        · rw [eM.map_add]
          exact A.add_mem hx hy
        · rw [eM.map_add]
          exact add_nonneg hx0 hy0 }
  have hBiff : ∀ x, x ∈ B ↔ (eM x).1 ∈ A ∧ 0 ≤ (eM x).2 := fun _ => Iff.rfl
  have hBfin : ∀ x ∈ B, {fs : List ((L × ℤ) × (J →₀ ℕ)) |
      (∀ y ∈ fs, y ∈ B ∧ y ≠ 0) ∧ fs.sum = x}.Finite :=
    fun x hx => finite_decompositions_marked A hA eM B hBiff x hx
  let U : TwistData ((L × ℤ) × (J →₀ ℕ)) := familyTwist θ B hBfin
  -- Mark the target exponent group.
  let eM' : ((L' × ℤ) × (J' →₀ ℕ)) ≃+ ((L' × (J' →₀ ℕ)) × ℤ) :=
    { toFun := fun x => ((x.1.1, x.2), x.1.2)
      invFun := fun y => ((y.1.1, y.2), y.1.2)
      left_inv := fun x => by rcases x with ⟨⟨l, n⟩, m⟩; rfl
      right_inv := fun y => by rcases y with ⟨⟨l, m⟩, n⟩; rfl
      map_add' := fun x y => by
        rcases x with ⟨⟨l1, n1⟩, m1⟩
        rcases y with ⟨⟨l2, n2⟩, m2⟩
        rfl }
  let B' : AddSubmonoid ((L' × ℤ) × (J' →₀ ℕ)) :=
    { carrier := {x | (eM' x).1 ∈ A' ∧ 0 ≤ (eM' x).2}
      zero_mem' := by
        constructor
        · simpa using A'.zero_mem
        · exact le_refl 0
      add_mem' := by
        rintro x y ⟨hx, hx0⟩ ⟨hy, hy0⟩
        constructor
        · rw [eM'.map_add]
          exact A'.add_mem hx hy
        · rw [eM'.map_add]
          exact add_nonneg hx0 hy0 }
  have hB'iff : ∀ x, x ∈ B' ↔ (eM' x).1 ∈ A' ∧ 0 ≤ (eM' x).2 := fun _ => Iff.rfl
  have hB'fin : ∀ x ∈ B', {fs : List ((L' × ℤ) × (J' →₀ ℕ)) |
      (∀ y ∈ fs, y ∈ B' ∧ y ≠ 0) ∧ fs.sum = x}.Finite :=
    fun x hx => finite_decompositions_marked A' hA' eM' B' hB'iff x hx
  let U' : TwistData ((L' × ℤ) × (J' →₀ ℕ)) := familyTwist θ' B' hB'fin
  let wtU : ((L × ℤ) × (J →₀ ℕ)) →+ ℤ :=
    { toFun := fun p => wt (eM p).1
      map_zero' := by simp
      map_add' := fun p q => by
        rw [eM.map_add]
        exact wt.map_add _ _ }
  let rkU : ((L × ℤ) × (J →₀ ℕ)) →+ ℤ :=
    { toFun := fun p => rk (eM p).1 + (eM p).2
      map_zero' := by simp
      map_add' := fun p q => by
        rw [eM.map_add]
        simp only [Prod.fst_add, Prod.snd_add]
        rw [rk.map_add]
        ring }
  let wtU' : ((L' × ℤ) × (J' →₀ ℕ)) →+ ℤ :=
    { toFun := fun p => wt' (eM' p).1
      map_zero' := by simp
      map_add' := fun p q => by
        rw [eM'.map_add]
        exact wt'.map_add _ _ }
  let E_T : effectiveNumericalCurveClasses Y.structureMap → TwistSeries T :=
    fun d => novikovSeries θ A hA e (fun _ => 1) d
  let E_T' : effectiveNumericalCurveClasses Y.structureMap → TwistSeries T' :=
    fun d => novikovSeries θ' A' hA' e' (fun _ => 1) d
  let E_U : effectiveNumericalCurveClasses Y.structureMap → TwistSeries U :=
    fun d => novikovSeries θ B hBfin (fun d => ((e d, (0 : ℤ)) : L × ℤ)) (fun _ => 1) d
  let E_U' : effectiveNumericalCurveClasses Y.structureMap → TwistSeries U' :=
    fun d => novikovSeries θ' B' hB'fin (fun d => ((e' d, (0 : ℤ)) : L' × ℤ)) (fun _ => 1) d
  -- The marked source families from the convergent value.
  let ι : (L × ℕ) →+ (L × ℤ) :=
    { toFun := fun p => (p.1, (p.2 : ℤ))
      map_zero' := Prod.ext rfl (by simp)
      map_add' := fun p q => Prod.ext rfl (by push_cast; rfl) }
  have hι : Function.Injective ι := by
    rintro ⟨l₁, n₁⟩ ⟨l₂, n₂⟩ hEq
    simp only [ι, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.mk.injEq] at hEq
    exact Prod.ext hEq.1 (Int.ofNat.inj hEq.2)
  let hτsrc : (L × ℕ) → (J →₀ ℕ) → H := fun l m =>
    if l.2 = (if l.1 = 0 ∧ m = 0 then 1 else 0) then τ l.1 m else 0
  let hvsrcc : (L × ℕ) → (J →₀ ℕ) → Polynomial H := fun l m =>
    if l.2 = 0 then v l.1 m else 0
  have hvalExt : OrdinaryFourierSolutionValue Y θ (fun d => ι (e d, (0 : ℕ))) (fun _ => 1)
      (Function.extend (ι : (L × ℕ) → (L × ℤ)) hτsrc 0)
      (Function.extend (ι : (L × ℕ) → (L × ℤ)) hvsrcc 0)
      (Function.extend (ι : (L × ℕ) → (L × ℤ)) parts 0) :=
    ordinaryFourierSolutionValue_extend Y θ (fun d => (e d, (0 : ℕ))) (fun _ => 1)
      ι hι hval
  let τext : (L × ℤ) → (J →₀ ℕ) → H :=
    Function.extend (ι : (L × ℕ) → (L × ℤ)) hτsrc 0
  let vext : (L × ℤ) → (J →₀ ℕ) → Polynomial H :=
    Function.extend (ι : (L × ℕ) → (L × ℤ)) hvsrcc 0
  let outext : (L × ℤ) → (J →₀ ℕ) → ℤ → H :=
    Function.extend (ι : (L × ℕ) → (L × ℤ)) parts 0
  let τU : ((L × ℤ) × (J →₀ ℕ)) → H := fun p => τext p.1 p.2
  let vU : ((L × ℤ) × (J →₀ ℕ)) → Polynomial H := fun p => vext p.1 p.2
  -- Solution data for the unmarked and marked source.
  obtain ⟨N, b, deg, B0, cor, hIn, u, hbu, hdu, hb, hSolT⟩ :=
    exists_solutionData_of_homogeneous Y θ e (fun _ => 1) A hA wt rk hrk
      e.map_zero rfl he hinj hfib hwt
  have hKU : ∀ p : ((L × ℤ) × (J →₀ ℕ)), p ∈ U.K ↔ (eM p).1 ∈ T.K ∧ 0 ≤ (eM p).2 := by
    intro p
    have h1 : p ∈ U.K ↔ p ∈ B := familyTwist_mem_K θ B hBfin p
    have h2 : (eM p).1 ∈ T.K ↔ (eM p).1 ∈ A := familyTwist_mem_K θ A hA (eM p).1
    exact h1.trans ((hBiff p).trans (and_congr h2.symm Iff.rfl))
  have hwtU : ∀ p : ((L × ℤ) × (J →₀ ℕ)), wtU p = wt (eM p).1 := fun _ => rfl
  have hE_sol : ∀ d p, (E_U d).coeff p =
      if (eM p).2 = 0 then (E_T d).coeff (eM p).1 else 0 := by
    intro d p
    rcases p with ⟨⟨l, n⟩, m⟩
    have hgood : (familyTwist θ B hBfin).good ((l, n), m) ↔
        (familyTwist θ A hA).good (l, m) := by
      rw [familyTwist_good, familyTwist_good]
    have hEU : (E_U d).coeff ((l, n), m) =
        if (((l, n), m) ∈ B ∧ (familyTwist θ B hBfin).good ((l, n), m)) then
          (if (((l, n), m) = (((e d, (0 : ℤ)) : L × ℤ), (0 : J →₀ ℕ))) then (1 : ℂ) else 0)
        else 0 := by
      change (novikovSeries θ B hBfin (fun d => ((e d, (0 : ℤ)) : L × ℤ))
        (fun _ => 1) d).coeff ((l, n), m) = _
      rw [novikovSeries_def, familySeries_coeff]
      simp only [familyTwist_mem_K θ B hBfin ((l, n), m)]
      by_cases h : (((l, n), m) ∈ B ∧ (familyTwist θ B hBfin).good ((l, n), m)) <;>
        by_cases h2 : (((l, n), m) : (L × ℤ) × (J →₀ ℕ)) =
          (((e d, (0 : ℤ)) : L × ℤ), (0 : J →₀ ℕ)) <;> simp [h, h2]
    have hET : (E_T d).coeff (l, m) =
        if ((l, m) ∈ A ∧ (familyTwist θ A hA).good (l, m)) then
          (if ((l, m) = (e d, (0 : J →₀ ℕ))) then (1 : ℂ) else 0)
        else 0 := by
      change (novikovSeries θ A hA e (fun _ => 1) d).coeff (l, m) = _
      rw [novikovSeries_def, familySeries_coeff]
      simp only [familyTwist_mem_K θ A hA (l, m)]
    change (E_U d).coeff ((l, n), m) =
      if n = 0 then (E_T d).coeff (l, m) else 0
    rw [hEU, hET]
    by_cases hn : n = 0
    · subst n
      have hB0 : (((l, 0), m) ∈ B) ↔ (l, m) ∈ A := by
        rw [hBiff]
        simp [eM]
      simp [hB0, hgood]
    · have hpne : (((l, n), m) : (L × ℤ) × (J →₀ ℕ)) ≠
          (((e d, (0 : ℤ)) : L × ℤ), (0 : J →₀ ℕ)) := by
        intro hEq
        exact hn (congrArg (fun x : (L × ℤ) × (J →₀ ℕ) => x.1.2) hEq)
      simp [hn, hpne]
  have hSolU : SolutionData U Hc wtU rkU E_U (basisSolution Y B0 cor b deg) b
      (fun i => (deg i : ℤ))
      (fun d => 2 * numericalTangentFirstChernDegree (k := Complex) (X := Y.over.left)
        (TopologicalSpace.dim Y.over.left) d) := by
    exact SolutionData.marked (e := eM) (hK := hKU) (hwt := hwtU)
      (wt' := wtU) (rk' := rkU) (E' := E_U) hSolT
      (fun p => rfl) hE_sol
  -- The marked source factor pair.
  let τ0 : (L × (J →₀ ℕ)) → H := fun s => if s = 0 then 0 else τ s.1 s.2
  let v0 : (L × (J →₀ ℕ)) → Polynomial H := fun s => v s.1 s.2
  have hp0 : FactorPair T Hc wt c τ0 v0 := hp
  have hgU : ∀ p : ((L × ℤ) × (J →₀ ℕ)), U.good p ↔ T.good (eM p).1 := by
    intro p
    change (familyTwist θ B hBfin).good p ↔ (familyTwist θ A hA).good (eM p).1
    rw [familyTwist_good, familyTwist_good]
    simp [eM]
  have htU : ∀ p : ((L × ℤ) × (J →₀ ℕ)),
      τU p = (if (eM p).2 = 0 then τ0 (eM p).1 else 0) +
        (if (eM p).1 = 0 ∧ (eM p).2 = 1 then τ 0 0 else 0) := by
    rintro ⟨⟨l, n⟩, m⟩
    change Function.extend (ι : (L × ℕ) → (L × ℤ)) hτsrc 0 (l, n) m =
      (if n = 0 then τ0 (l, m) else 0) +
        (if (l, m) = 0 ∧ n = 1 then τ 0 0 else 0)
    by_cases hnneg : n < 0
    · have hnr : (l, n) ∉ Set.range (ι : (L × ℕ) → (L × ℤ)) := by
        rintro ⟨⟨l', k⟩, hk⟩
        have h2 := congrArg Prod.snd hk
        simp only [ι, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at h2
        omega
      rw [Function.extend_apply' (f := (ι : (L × ℕ) → (L × ℤ)))
        (g := hτsrc) (e' := (0 : (L × ℤ) → (J →₀ ℕ) → H)) (b := (l, n)) hnr]
      have hn0 : n ≠ 0 := by omega
      have hn1 : n ≠ 1 := by omega
      simp [hn0, hn1]
    · have hnnonneg : 0 ≤ n := le_of_not_gt hnneg
      let k := n.toNat
      have hk : (k : ℤ) = n := Int.toNat_of_nonneg hnnonneg
      have hRange : (l, n) = ι (l, k) := by
        simp only [ι, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
        exact Prod.ext rfl hk.symm
      rw [hRange, hι.extend_apply hτsrc 0 (l, k), ← hk]
      change (if k = (if l = 0 ∧ m = 0 then 1 else 0) then τ l m else 0) =
        (if ((k : ℤ) = 0) then τ0 (l, m) else 0) +
          (if (l, m) = 0 ∧ (k : ℤ) = 1 then τ 0 0 else 0)
      by_cases hk0 : k = 0
      · rw [hk0]
        by_cases hq : l = 0 ∧ m = 0
        · rcases hq with ⟨rfl, rfl⟩
          simp [τ0]
        · have hqne : ((l, m) : L × (J →₀ ℕ)) ≠ 0 := fun h =>
            hq (Prod.ext_iff.mp h)
          simp [hq, τ0]
      · by_cases hk1 : k = 1
        · rw [hk1]
          by_cases hq : l = 0 ∧ m = 0
          · rcases hq with ⟨rfl, rfl⟩
            simp
          · simp [hq]
        · have hkz0 : (k : ℤ) ≠ 0 := by omega
          have hkz1 : (k : ℤ) ≠ 1 := by omega
          by_cases hq : l = 0 ∧ m = 0
          · simp [hq, hk0, hk1, hkz0, hkz1]
          · simp [hq, hk0, hk1, hkz0, hkz1]
  have hvU : ∀ p : ((L × ℤ) × (J →₀ ℕ)),
      vU p = if (eM p).2 = 0 then v0 (eM p).1 else 0 := by
    rintro ⟨⟨l, n⟩, m⟩
    change Function.extend (ι : (L × ℕ) → (L × ℤ)) hvsrcc 0 (l, n) m =
      if n = 0 then v0 (l, m) else 0
    by_cases hnneg : n < 0
    · have hnr : (l, n) ∉ Set.range (ι : (L × ℕ) → (L × ℤ)) := by
        rintro ⟨⟨l', k⟩, hk⟩
        have h2 := congrArg Prod.snd hk
        simp only [ι, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at h2
        omega
      rw [Function.extend_apply' (f := (ι : (L × ℕ) → (L × ℤ)))
        (g := hvsrcc) (e' := (0 : (L × ℤ) → (J →₀ ℕ) → Polynomial H)) (b := (l, n)) hnr]
      have hn0 : n ≠ 0 := by omega
      simp [hn0]
    · have hnnonneg : 0 ≤ n := le_of_not_gt hnneg
      let k := n.toNat
      have hk : (k : ℤ) = n := Int.toNat_of_nonneg hnnonneg
      have hRange : (l, n) = ι (l, k) := by
        simp only [ι, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
        exact Prod.ext rfl hk.symm
      rw [hRange, hι.extend_apply hvsrcc 0 (l, k), ← hk]
      change (if k = 0 then v l m else 0) =
        if ((k : ℤ) = 0) then v0 (l, m) else 0
      by_cases hk0 : k = 0
      · rw [hk0]
        simp [v0]
      · have hkz : (k : ℤ) ≠ 0 := by omega
        simp [hk0]
  have hpU : FactorPair U Hc wtU c τU vU := by
    refine FactorPair.marked (e := eM) (hK := hKU) (hwt := hwtU) (wt' := wtU)
      hgU hp0 (τ 0 0) h2 τU vU ?_ hvU
    intro p
    have h := htU p
    rw [h]
    by_cases hc : (eM p).1 = 0 ∧ (eM p).2 = 1 <;> simp [hc]
  -- The marked kernel on both sides.
  have hKU' : ∀ p : ((L' × ℤ) × (J' →₀ ℕ)), p ∈ U'.K ↔ (eM' p).1 ∈ T'.K ∧ 0 ≤ (eM' p).2 := by
    intro p
    have h1 : p ∈ U'.K ↔ p ∈ B' := familyTwist_mem_K θ' B' hB'fin p
    have h2 : (eM' p).1 ∈ T'.K ↔ (eM' p).1 ∈ A' := familyTwist_mem_K θ' A' hA' (eM' p).1
    exact h1.trans ((hB'iff p).trans (and_congr h2.symm Iff.rfl))
  have hgU' : ∀ p : ((L' × ℤ) × (J' →₀ ℕ)), U'.good p ↔ T'.good (eM' p).1 := by
    intro p
    change (familyTwist θ' B' hB'fin).good p ↔ (familyTwist θ' A' hA').good (eM' p).1
    rw [familyTwist_good, familyTwist_good]
    simp [eM']
  have hsU : ∀ p r : ((L × ℤ) × (J →₀ ℕ)),
      U.sgn p r = T.sgn (eM p).1 (eM r).1 := by
    intro p r
    change (familyTwist θ B hBfin).sgn p r = (familyTwist θ A hA).sgn (eM p).1 (eM r).1
    rw [familyTwist_sgn, familyTwist_sgn]
    simp [eM]
  have hsU' : ∀ p r : ((L' × ℤ) × (J' →₀ ℕ)),
      U'.sgn p r = T'.sgn (eM' p).1 (eM' r).1 := by
    intro p r
    change (familyTwist θ' B' hB'fin).sgn p r = (familyTwist θ' A' hA').sgn (eM' p).1 (eM' r).1
    rw [familyTwist_sgn, familyTwist_sgn]
    simp [eM']
  obtain ⟨Ψ, hker, hsrc⟩ := TwistKernel.exists_marked (Φ := Φ)
    (e := eM) (e' := eM') hKU hKU' hgU hgU' hsU hsU'
  have hKUm : ∀ p : ((L × ℤ) × (J →₀ ℕ)), p ∈ U.K → (eM p).1 ∈ T.K :=
    fun p hp => (hKU p).mp hp |>.1
  have hΦwtT : ∀ p q, p ∈ T.K → Φ.ker p q ≠ 0 → wt p = wt' q := by
    intro p q hp hne
    exact hΦwt p q ((familyTwist_mem_K θ A hA p).mp hp) hne
  have hΦzeroT : ∀ p, p ∈ T.K → Φ.ker p 0 ≠ 0 → p = 0 := by
    intro p hp hne
    exact hΦzero p ((familyTwist_mem_K θ A hA p).mp hp) hne
  have hmw : (∀ p q, p ∈ U.K → Ψ.ker p q ≠ 0 → wt (eM p).1 = wt' (eM' q).1) ∧
      ∀ p, p ∈ U.K → Ψ.ker p 0 ≠ 0 → p = 0 :=
    TwistKernel.marked_weight_zero (Φ := Φ) (Ψ := Ψ) (e := eM) (e' := eM')
      (hker := hker) (hK := hKUm) (hwt := hΦwtT) (hzero := hΦzeroT)
  have hwtM : ∀ p q, p ∈ U.K → Ψ.ker p q ≠ 0 → wtU p = wtU' q := by
    intro p q hp hne
    exact hmw.1 p q hp hne
  have hzeroM : ∀ p, p ∈ U.K → Ψ.ker p 0 ≠ 0 → p = 0 := hmw.2
  have hEsol' : ∀ d p, (E_U' d).coeff p =
      if (eM' p).2 = 0 then (E_T' d).coeff (eM' p).1 else 0 := by
    intro d p
    rcases p with ⟨⟨l, n⟩, m⟩
    have hgood : (familyTwist θ' B' hB'fin).good ((l, n), m) ↔
        (familyTwist θ' A' hA').good (l, m) := by
      rw [familyTwist_good, familyTwist_good]
    have hEU : (E_U' d).coeff ((l, n), m) =
        if (((l, n), m) ∈ B' ∧ (familyTwist θ' B' hB'fin).good ((l, n), m)) then
          (if (((l, n), m) = (((e' d, (0 : ℤ)) : L' × ℤ), (0 : J' →₀ ℕ))) then (1 : ℂ) else 0)
        else 0 := by
      change (novikovSeries θ' B' hB'fin (fun d => ((e' d, (0 : ℤ)) : L' × ℤ))
        (fun _ => 1) d).coeff ((l, n), m) = _
      rw [novikovSeries_def, familySeries_coeff]
      simp only [familyTwist_mem_K θ' B' hB'fin ((l, n), m)]
      by_cases h : (((l, n), m) ∈ B' ∧ (familyTwist θ' B' hB'fin).good ((l, n), m)) <;>
        by_cases h2 : (((l, n), m) : (L' × ℤ) × (J' →₀ ℕ)) =
          (((e' d, (0 : ℤ)) : L' × ℤ), (0 : J' →₀ ℕ)) <;> simp [h, h2]
    have hET : (E_T' d).coeff (l, m) =
        if ((l, m) ∈ A' ∧ (familyTwist θ' A' hA').good (l, m)) then
          (if ((l, m) = (e' d, (0 : J' →₀ ℕ))) then (1 : ℂ) else 0)
        else 0 := by
      change (novikovSeries θ' A' hA' e' (fun _ => 1) d).coeff (l, m) = _
      rw [novikovSeries_def, familySeries_coeff]
      simp only [familyTwist_mem_K θ' A' hA' (l, m)]
    change (E_U' d).coeff ((l, n), m) =
      if n = 0 then (E_T' d).coeff (l, m) else 0
    rw [hEU, hET]
    by_cases hn : n = 0
    · subst n
      have hB0 : (((l, 0), m) ∈ B') ↔ (l, m) ∈ A' := by
        rw [hB'iff]
        simp [eM']
      simp [hB0, hgood]
    · have hpne : (((l, n), m) : (L' × ℤ) × (J' →₀ ℕ)) ≠
          (((e' d, (0 : ℤ)) : L' × ℤ), (0 : J' →₀ ℕ)) := by
        intro hEq
        exact hn (congrArg (fun x : (L' × ℤ) × (J' →₀ ℕ) => x.1.2) hEq)
      simp [hn, hpne]
  have hF_slice : ∀ d (p : L × (J →₀ ℕ)) (n : ℤ),
      (E_U d).coeff (eM.symm (p, n)) = if n = 0 then (E_T d).coeff p else 0 := by
    intro d p n
    have h1 := hE_sol d (eM.symm (p, n))
    rw [eM.apply_symm_apply] at h1
    exact h1
  have hF_slice' : ∀ d (p : L' × (J' →₀ ℕ)) (n : ℤ),
      (E_U' d).coeff (eM'.symm (p, n)) = if n = 0 then (E_T' d).coeff p else 0 := by
    intro d p n
    have h1 := hEsol' d (eM'.symm (p, n))
    rw [eM'.apply_symm_apply] at h1
    exact h1
  have hE_push : ∀ d, Ψ.hom (E_U d) = E_U' d := by
    intro d
    refine TwistSeries.ext_of_mem fun y hyK hyg => ?_
    let q : L' × (J' →₀ ℕ) := (eM' y).1
    let n : ℤ := (eM' y).2
    have hy_eq : eM'.symm (q, n) = y := eM'.symm_apply_apply y
    have hqK : q ∈ T'.K := by
      have h := (hKU' y).mp hyK
      simpa [q] using h.1
    have hqg : T'.good q := by
      have h := (hgU' y).mp hyg
      simpa [q] using h
    have hyadm : eM'.symm (q, n) ∈ U'.K ∧ U'.good (eM'.symm (q, n)) := by
      rw [hy_eq]
      exact ⟨hyK, hyg⟩
    have h1 := TwistKernel.marked_hom_slice (Φ := Φ) (Ψ := Ψ) (e := eM) (e' := eM')
      (hker := hker) (hsrc := hsrc) (f := E_T d) (F := E_U d)
      (hF := hF_slice d) (q := q) (n := n) (hq := ⟨hqK, hqg⟩) (hy := hyadm)
    rw [← hy_eq, h1, hΦe d, ← hF_slice' d q n]
  -- The target families and the marked target inputs.
  let Pτ : L' → (J' →₀ ℕ) → H := fun l m =>
    if (l, m) ∈ T'.K ∧ T'.good (l, m) then
      ∑ p ∈ Φ.src (l, m), Φ.ker p (l, m) • τ p.1 p.2 else 0
  let Pv : L' → (J' →₀ ℕ) → Polynomial H := fun l m =>
    if (l, m) ∈ T'.K ∧ T'.good (l, m) then
      ∑ p ∈ Φ.src (l, m), Φ.ker p (l, m) • v p.1 p.2 else 0
  let Pout : L' → (J' →₀ ℕ) → ℤ → H := fun l m z =>
    if (l, m) ∈ T'.K ∧ T'.good (l, m) then
      ∑ p ∈ Φ.src (l, m), Φ.ker p (l, m) • out p.1 p.2 z else 0
  let τMc : L' × ℤ → (J' →₀ ℕ) → H := fun l m =>
    if l.2 = ↑(if l.1 = 0 ∧ m = 0 then 1 else 0 : ℕ) then Pτ l.1 m else 0
  let vMc : L' × ℤ → (J' →₀ ℕ) → Polynomial H := fun l m =>
    if l.2 = 0 then Pv l.1 m else 0
  let τM : ((L' × ℤ) × (J' →₀ ℕ)) → H := fun s => τMc s.1 s.2
  let vM : ((L' × ℤ) × (J' →₀ ℕ)) → Polynomial H := fun s => vMc s.1 s.2
  let partsM : (L' × ℤ) → (J' →₀ ℕ) → ℤ → H := fun l m z =>
    familyValue U' E_U' (basisSolution Y B0 cor b deg) b τM vM (l, m) z
  let τU' : ((L' × ℤ) × (J' →₀ ℕ)) → H := fun y =>
    if y ∈ U'.K ∧ U'.good y then ∑ x ∈ Ψ.src y, Ψ.ker x y • τU x else 0
  let vU' : ((L' × ℤ) × (J' →₀ ℕ)) → Polynomial H := fun y =>
    if y ∈ U'.K ∧ U'.good y then ∑ x ∈ Ψ.src y, Ψ.ker x y • vU x else 0
  -- Values on the marked source equal the marked family values.
  have hτsuppB : ∀ (l : L × ℤ) (m : J →₀ ℕ), (l, m) ∉ B → τext l m = 0 := by
    intro l m hl
    change τU (l, m) = 0
    exact hpU.tau_supp (l, m) fun h => hl ((familyTwist_mem_K θ B hBfin (l, m)).mp h.1)
  have hvsuppB : ∀ (l : L × ℤ) (m : J →₀ ℕ), (l, m) ∉ B → vext l m = 0 := by
    intro l m hl
    change vU (l, m) = 0
    exact hpU.v_supp (l, m) fun h => hl ((familyTwist_mem_K θ B hBfin (l, m)).mp h.1)
  have hfamEq : ∀ (l : L × ℤ) (m : J →₀ ℕ) (z : ℤ),
      outext l m z = familyValue U E_U (basisSolution Y B0 cor b deg) b τU vU (l, m) z := by
    intro l m z
    exact OrdinaryFourierSolutionValue.eq_familyValue (Y := Y) (B := B0) (cor := cor)
      (hIn := hIn) (b := b) (deg := deg) (hb := hb) (theta := θ)
      (exponent := fun d => ((e d, (0 : ℤ)) : L × ℤ)) (character := fun _ => 1)
      (A := B) (hA := hBfin)
      (fun d => by simp [B, eM, he d])
      hτsuppB hvsuppB hvalExt l m z
  have hparts_eq_fam : ∀ (p : L × (J →₀ ℕ)) (n : ℕ) (z : ℤ),
      parts (p.1, n) p.2 z =
        familyValue U E_U (basisSolution Y B0 cor b deg) b τU vU
          (eM.symm (p, (n : ℤ))) z := by
    intro p n z
    have hExt : outext (p.1, (n : ℤ)) p.2 z = parts (p.1, n) p.2 z := by
      have h1 : (p.1, (n : ℤ)) = ι (p.1, n) := by
        apply Prod.ext rfl
        simp [ι]
      rw [h1]
      have h2 := hι.extend_apply parts 0 (p.1, n)
      exact congrFun (congrFun h2 p.2) z
    rw [← hExt, hfamEq]
    rfl
  -- The marked target kernel sums agree with the marked target inputs.
  have hτU'_slice : ∀ (q : L' × (J' →₀ ℕ)) (n : ℤ),
      q ∈ T'.K → T'.good q → 0 ≤ n →
      τU' (eM'.symm (q, n)) =
        ∑ p ∈ Φ.src q, Φ.ker p q • τU (eM.symm (p, n)) := by
    intro q n hqK hqg hn
    have hmemK : eM'.symm (q, n) ∈ U'.K := by
      rw [hKU' (eM'.symm (q, n))]
      rw [eM'.apply_symm_apply]
      exact ⟨hqK, hn⟩
    have hgood : U'.good (eM'.symm (q, n)) := by
      rw [hgU' (eM'.symm (q, n))]
      rw [eM'.apply_symm_apply]
      exact hqg
    dsimp only [τU']
    rw [if_pos ⟨hmemK, hgood⟩]
    exact TwistKernel.marked_sum (Φ := Φ) (Ψ := Ψ) (e := eM) (e' := eM')
      (hker := hker) (hsrc := hsrc) (v := τU) (q := q) (n := n)
  have hvU'_slice : ∀ (q : L' × (J' →₀ ℕ)) (n : ℤ),
      q ∈ T'.K → T'.good q → 0 ≤ n →
      vU' (eM'.symm (q, n)) =
        ∑ p ∈ Φ.src q, Φ.ker p q • vU (eM.symm (p, n)) := by
    intro q n hqK hqg hn
    have hmemK : eM'.symm (q, n) ∈ U'.K := by
      rw [hKU' (eM'.symm (q, n))]
      rw [eM'.apply_symm_apply]
      exact ⟨hqK, hn⟩
    have hgood : U'.good (eM'.symm (q, n)) := by
      rw [hgU' (eM'.symm (q, n))]
      rw [eM'.apply_symm_apply]
      exact hqg
    dsimp only [vU']
    rw [if_pos ⟨hmemK, hgood⟩]
    exact TwistKernel.marked_sum (Φ := Φ) (Ψ := Ψ) (e := eM) (e' := eM')
      (hker := hker) (hsrc := hsrc) (v := vU) (q := q) (n := n)
  have hτU_formula : ∀ (p : L × (J →₀ ℕ)) (n : ℤ),
      τU (eM.symm (p, n)) =
        (if n = 0 then τ0 p else 0) + (if p = 0 ∧ n = 1 then τ 0 0 else 0) := by
    intro p n
    have h := htU (eM.symm (p, n))
    rw [eM.apply_symm_apply] at h
    exact h
  have hvU_formula : ∀ (p : L × (J →₀ ℕ)) (n : ℤ),
      vU (eM.symm (p, n)) = if n = 0 then v0 p else 0 := by
    intro p n
    have h := hvU (eM.symm (p, n))
    rw [eM.apply_symm_apply] at h
    exact h
  have hsymm' : ∀ (l : L') (m : J' →₀ ℕ) (n : ℤ),
      eM'.symm ((l, m), n) = ((l, n), m) := by
    intro l m n
    apply eM'.injective
    simp [eM']
  have hker00 : Φ.ker ((0 : L), (0 : J →₀ ℕ)) ((0 : L'), (0 : J' →₀ ℕ)) = 1 := by
    have hqmem : ((0 : L'), (0 : J' →₀ ℕ)) ∈ T'.K := by
      rw [Prod.mk_zero_zero]
      exact T'.K.zero_mem
    have hqgood : T'.good ((0 : L'), (0 : J' →₀ ℕ)) := by
      rw [Prod.mk_zero_zero]
      exact T'.good_zero
    have h1 : ((0 : L), (0 : J →₀ ℕ)) = (0 : L × (J →₀ ℕ)) := Prod.mk_zero_zero
    have h2 : ((0 : L'), (0 : J' →₀ ℕ)) = (0 : L' × (J' →₀ ℕ)) := Prod.mk_zero_zero
    rw [h1, h2, Φ.ker_zero _ T'.K.zero_mem T'.good_zero]
    simp
  have hmem0_src : ((0 : L), (0 : J →₀ ℕ)) ∈ Φ.src ((0 : L'), (0 : J' →₀ ℕ)) := by
    have hpK : ((0 : L), (0 : J →₀ ℕ)) ∈ T.K := by
      rw [Prod.mk_zero_zero]
      exact T.K.zero_mem
    have hpg : T.good ((0 : L), (0 : J →₀ ℕ)) := by
      rw [Prod.mk_zero_zero]
      exact T.good_zero
    have hqK : ((0 : L'), (0 : J' →₀ ℕ)) ∈ T'.K := by
      rw [Prod.mk_zero_zero]
      exact T'.K.zero_mem
    have hqg : T'.good ((0 : L'), (0 : J' →₀ ℕ)) := by
      rw [Prod.mk_zero_zero]
      exact T'.good_zero
    refine Φ.mem_src ((0 : L), (0 : J →₀ ℕ)) ((0 : L'), (0 : J' →₀ ℕ)) hpK hpg hqK hqg ?_
    rw [hker00]
    exact one_ne_zero
  have hτ0_eq : ∀ (p : L × (J →₀ ℕ)), p ≠ 0 → τ0 p = τ p.1 p.2 := by
    intro p hp
    dsimp only [τ0]
    rw [ite_eq_right hp]
  have hτ_of_not_adm : ∀ (p : L × (J →₀ ℕ)), ¬ (p ∈ T.K ∧ T.good p) → τ p.1 p.2 = 0 := by
    intro p hpna
    by_cases hp : p = 0
    · subst p
      exact (hpna ⟨T.K.zero_mem, T.good_zero⟩).elim
    · have h := hp0.tau_supp p hpna
      dsimp only [τ0] at h
      rw [ite_eq_right hp] at h
      exact h
  have hS0 : (∑ p ∈ Φ.src ((0 : L'), (0 : J' →₀ ℕ)),
      Φ.ker p ((0 : L'), (0 : J' →₀ ℕ)) • τ p.1 p.2) = τ 0 0 := by
    rw [Finset.sum_eq_single ((0 : L), (0 : J →₀ ℕ))]
    · rw [hker00]
      simp
    · intro p hp hne
      by_cases hk : Φ.ker p ((0 : L'), (0 : J' →₀ ℕ)) = 0
      · rw [hk, zero_smul]
      · by_cases hpg : p ∈ T.K ∧ T.good p
        · exact absurd (hΦzero p ((familyTwist_mem_K θ A hA p).mp hpg.1) hk) hne
        · rw [hτ_of_not_adm p hpg, smul_zero]
    · intro hne
      exact absurd hmem0_src hne
  have hsum_τ0_zero : (∑ p ∈ Φ.src ((0 : L'), (0 : J' →₀ ℕ)),
      Φ.ker p ((0 : L'), (0 : J' →₀ ℕ)) • τ0 p) = 0 := by
    refine Finset.sum_eq_zero fun p hp => ?_
    by_cases hp0' : p = 0
    · subst p
      simp [τ0]
    · by_cases hk : Φ.ker p ((0 : L'), (0 : J' →₀ ℕ)) = 0
      · rw [hk, zero_smul]
      · by_cases hpg : p ∈ T.K ∧ T.good p
        · exact absurd (hΦzero p ((familyTwist_mem_K θ A hA p).mp hpg.1) hk) hp0'
        · rw [hp0.tau_supp p hpg, smul_zero]
  have hsum_ite_zero0 :
      (∑ p ∈ Φ.src ((0 : L'), (0 : J' →₀ ℕ)),
        Φ.ker p ((0 : L'), (0 : J' →₀ ℕ)) • (if p = 0 then τ 0 0 else 0)) =
        τ 0 0 := by
    rw [Finset.sum_eq_single ((0 : L), (0 : J →₀ ℕ))]
    · rw [hker00]
      simp
    · intro p hp hne
      have hne0 : p ≠ 0 := fun h => hne (h.trans Prod.zero_eq_mk)
      simp [hne0]
    · intro hne
      exact absurd hmem0_src hne
  have hτ0_sum_eq : ∀ (l : L') (m : J' →₀ ℕ),
      (l, m) ∈ T'.K → T'.good (l, m) → ((l, m) : L' × (J' →₀ ℕ)) ≠ 0 →
      (∑ p ∈ Φ.src (l, m), Φ.ker p (l, m) • τ0 p) =
        ∑ p ∈ Φ.src (l, m), Φ.ker p (l, m) • τ p.1 p.2 := by
    intro l m hK hg hqne
    apply Finset.sum_congr rfl
    intro p hp
    by_cases hp0' : p = 0
    · subst p
      have hk0 : Φ.ker 0 (l, m) = 0 := by
        rw [Φ.ker_zero (l, m) hK hg]
        simp [hqne]
      simp [hk0]
    · rw [hτ0_eq p hp0']
  have hsum_ite_zero_ne : ∀ (l : L') (m : J' →₀ ℕ),
      (l, m) ∈ T'.K → T'.good (l, m) → ((l, m) : L' × (J' →₀ ℕ)) ≠ 0 →
      (∑ p ∈ Φ.src (l, m), Φ.ker p (l, m) • (if p = 0 then τ 0 0 else 0)) = 0 := by
    intro l m hK hg hqne
    refine Finset.sum_eq_zero fun p hp => ?_
    by_cases hp0' : p = 0
    · subst p
      have hk0 : Φ.ker 0 (l, m) = 0 := by
        rw [Φ.ker_zero (l, m) hK hg]
        simp [hqne]
      simp [hk0]
    · simp [hp0']
  have hτM_eq : τM = τU' := by
    funext y
    rcases y with ⟨⟨l, n⟩, m⟩
    by_cases hadm : (l, m) ∈ T'.K ∧ T'.good (l, m)
    · by_cases hnneg : n < 0
      · have hcast : n ≠ ((if l = 0 ∧ m = 0 then 1 else 0 : ℕ) : ℤ) := by
          split_ifs <;> omega
        have hnot : ¬ (((l, n), m) ∈ U'.K ∧ U'.good ((l, n), m)) := by
          intro h
          have h' := ((hKU' ((l, n), m)).mp h.1).2
          have hle : 0 ≤ n := by simpa [eM'] using h'
          omega
        have hL : τM ((l, n), m) = 0 := by
          dsimp only [τM, τMc]
          rw [ite_eq_right hcast]
        have hR : τU' ((l, n), m) = 0 := by
          dsimp only [τU']
          rw [ite_eq_right hnot]
        rw [hL, hR]
      · have hnnonneg : 0 ≤ n := le_of_not_gt hnneg
        have hslice := hτU'_slice (l, m) n hadm.1 hadm.2 hnnonneg
        rw [hsymm' l m n] at hslice
        rw [hslice]
        have hsum_rewrite :
            (∑ p ∈ Φ.src (l, m), Φ.ker p (l, m) • τU (eM.symm (p, n))) =
              ∑ p ∈ Φ.src (l, m), Φ.ker p (l, m) •
                ((if n = 0 then τ0 p else 0) +
                  (if p = 0 ∧ n = 1 then τ 0 0 else 0)) := by
          apply Finset.sum_congr rfl
          intro p hp
          rw [hτU_formula p n]
        rw [hsum_rewrite]
        have hPτval : Pτ l m = ∑ p ∈ Φ.src (l, m), Φ.ker p (l, m) • τ p.1 p.2 := by
          dsimp only [Pτ]
          exact ite_eq_left hadm
        have hL : τM ((l, n), m) =
            if n = ↑(if l = 0 ∧ m = 0 then 1 else 0 : ℕ) then
              (∑ p ∈ Φ.src (l, m), Φ.ker p (l, m) • τ p.1 p.2) else 0 := by
          dsimp only [τM, τMc]
          rw [hPτval]
        rw [hL]
        by_cases hn0 : n = 0
        · subst n
          by_cases hq0 : l = 0 ∧ m = 0
          · rcases hq0 with ⟨rfl, rfl⟩
            have hL0 : (if (0 : ℤ) = ↑(if (0 : L') = 0 ∧ (0 : J' →₀ ℕ) = 0 then 1 else 0 : ℕ) then
                (∑ p ∈ Φ.src ((0 : L'), (0 : J' →₀ ℕ)),
                  Φ.ker p ((0 : L'), (0 : J' →₀ ℕ)) • τ p.1 p.2) else 0) = 0 := by
              simp
            rw [hL0]
            have hR : (∑ p ∈ Φ.src ((0 : L'), (0 : J' →₀ ℕ)),
                Φ.ker p ((0 : L'), (0 : J' →₀ ℕ)) •
                ((if (0 : ℤ) = 0 then τ0 p else 0) + (if p = 0 ∧ (0 : ℤ) = 1 then τ 0 0 else 0))) =
                ∑ p ∈ Φ.src ((0 : L'), (0 : J' →₀ ℕ)),
                  Φ.ker p ((0 : L'), (0 : J' →₀ ℕ)) • τ0 p := by
              apply Finset.sum_congr rfl
              intro p hp
              simp
            rw [hR, hsum_τ0_zero]
          · have hqne : ((l, m) : L' × (J' →₀ ℕ)) ≠ 0 := fun h => hq0 (Prod.ext_iff.mp h)
            have hL0 : (if (0 : ℤ) = ↑(if l = 0 ∧ m = 0 then 1 else 0 : ℕ) then
                (∑ p ∈ Φ.src (l, m), Φ.ker p (l, m) • τ p.1 p.2) else 0) =
                ∑ p ∈ Φ.src (l, m), Φ.ker p (l, m) • τ p.1 p.2 := by
              have hcast0 : ((if l = 0 ∧ m = 0 then 1 else 0 : ℕ) : ℤ) = 0 := by simp [hq0]
              rw [hcast0]
              simp
            rw [hL0]
            have hR : (∑ p ∈ Φ.src (l, m), Φ.ker p (l, m) •
                ((if (0 : ℤ) = 0 then τ0 p else 0) + (if p = 0 ∧ (0 : ℤ) = 1 then τ 0 0 else 0))) =
                ∑ p ∈ Φ.src (l, m), Φ.ker p (l, m) • τ0 p := by
              apply Finset.sum_congr rfl
              intro p hp
              simp
            rw [hR, hτ0_sum_eq l m hadm.1 hadm.2 hqne]
        · by_cases hn1 : n = 1
          · subst n
            have hR : (∑ p ∈ Φ.src (l, m), Φ.ker p (l, m) •
                ((if (1 : ℤ) = 0 then τ0 p else 0) + (if p = 0 ∧ (1 : ℤ) = 1 then τ 0 0 else 0))) =
                ∑ p ∈ Φ.src (l, m), Φ.ker p (l, m) • (if p = 0 then τ 0 0 else 0) := by
              apply Finset.sum_congr rfl
              intro p hp
              simp
            rw [hR]
            by_cases hq0 : l = 0 ∧ m = 0
            · rcases hq0 with ⟨rfl, rfl⟩
              have hcond : (1 : ℤ) =
                  ((if (0 : L') = 0 ∧ (0 : J' →₀ ℕ) = 0 then 1 else 0 : ℕ) : ℤ) := by simp
              rw [ite_eq_left hcond, hS0, hsum_ite_zero0]
            · have hqne : ((l, m) : L' × (J' →₀ ℕ)) ≠ 0 := fun h => hq0 (Prod.ext_iff.mp h)
              have hcond : ¬ ((1 : ℤ) =
                  ((if l = 0 ∧ m = 0 then 1 else 0 : ℕ) : ℤ)) := by
                have hcast1 : ((if l = 0 ∧ m = 0 then 1 else 0 : ℕ) : ℤ) = 0 := by simp [hq0]
                rw [hcast1]
                norm_num
              rw [ite_eq_right hcond, hsum_ite_zero_ne l m hadm.1 hadm.2 hqne]
          · have hcast : n ≠ ((if l = 0 ∧ m = 0 then 1 else 0 : ℕ) : ℤ) := by
              split_ifs with hq0
              · simpa using hn1
              · simpa using hn0
            have hR : (∑ p ∈ Φ.src (l, m), Φ.ker p (l, m) •
                ((if n = 0 then τ0 p else 0) + (if p = 0 ∧ n = 1 then τ 0 0 else 0))) = 0 := by
              apply Finset.sum_eq_zero
              intro p hp
              simp [hn0, hn1]
            rw [ite_eq_right hcast, hR]
    · have hnot : ¬ (((l, n), m) ∈ U'.K ∧ U'.good ((l, n), m)) := by
        intro h
        apply hadm
        refine ⟨?_, ?_⟩
        · have h' := (hKU' ((l, n), m)).mp h.1
          simpa [eM'] using h'.1
        · have h' := (hgU' ((l, n), m)).mp h.2
          simpa [eM'] using h'
      have hL : τM ((l, n), m) = 0 := by
        dsimp only [τM, τMc, Pτ]
        simp [hadm]
      have hR : τU' ((l, n), m) = 0 := by
        dsimp only [τU']
        rw [ite_eq_right hnot]
      rw [hL, hR]
  have hvM_eq : vM = vU' := by
    funext y
    rcases y with ⟨⟨l, n⟩, m⟩
    by_cases hadm : (l, m) ∈ T'.K ∧ T'.good (l, m)
    · have hPvval : Pv l m =
          ∑ p ∈ Φ.src (l, m), Φ.ker p (l, m) • v p.1 p.2 := by
        dsimp only [Pv]
        exact ite_eq_left hadm
      by_cases hn0 : n = 0
      · subst n
        have hL : vM ((l, 0), m) = Pv l m := by
          dsimp only [vM, vMc]
          exact ite_eq_left rfl
        have hslice := hvU'_slice (l, m) 0 hadm.1 hadm.2 (le_refl 0)
        rw [hsymm' l m 0] at hslice
        have hsumR : (∑ p ∈ Φ.src (l, m), Φ.ker p (l, m) •
              vU (eM.symm (p, (0 : ℤ)))) =
            ∑ p ∈ Φ.src (l, m), Φ.ker p (l, m) • v p.1 p.2 := by
          apply Finset.sum_congr rfl
          intro p hp
          rw [hvU_formula p 0]
          simp [v0]
        rw [hL, hslice, hsumR, hPvval]
      · have hL : vM ((l, n), m) = 0 := by
          dsimp only [vM, vMc]
          rw [ite_eq_right hn0]
        have hR : vU' ((l, n), m) = 0 := by
          by_cases hnneg : n < 0
          · have hnot : ¬ (((l, n), m) ∈ U'.K ∧ U'.good ((l, n), m)) := by
              intro h
              have h' := ((hKU' ((l, n), m)).mp h.1).2
              have hle : 0 ≤ n := by simpa [eM'] using h'
              omega
            dsimp only [vU']
            rw [ite_eq_right hnot]
          · have hnnonneg : 0 ≤ n := le_of_not_gt hnneg
            have hslice := hvU'_slice (l, m) n hadm.1 hadm.2 hnnonneg
            rw [hsymm' l m n] at hslice
            rw [hslice]
            apply Finset.sum_eq_zero
            intro p hp
            rw [hvU_formula p n]
            simp [hn0]
        rw [hL, hR]
    · have hnot : ¬ (((l, n), m) ∈ U'.K ∧ U'.good ((l, n), m)) := by
        intro h
        apply hadm
        refine ⟨?_, ?_⟩
        · have h' := (hKU' ((l, n), m)).mp h.1
          simpa [eM'] using h'.1
        · have h' := (hgU' ((l, n), m)).mp h.2
          simpa [eM'] using h'
      have hL : vM ((l, n), m) = 0 := by
        dsimp only [vM, vMc, Pv]
        simp [hadm]
      have hR : vU' ((l, n), m) = 0 := by
        dsimp only [vU']
        rw [ite_eq_right hnot]
      rw [hL, hR]
  have hq_adm : ∀ (l : L') (m : J' →₀ ℕ),
      (l, m) ∈ T'.K → T'.good (l, m) → ∀ n : ℕ,
        eM'.symm ((l, m), (n : ℤ)) ∈ U'.K ∧ U'.good (eM'.symm ((l, m), (n : ℤ))) := by
    intro l m hK hg n
    constructor
    · rw [hKU' (eM'.symm ((l, m), (n : ℤ)))]
      rw [eM'.apply_symm_apply]
      exact ⟨hK, by show (0 : ℤ) ≤ (n : ℤ); exact_mod_cast Nat.zero_le n⟩
    · rw [hgU' (eM'.symm ((l, m), (n : ℤ)))]
      rw [eM'.apply_symm_apply]
      exact hg
  have hpush_pair := FactorPair.hasSum_marked_push (Φ := Φ) (Ψ := Ψ)
    (e := eM) (e' := eM') (hker := hker) (hsrc := hsrc)
    hSolU hwtM hzeroM hE_push hpU (0 : L' × (J' →₀ ℕ))
    (hq_adm 0 0 T'.K.zero_mem T'.good_zero) 0
    (0 : H →ₗ[ℂ] ℂ) (fun _ => 0) (by
      intro p hp
      simp [hasSum_zero])
  have hpU' : FactorPair U' Hc wtU' c τU' vU' := hpush_pair.1
  have hpM : FactorPair U' Hc wtU' c τM vM := by
    rw [hτM_eq, hvM_eq]
    exact hpU'
  -- Parity from the marked degree.
  have hparity : ∀ (l : L' × ℤ) (m : J' →₀ ℕ) (n : ℕ),
      (τMc l m) n ≠ 0 →
        (Odd n ↔ Odd (m.sum fun j k => (k : ℤ) * θ' j)) := by
    intro l m n hn
    have hmem : τM (l, m) ∈ Hc (2 - wtU' (l, m)) := hpM.tau_mem (l, m)
    have hdeg : (n : ℤ) = 2 - wtU' (l, m) := (mem_integerDegreePart.mp hmem n hn)
    have hwtval : wtU' (l, m) = wt' (l.1, m) := by rfl
    rw [hwtval] at hdeg
    let S : ℤ := m.sum fun j k => (k : ℤ) * θ' j
    have hEven := hwt' l.1 m
    obtain ⟨c, hc⟩ := hEven
    have hEvenSum : Even ((n : ℤ) + S) := by
      refine ⟨1 - c, ?_⟩
      dsimp only [S] at *
      omega
    have hOddInt : Odd (n : ℤ) ↔ Odd S :=
      (Int.even_add' (m := (n : ℤ)) (n := S)).mp hEvenSum
    rw [← Int.odd_natCast]
    simpa only [S] using hOddInt
  have hexpFibFinite' : ∀ x : L' × ℤ,
      {d | ((e' d, (0 : ℤ)) : L' × ℤ) = x}.Finite := by
    intro x
    refine (hfib' x.1).subset ?_
    intro d hd
    exact congrArg Prod.fst hd
  have hexpMem' : ∀ d, ((((e' d, (0 : ℤ)) : L' × ℤ)), (0 : J' →₀ ℕ)) ∈ B' := by
    intro d
    exact ⟨he' d, le_refl 0⟩
  have hτsuppM : ∀ (l : L' × ℤ) (m : J' →₀ ℕ), (l, m) ∉ B' → τMc l m = 0 := by
    intro l m hl
    change τM (l, m) = 0
    rw [hτM_eq]
    exact hpU'.tau_supp (l, m) fun h => hl ((familyTwist_mem_K θ' B' hB'fin (l, m)).mp h.1)
  have hτ00M : τMc 0 0 = 0 := by
    change τM (((0 : L' × ℤ)), (0 : J' →₀ ℕ)) = 0
    rw [hτM_eq]
    exact hpU'.tau_zero
  have hvsuppM : ∀ (l : L' × ℤ) (m : J' →₀ ℕ), (l, m) ∉ B' → vMc l m = 0 := by
    intro l m hl
    change vM (l, m) = 0
    rw [hvM_eq]
    exact hpU'.v_supp (l, m) fun h => hl ((familyTwist_mem_K θ' B' hB'fin (l, m)).mp h.1)
  have hvalM : OrdinaryFourierSolutionValue Y θ'
      (fun d => ((e' d, (0 : ℤ)) : L' × ℤ)) (fun _ => 1) τMc vMc partsM := by
    have haB : ((((0 : L'), (0 : ℤ)) : L' × ℤ), Finsupp.single a 1) ∈ B' := by
      refine ⟨?_, le_refl 0⟩
      simpa [eM'] using ha
    refine ordinaryFourierSolutionValue_familyValue (Y := Y) (B := B0) (cor := cor)
      (hIn := hIn) (b := b) (deg := deg) (hb := hb) (theta := θ')
      (exponent := fun d => ((e' d, (0 : ℤ)) : L' × ℤ))
      (character := fun _ => 1) (A := B') (hA := hB'fin)
      (hexpFibFinite := hexpFibFinite') (hexpMem := hexpMem')
      (τ := τMc) (v := vMc) (hτsupp := hτsuppM) (hτ00 := hτ00M)
      (hvsupp := hvsuppM) (hparity := hparity) (a := a) (ha := haB)
  have hs : ∀ (l : L') (m : J' →₀ ℕ) (z : ℤ) (coordinate : H →ₗ[ℂ] ℂ),
      HasSum (fun n : ℕ => coordinate (partsM (l, (n : ℤ)) m z))
        (coordinate (Pout l m z)) := by
    intro l m z coordinate
    by_cases hadm : (l, m) ∈ T'.K ∧ T'.good (l, m)
    · have hq := hq_adm l m hadm.1 hadm.2
      have hPout : Pout l m z = ∑ p ∈ Φ.src (l, m), Φ.ker p (l, m) • out p.1 p.2 z := by
        dsimp only [Pout]
        exact if_pos hadm
      have hvQ : ∀ p ∈ Φ.src (l, m), HasSum
          (fun n : ℕ => coordinate (familyValue U E_U (basisSolution Y B0 cor b deg) b τU vU
            (eM.symm (p, (n : ℤ))) z))
          (coordinate (out p.1 p.2 z)) := by
        intro p hp
        have hfun : (fun n : ℕ => coordinate (familyValue U E_U (basisSolution Y B0 cor b deg)
            b τU vU (eM.symm (p, (n : ℤ))) z))
            = (fun n : ℕ => coordinate (parts (p.1, n) p.2 z)) := by
          funext n
          rw [hparts_eq_fam p n z]
        rw [hfun]
        exact hsum p.1 p.2 z coordinate
      have hpushQ := FactorPair.hasSum_marked_push (Φ := Φ) (Ψ := Ψ)
        (e := eM) (e' := eM') (hker := hker) (hsrc := hsrc)
        hSolU hwtM hzeroM hE_push hpU (l, m) hq z coordinate
        (fun p => out p.1 p.2 z) hvQ
      have hEq : (fun n : ℕ => coordinate (partsM (l, (n : ℤ)) m z))
          = (fun n : ℕ => coordinate (familyValue U' E_U'
              (basisSolution Y B0 cor b deg) b τU' vU'
              (eM'.symm ((l, m), (n : ℤ))) z)) := by
        funext n
        have hy : eM'.symm ((l, m), (n : ℤ)) = ((l, (n : ℤ)), m) := by
          apply eM'.injective
          simp [eM']
        dsimp only [partsM]
        rw [hτM_eq, hvM_eq, hy]
      rw [hEq, hPout]
      exact hpushQ.2
    · have hPout0 : Pout l m z = 0 := by
        dsimp only [Pout]
        exact if_neg hadm
      have hparts0 : ∀ n : ℕ, partsM (l, (n : ℤ)) m z = 0 := by
        intro n
        dsimp only [partsM]
        refine familyValue_eq_zero (T := U') E_U' (basisSolution Y B0 cor b deg) b
          τM vM ((l, (n : ℤ)), m) ?_ z
        intro h
        apply hadm
        constructor
        · exact ((hKU' ((l, (n : ℤ)), m)).mp h.1).1
        · exact (hgU' ((l, (n : ℤ)), m)).mp h.2
      have hfun0 : (fun n : ℕ => coordinate (partsM (l, (n : ℤ)) m z))
          = fun _ : ℕ => (0 : ℂ) := by
        funext n
        rw [hparts0 n, map_zero]
      rw [hfun0, hPout0, map_zero]
      exact hasSum_zero
  have hconv := ordinaryFourierSolutionConvergentValue_of_marked Y
    (bulkDegree := θ') (exponent := e') Pτ Pv Pout partsM hvalM hs
  simpa only [Pτ, Pv, Pout, T'] using hconv

end HodgeAtoms
