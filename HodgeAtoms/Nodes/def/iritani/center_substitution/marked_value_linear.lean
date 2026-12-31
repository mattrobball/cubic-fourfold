module

public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.cor_relations
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_tangent_first_chern_degree
import HodgeAtoms.Nodes.«def».iritani.center_substitution.marked_family
import HodgeAtoms.Nodes.«def».iritani.center_substitution.extend_exponents
import HodgeAtoms.Nodes.«def».iritani.center_substitution.linear_cone
import HodgeAtoms.Nodes.«def».iritani.center_substitution.twist_commute
import HodgeAtoms.Nodes.«def».iritani.center_substitution.zero_divisor
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.solution_data
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.solution_link
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.solution_relations
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.center_basis_one
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.exponent_cone
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.ordinary_fs_inputs_exist
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.hodge_adapted_rational_basis_exists.extend_homogeneous_basis
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Data.Finsupp.Weight
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Tactic.FinCases

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical DirectSum

namespace HodgeAtoms

variable (Y : SmoothProjectiveComplexVariety)

local notation "HC" => OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ
local notation "toC" => DirectSum.map (rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over)))

/-- The divisor equation for a constant term which is not small, on a linear cone. The parts
with `n` insertions of the divisor `c • ρ` are finite sums, and their sum over `n` is the
exponential of the divisor applied to the value without the constant term, with the Novikov
character `exp (c δ)`. -/
theorem exists_markedFourierValue_of_linear_cone
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom]
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.structureMap]
    [IsProper (Y.over.left ↘ Spec (.of Complex))]
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left)
      (Y.over.left ↘ Spec (.of Complex))]
    {P J : Type} [AddCommGroup P] [LinearOrder J] [Nonempty J]
    (bulkDegree : J → ℤ) (exponent : effectiveNumericalCurveClasses Y.structureMap →+ P × ℤ)
    (Eff : AddSubmonoid P) (rk : P →+ ℤ)
    (hrk : ∀ l ∈ Eff, l ≠ 0 → 0 < rk l) (hEff : ∀ n : ℤ, {l | l ∈ Eff ∧ rk l ≤ n}.Finite)
    (hexpEff : ∀ d, (exponent d).1 ∈ Eff) (hexp0 : ∀ d, (exponent d).1 = 0 → d = 0)
    (hexpFin : ∀ l : P, {d | (exponent d).1 = l}.Finite)
    (C : ℕ) (hexpC : ∀ d, -((C : ℤ) * rk (exponent d).1) ≤ (exponent d).2)
    (wt : (P × ℤ) × (J →₀ ℕ) →+ ℤ)
    (hwt : ∀ d, wt (exponent d, 0) = 2 * numericalTangentFirstChernDegree (k := Complex)
      (X := Y.over.left) (TopologicalSpace.dim Y.over.left) d)
    (ρ : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
      (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) 2))
    (δ : effectiveNumericalCurveClasses Y.structureMap → ℚ)
    (hδ : ∀ d, ∀ β ∈ representedStableMapHomologyClasses Y.over d,
      ((TopCat.of (ComplexPoint Y.over)).singularKronecker (R := ModuleCat.of ℚ ℚ)
        (M := ModuleCat.of ℚ ℚ) ℚ 2 ρ).hom
          ((generalChainCoefficientChange.1 (Int.castRingHom ℚ)).2.2.2.1
            (TopCat.of (ComplexPoint Y.over)) 2
            (HodgeAtoms.IntegralKronecker.homologyComparison
              (TopCat.of (ComplexPoint Y.over)) 2 β)) = δ d)
    (hδ0 : δ 0 = 0) (c : ℂ)
    (τ : P × ℤ → (J →₀ ℕ) → HC) (v : P × ℤ → (J →₀ ℕ) → Polynomial HC)
    (hτ0 : τ 0 0 = 0)
    (hsupp : ∀ (l : P) (k : ℤ) (m : J →₀ ℕ),
      ¬ (l ∈ Eff ∧ -((C : ℤ) * (rk l + (m.degree : ℤ))) ≤ k) → τ (l, k) m = 0 ∧ v (l, k) m = 0)
    (hparity : ∀ l m n, (τ l m) n ≠ 0 →
      (Odd n ↔ Odd (m.sum fun j e => (e : ℤ) * bulkDegree j))) :
    ∃ (mid : P × ℤ → (J →₀ ℕ) → ℤ → HC) (parts : (P × ℤ) × ℕ → (J →₀ ℕ) → ℤ → HC),
      OrdinaryFourierSolutionValue Y bulkDegree exponent
        (fun d => Complex.exp (c * (δ d : ℂ))) τ v mid ∧
      OrdinaryFourierSolutionValue Y bulkDegree (fun d => (exponent d, (0 : ℕ))) (fun _ => 1)
        (fun l m => if l.2 = 0 then τ l.1 m else
          if l.2 = 1 ∧ l.1 = 0 ∧ m = 0 then c • (toC (DirectSum.of _ 2 ρ) : HC) else 0)
        (fun l m => if l.2 = 0 then v l.1 m else 0) parts ∧
      ∀ l m z (coordinate : HC →ₗ[ℂ] ℂ),
        HasSum (fun n : ℕ => coordinate (parts (l, n) m z))
          (coordinate (∑ᶠ k : ℕ, ((k.factorial : ℂ)⁻¹ •
            (c • (toC (DirectSum.of _ 2 ρ) : HC)) ^ k) * mid l m (z + (k : ℤ)))) := by
  let A : AddSubmonoid ((P × ℤ) × (J →₀ ℕ)) := linearCone Eff rk C
  have hA : ∀ x ∈ A, {fs : List ((P × ℤ) × (J →₀ ℕ)) |
      (∀ y ∈ fs, y ∈ A ∧ y ≠ 0) ∧ fs.sum = x}.Finite :=
    linearCone_finite hrk hEff C
  let T := familyTwist bulkDegree A hA
  have hexpMem : ∀ d, (exponent d, (0 : J →₀ ℕ)) ∈ A := fun d =>
    (mem_linearCone Eff rk C (exponent d, 0)).mpr
      ⟨hexpEff d, by simpa only [map_zero, Nat.cast_zero, add_zero] using hexpC d⟩
  have hexpFibFinite : ∀ x : P × ℤ, {d | exponent d = x}.Finite := fun x =>
    (hexpFin x.1).subset fun d hd => congrArg Prod.fst hd
  have hτsupp : ∀ l m, (l, m) ∉ A → τ l m = 0 := fun ⟨l, k⟩ m h =>
    (hsupp l k m (mt (mem_linearCone Eff rk C ((l, k), m)).mpr h)).1
  have hvsupp : ∀ l m, (l, m) ∉ A → v l m = 0 := fun ⟨l, k⟩ m h =>
    (hsupp l k m (mt (mem_linearCone Eff rk C ((l, k), m)).mpr h)).2
  let a : J := Classical.arbitrary J
  have ha : ((0 : P × ℤ), Finsupp.single a 1) ∈ A := by
    rw [mem_linearCone]
    refine ⟨Eff.zero_mem, ?_⟩
    simp only [Prod.fst_zero, Prod.snd_zero, map_zero, Finsupp.degree_single,
      zero_add, Nat.cast_one, mul_one]
    exact neg_nonpos.mpr (Nat.cast_nonneg C)
  obtain ⟨B, cor, hIn⟩ := ordinaryFSInputsExist Y
  let ρC : HC := (toC (DirectSum.of _ 2 ρ) : HC)
  by_cases hρ : ρC = 0
  · obtain ⟨N, b, deg, u, hbu, hdu, hb⟩ := exists_homogeneousBasis_with_one Y
    let E_exp := novikovSeries bulkDegree A hA exponent (fun d => Complex.exp (c * (δ d : ℂ)))
    let E_one := novikovSeries bulkDegree A hA exponent (fun _ => 1)
    let mid : P × ℤ → (J →₀ ℕ) → ℤ → HC := fun l m z =>
      familyValue T E_exp (basisSolution Y B cor b deg) b
        (fun s => τ s.1 s.2) (fun s => v s.1 s.2) (l, m) z
    let mid₁ : P × ℤ → (J →₀ ℕ) → ℤ → HC := fun l m z =>
      familyValue T E_one (basisSolution Y B cor b deg) b
        (fun s => τ s.1 s.2) (fun s => v s.1 s.2) (l, m) z
    have hmid_eq : ∀ l m z, mid l m z = mid₁ l m z := by
      intro l m z
      simp only [mid, mid₁, familyValue_def, twistValue_def]
      refine finsum_congr fun q => ?_
      by_cases hδd : (δ q.1.1 : ℂ) = 0
      · have hEeq : E_exp q.1.1 = E_one q.1.1 := by
          refine TwistSeries.ext_of_mem fun s hK hg => ?_
          by_cases hs : s = (exponent q.1.1, 0) <;>
            simp [E_exp, E_one, novikovSeries_def, familySeries_coeff, hδd, hs]
        rw [hEeq]
      · have hS0 : basisSolution Y B cor b deg q.2.2 (q.1.1, q.1.2)
            ((q.2.1 : ℤ) - z).toNat = 0 :=
          basisSolution_of_zero_divisor Y b deg B cor hIn ρ hρ δ hδ hδ0
            q.2.2 q.1.1 q.1.2 ((q.2.1 : ℤ) - z).toNat hδd
        simp only [hS0, smul_zero, ite_self]
    have hmid_val : OrdinaryFourierSolutionValue Y bulkDegree exponent
        (fun d => Complex.exp (c * (δ d : ℂ))) τ v mid :=
      ordinaryFourierSolutionValue_familyValue Y B cor b deg bulkDegree exponent
        (fun d => Complex.exp (c * (δ d : ℂ))) A hA hexpFibFinite hexpMem τ v
        hτsupp hτ0 hvsupp hparity a ha hIn hb
    have hmid₁_val : OrdinaryFourierSolutionValue Y bulkDegree exponent
        (fun _ => 1) τ v mid₁ :=
      ordinaryFourierSolutionValue_familyValue Y B cor b deg bulkDegree exponent
        (fun _ => 1) A hA hexpFibFinite hexpMem τ v
        hτsupp hτ0 hvsupp hparity a ha hIn hb
    let e : P × ℤ →+ (P × ℤ) × ℕ := AddMonoidHom.inl (P × ℤ) ℕ
    have he : Function.Injective e := fun _ _ h => congrArg Prod.fst h
    have hExt := ordinaryFourierSolutionValue_extend Y bulkDegree exponent (fun _ => 1)
      e he hmid₁_val
    have hτExt : Function.extend (e : P × ℤ → (P × ℤ) × ℕ) τ 0 =
        fun l m => if l.2 = 0 then τ l.1 m else
          if l.2 = 1 ∧ l.1 = 0 ∧ m = 0 then c • ρC else 0 := by
      funext ⟨l, n⟩ m
      by_cases hn : n = 0
      · subst hn
        have h1 := congrFun (he.extend_apply τ 0 l) m
        simpa [e] using h1
      · have hnr : ¬ ∃ x : P × ℤ, e x = (l, n) := by
          rintro ⟨x, hx⟩
          exact hn (congrArg Prod.snd hx).symm
        have h1 := congrFun
          (Function.extend_apply' (f := (e : P × ℤ → (P × ℤ) × ℕ)) τ 0 (l, n) hnr) m
        rw [h1]
        simp [hn, hρ]
    have hvExt : Function.extend (e : P × ℤ → (P × ℤ) × ℕ) v 0 =
        fun l m => if l.2 = 0 then v l.1 m else 0 := by
      funext ⟨l, n⟩ m
      by_cases hn : n = 0
      · subst hn
        have h1 := congrFun (he.extend_apply v 0 l) m
        simpa [e] using h1
      · have hnr : ¬ ∃ x : P × ℤ, e x = (l, n) := by
          rintro ⟨x, hx⟩
          exact hn (congrArg Prod.snd hx).symm
        have h1 := congrFun
          (Function.extend_apply' (f := (e : P × ℤ → (P × ℤ) × ℕ)) v 0 (l, n) hnr) m
        rw [h1]
        simp [hn]
    let parts : (P × ℤ) × ℕ → (J →₀ ℕ) → ℤ → HC :=
      Function.extend (e : P × ℤ → (P × ℤ) × ℕ) mid₁ 0
    refine ⟨mid, parts, hmid_val, ?_, ?_⟩
    · rw [hτExt, hvExt] at hExt
      exact hExt
    · intro l m z coordinate
      have hpart0 : parts (l, 0) m z = mid l m z := by
        have h1 := congrFun (congrFun (he.extend_apply mid₁ 0 l) m) z
        exact h1.trans (hmid_eq l m z).symm
      have hpart_ne : ∀ n : ℕ, n ≠ 0 → parts (l, n) m z = 0 := by
        intro n hn
        have hnr : ¬ ∃ x : P × ℤ, e x = (l, n) := by
          rintro ⟨x, hx⟩
          exact hn (congrArg Prod.snd hx).symm
        exact congrFun (congrFun
          (Function.extend_apply' (f := (e : P × ℤ → (P × ℤ) × ℕ)) mid₁ 0 (l, n) hnr) m) z
      have hrhs : (∑ᶠ k : ℕ, ((k.factorial : ℂ)⁻¹ • (c • ρC) ^ k) * mid l m (z + (k : ℤ))) =
          mid l m z := by
        rw [finsum_eq_single _ 0]
        · simp
        · intro k hk
          simp [hρ, zero_pow hk]
      rw [hrhs, ← hpart0]
      exact hasSum_single (0 : ℕ) fun n hn => by rw [hpart_ne n hn, map_zero]
  · let V : ℕ → Type := fun n =>
      ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n)
    obtain ⟨N₀, b₀, deg₀, u₀, hbu₀, hdu₀, hb₀⟩ := exists_homogeneousBasis_with_one Y
    have : FiniteDimensional ℂ HC := Module.Finite.of_basis b₀
    have h1ne : (1 : HC) ≠ 0 := hbu₀ ▸ b₀.ne_zero u₀
    have ha₁' : ∃ a : V 0, (1 : HC) = DirectSum.of V 0 a := by
      obtain ⟨a₁, ha₁⟩ := hb₀ u₀
      refine ⟨hdu₀ ▸ a₁, ?_⟩
      rw [← hbu₀, ha₁]
      generalize deg₀ u₀ = d at a₁ hdu₀
      cases hdu₀
      rfl
    have ha₂' : ∃ a : V 2, ρC = DirectSum.of V 2 a :=
      ⟨rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over)) 2 ρ,
        DirectSum.map_of (rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over))) 2 ρ⟩
    let vInit : Fin 2 → HC := fun j => if j = 0 then (1 : HC) else ρC
    let degInit : Fin 2 → ℕ := fun j => if j = 0 then 0 else 2
    have hv_homog : ∀ j : Fin 2, ∃ a : V (degInit j), vInit j = DirectSum.of V (degInit j) a := by
      intro j
      fin_cases j
      · simpa [vInit, degInit] using ha₁'
      · simpa [vInit, degInit] using ha₂'
    obtain ⟨a₁, ha₁⟩ := ha₁'
    obtain ⟨a₂, ha₂⟩ := ha₂'
    have ha₁_ne : a₁ ≠ 0 := fun h => h1ne (by rw [ha₁, h, map_zero])
    have ha₂_ne : a₂ ≠ 0 := fun h => hρ (by rw [ha₂, h, map_zero])
    have hv_li : LinearIndependent ℂ vInit := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hsum : g 0 • (1 : HC) + g 1 • ρC = 0 := by
        simpa [Fin.sum_univ_two, vInit] using hg
      have h0 : g 0 = 0 := by
        have hc0 : (g 0 • (1 : HC) + g 1 • ρC) 0 = 0 := congrArg (fun x : HC => x 0) hsum
        rw [DirectSum.add_apply, DirectSum.smul_apply, DirectSum.smul_apply,
          ha₁, ha₂, DirectSum.of_eq_same, DirectSum.of_eq_of_ne 2 0 a₂ (by decide),
          smul_zero, add_zero] at hc0
        exact (smul_eq_zero.mp hc0).resolve_right ha₁_ne
      have h1 : g 1 = 0 := by
        have hc2 : (g 0 • (1 : HC) + g 1 • ρC) 2 = 0 := congrArg (fun x : HC => x 2) hsum
        rw [DirectSum.add_apply, DirectSum.smul_apply, DirectSum.smul_apply,
          ha₁, ha₂, DirectSum.of_eq_of_ne 0 2 a₁ (by decide), DirectSum.of_eq_same,
          smul_zero, zero_add] at hc2
        exact (smul_eq_zero.mp hc2).resolve_right ha₂_ne
      intro i
      fin_cases i
      · exact h0
      · exact h1
    obtain ⟨L', h1L, b, deg, hb, hbInit, hdegInit⟩ :=
      exists_homogeneousBasis_extending (K := ℂ) (V := V) 1 vInit degInit hv_homog hv_li
    let u : Fin (L' + 1) := Fin.castLEEmb (Nat.add_le_add_right h1L 1) 0
    let r : Fin (L' + 1) := Fin.castLEEmb (Nat.add_le_add_right h1L 1) 1
    have hbu : b u = 1 := (hbInit 0).trans (by simp [vInit])
    have hdu : deg u = 0 := (hdegInit 0).trans (by simp [degInit])
    have hbr : b r = ρC := (hbInit 1).trans (by simp [vInit])
    have hdr : deg r = 2 := (hdegInit 1).trans (by simp [degInit])
    let A' : AddSubmonoid (((P × ℤ) × ℤ) × (J →₀ ℕ)) := linearMarkedCone Eff rk C
    have hA' : ∀ x ∈ A', {fs : List (((P × ℤ) × ℤ) × (J →₀ ℕ)) |
        (∀ y ∈ fs, y ∈ A' ∧ y ≠ 0) ∧ fs.sum = x}.Finite :=
      linearMarkedCone_finite hrk hEff C
    let T' := familyTwist bulkDegree A' hA'
    let φ := unmarkToMark (P := P) (J := J)
    let π := markToUnmark (P := P) (J := J)
    let s : ((P × ℤ) × ℤ) × (J →₀ ℕ) := (((0, 0), (1 : ℤ)), 0)
    let E := novikovSeries bulkDegree A hA exponent (fun _ => 1)
    let E_exp := novikovSeries bulkDegree A hA exponent (fun d => Complex.exp (c * (δ d : ℂ)))
    let E' := novikovSeries bulkDegree A' hA' (fun d => (exponent d, (0 : ℤ))) (fun _ => 1)
    have hE_exp : (fun d => Complex.exp (c * (δ d : ℂ)) • E d) = E_exp := by
      funext d
      refine TwistSeries.ext_of_mem fun q hK hg => ?_
      rw [TwistSeries.coeff_smul]
      by_cases hq : q = (exponent d, 0) <;>
        simp [E, E_exp, novikovSeries_def, familySeries_coeff, hK, hg, hq]
    have hE : ∀ d q, (E' d).coeff q = if φ (π q) = q then (E d).coeff (π q) else 0 := by
      intro d ⟨⟨x, k⟩, m⟩
      dsimp only [E', E]
      rw [novikovSeries_def, novikovSeries_def, familySeries_coeff, familySeries_coeff]
      by_cases hk : k = 0
      · subst hk
        have hφπ : φ (π ((x, (0 : ℤ)), m)) = ((x, (0 : ℤ)), m) := by
          rw [markToUnmark_apply, unmarkToMark_apply]
        rw [ite_eq_left hφπ]
        have hK' : (((x, (0 : ℤ)), m) ∈ T'.K ∧ T'.good ((x, (0 : ℤ)), m)) ↔
            ((x, m) ∈ T.K ∧ T.good (x, m)) := by
          rw [familyTwist_mem_K, familyTwist_mem_K, ← unmarkToMark_apply (x, m),
            unmarkToMark_mem_linearMarkedCone]
          simp only [T', T, familyTwist_good, unmarkToMark_apply]
          exact Iff.rfl
        by_cases hmem : (x, m) ∈ T.K ∧ T.good (x, m)
        · rw [ite_eq_left (hK'.mpr hmem), markToUnmark_apply, ite_eq_left hmem]
          by_cases heq : x = exponent d ∧ m = 0
          · rcases heq with ⟨rfl, rfl⟩
            simp
          · rw [ite_eq_right, ite_eq_right]
            · intro h
              exact heq ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
            · intro h
              exact heq ⟨congrArg (fun p => p.1.1) h, congrArg Prod.snd h⟩
        · rw [ite_eq_right fun h => hmem (hK'.mp h), markToUnmark_apply, ite_eq_right hmem]
      · have hφπ : φ (π ((x, k), m)) ≠ ((x, k), m) := by
          intro h
          rw [markToUnmark_apply, unmarkToMark_apply] at h
          exact hk (congrArg (fun p => p.1.2) h).symm
        rw [ite_eq_right hφπ]
        have hne : ((x, k), m) ≠ ((exponent d, (0 : ℤ)), (0 : J →₀ ℕ)) := fun h =>
          hk (congrArg (fun p => p.1.2) h)
        rw [ite_eq_right hne, ite_self]
    have hdata := solutionData_basisSolution Y b deg hb B cor hIn bulkDegree exponent (fun _ => 1)
      A hA u hbu hdu wt (linearRank rk C) (fun g hg h0 => linearRank_pos hrk hg h0)
      (map_zero exponent) rfl hexpMem
      (fun d hd h => hd (hexp0 d (congrArg Prod.fst h))) hexpFibFinite hwt
    have hS := basisSolution_divisor Y b deg hb B cor hIn u hbu hdu r hdr ρ hbr δ hδ hδ0
    have hx := twistSeries_familyTwist_commute_of_degree_two_letter bulkDegree A hA hb hdr τ hparity
    let τInt : (P × ℤ) × ℤ → (J →₀ ℕ) → HC := fun l m =>
      if l.2 = 0 then τ l.1 m else if l.2 = 1 ∧ l.1 = 0 ∧ m = 0 then c • ρC else 0
    let vInt : (P × ℤ) × ℤ → (J →₀ ℕ) → Polynomial HC := fun l m =>
      if l.2 = 0 then v l.1 m else 0
    have hτ' : ∀ q : ((P × ℤ) × ℤ) × (J →₀ ℕ), τInt q.1 q.2 =
        (if φ (π q) = q then τ (π q).1 (π q).2 else 0) + (if q = s then c • b r else 0) := by
      rintro ⟨⟨x, k⟩, m⟩
      by_cases hk0 : k = 0
      · subst hk0
        have hφπ : φ (π ((x, (0 : ℤ)), m)) = ((x, (0 : ℤ)), m) := by
          rw [markToUnmark_apply, unmarkToMark_apply]
        have hne : ((x, (0 : ℤ)), m) ≠ s := fun h => by
          have h2 := congrArg (fun p => p.1.2) h
          exact zero_ne_one h2
        rw [ite_eq_left hφπ, ite_eq_right hne]
        simp [τInt, π, markToUnmark_apply]
      · have hφπ : φ (π ((x, k), m)) ≠ ((x, k), m) := by
          intro h
          rw [markToUnmark_apply, unmarkToMark_apply] at h
          exact hk0 (congrArg (fun p => p.1.2) h).symm
        by_cases h1 : k = 1 ∧ x = 0 ∧ m = 0
        · rcases h1 with ⟨rfl, rfl, rfl⟩
          have hqs : (((0 : P × ℤ), (1 : ℤ)), (0 : J →₀ ℕ)) = s := rfl
          rw [ite_eq_right hφπ, ite_eq_left hqs]
          simp [τInt, hbr]
        · have hqs : ((x, k), m) ≠ s := fun h => h1 ⟨congrArg (fun p => p.1.2) h,
            congrArg (fun p => p.1.1) h, congrArg Prod.snd h⟩
          rw [ite_eq_right hφπ, ite_eq_right hqs]
          simp [τInt, hk0, h1]
    have hv' : ∀ q : ((P × ℤ) × ℤ) × (J →₀ ℕ), vInt q.1 q.2 =
        if φ (π q) = q then v (π q).1 (π q).2 else 0 := by
      rintro ⟨⟨x, k⟩, m⟩
      by_cases hk0 : k = 0
      · subst hk0
        have hφπ : φ (π ((x, (0 : ℤ)), m)) = ((x, (0 : ℤ)), m) := by
          rw [markToUnmark_apply, unmarkToMark_apply]
        rw [ite_eq_left hφπ]
        simp [vInt, π, markToUnmark_apply]
      · have hφπ : φ (π ((x, k), m)) ≠ ((x, k), m) := by
          intro h
          rw [markToUnmark_apply, unmarkToMark_apply] at h
          exact hk0 (congrArg (fun p => p.1.2) h).symm
        rw [ite_eq_right hφπ]
        simp [vInt, hk0]
    let mid : P × ℤ → (J →₀ ℕ) → ℤ → HC := fun l m z =>
      familyValue T E_exp (basisSolution Y B cor b deg) b
        (fun q => τ q.1 q.2) (fun q => v q.1 q.2) (l, m) z
    let partsInt : (P × ℤ) × ℤ → (J →₀ ℕ) → ℤ → HC := fun l m z =>
      familyValue T' E' (basisSolution Y B cor b deg) b
        (fun q => τInt q.1 q.2) (fun q => vInt q.1 q.2) (l, m) z
    let parts : (P × ℤ) × ℕ → (J →₀ ℕ) → ℤ → HC := fun l m z =>
      partsInt (natMarkToIntMark l) m z
    have hmid_val : OrdinaryFourierSolutionValue Y bulkDegree exponent
        (fun d => Complex.exp (c * (δ d : ℂ))) τ v mid :=
      ordinaryFourierSolutionValue_familyValue Y B cor b deg bulkDegree exponent
        (fun d => Complex.exp (c * (δ d : ℂ))) A hA hexpFibFinite hexpMem τ v
        hτsupp hτ0 hvsupp hparity a ha hIn hb
    have hs_mem : s ∈ A' := by
      rw [mem_linearMarkedCone]
      refine ⟨Eff.zero_mem, ?_, zero_le_one⟩
      show -((C : ℤ) * (rk 0 + ((0 : J →₀ ℕ).degree : ℤ))) ≤ 0
      simp
    have hpartsInt_val : OrdinaryFourierSolutionValue Y bulkDegree
        (fun d => (exponent d, (0 : ℤ))) (fun _ => 1) τInt vInt partsInt := by
      refine ordinaryFourierSolutionValue_familyValue Y B cor b deg bulkDegree
        (fun d => (exponent d, (0 : ℤ))) (fun _ => 1) A' hA'
        (fun x => (hexpFibFinite x.1).subset fun d hd => congrArg Prod.fst hd)
        (fun d => by
          rw [← unmarkToMark_apply (exponent d, (0 : J →₀ ℕ))]
          exact (unmarkToMark_mem_linearMarkedCone Eff rk C (exponent d, 0)).mpr (hexpMem d))
        τInt vInt ?_ ?_ ?_ ?_ a
        (by
          rw [mem_linearMarkedCone]
          refine ⟨Eff.zero_mem, ?_, le_refl 0⟩
          simp only [Prod.fst_zero, Prod.snd_zero, map_zero, Finsupp.degree_single,
            zero_add, Nat.cast_one, mul_one]
          exact neg_nonpos.mpr (Nat.cast_nonneg C))
        hIn hb
      · intro ⟨x, k⟩ m hnot
        by_cases hk0 : k = 0
        · subst hk0
          have hxnot : (x, m) ∉ A := fun hx => hnot (by
            rw [← unmarkToMark_apply (x, m)]
            exact (unmarkToMark_mem_linearMarkedCone Eff rk C (x, m)).mpr hx)
          simp [τInt, hτsupp x m hxnot]
        · by_cases h1 : k = 1 ∧ x = 0 ∧ m = 0
          · rcases h1 with ⟨rfl, rfl, rfl⟩
            exact absurd hs_mem hnot
          · simp [τInt, hk0, h1]
      · simp [τInt, hτ0]
      · intro ⟨x, k⟩ m hnot
        by_cases hk0 : k = 0
        · subst hk0
          have hxnot : (x, m) ∉ A := fun hx => hnot (by
            rw [← unmarkToMark_apply (x, m)]
            exact (unmarkToMark_mem_linearMarkedCone Eff rk C (x, m)).mpr hx)
          simp [vInt, hvsupp x m hxnot]
        · simp [vInt, hk0]
      · intro ⟨x, k⟩ m n hne
        by_cases hk0 : k = 0
        · subst hk0
          exact hparity x m n (by simpa [τInt] using hne)
        · by_cases h1 : k = 1 ∧ x = 0 ∧ m = 0
          · rcases h1 with ⟨rfl, rfl, rfl⟩
            have hn2 : n = 2 := by
              by_contra hn2
              have hz : (c • ρC) n = 0 := by
                rw [DirectSum.smul_apply, ha₂, DirectSum.of_eq_of_ne 2 n a₂ hn2, smul_zero]
              exact hne (by simpa [τInt] using hz)
            subst hn2
            simp
          · exfalso
            exact hne (by simp [τInt, hk0, h1])
    have hparts_val : OrdinaryFourierSolutionValue Y bulkDegree (fun d => (exponent d, (0 : ℕ)))
        (fun _ => 1)
        (fun l m => if l.2 = 0 then τ l.1 m else
          if l.2 = 1 ∧ l.1 = 0 ∧ m = 0 then c • ρC else 0)
        (fun l m => if l.2 = 0 then v l.1 m else 0) parts := by
      have hexpNat : (fun d => natMarkToIntMark (exponent d, (0 : ℕ))) =
          fun d => (exponent d, (0 : ℤ)) :=
        funext fun d => by rw [natMarkToIntMark_apply]; rfl
      have hRes := ordinaryFourierSolutionValue_restrict Y bulkDegree
        (fun d => (exponent d, (0 : ℕ))) (fun _ => 1) natMarkToIntMark natMarkToIntMark_injective
        (τ' := τInt) (v' := vInt) (out' := partsInt)
        (fun ⟨x, k⟩ hnr => by
          have hklt : k < 0 := by
            by_contra hkge
            push Not at hkge
            exact hnr ⟨(x, k.toNat), by
              rw [natMarkToIntMark_apply]
              exact Prod.ext rfl (Int.toNat_of_nonneg hkge)⟩
          funext m
          have hk0 : k ≠ 0 := ne_of_lt hklt
          have hk1 : k ≠ 1 := ne_of_lt (lt_trans hklt zero_lt_one)
          simp [τInt, hk0, hk1])
        (fun ⟨x, k⟩ hnr => by
          have hklt : k < 0 := by
            by_contra hkge
            push Not at hkge
            exact hnr ⟨(x, k.toNat), by
              rw [natMarkToIntMark_apply]
              exact Prod.ext rfl (Int.toNat_of_nonneg hkge)⟩
          funext m
          have hk0 : k ≠ 0 := ne_of_lt hklt
          simp [vInt, hk0])
        (by rwa [hexpNat])
      have hτcomp : τInt ∘ natMarkToIntMark = fun l m =>
          if l.2 = 0 then τ l.1 m else if l.2 = 1 ∧ l.1 = 0 ∧ m = 0 then c • ρC else 0 := by
        funext ⟨x, n⟩ m
        simp [τInt, natMarkToIntMark_apply]
      have hvcomp : vInt ∘ natMarkToIntMark = fun l m =>
          if l.2 = 0 then v l.1 m else 0 := by
        funext ⟨x, n⟩ m
        simp [vInt, natMarkToIntMark_apply]
      rw [hτcomp, hvcomp] at hRes
      exact hRes
    refine ⟨mid, parts, hmid_val, hparts_val, fun l m z coordinate => ?_⟩
    have hs_good : s ∈ T'.K ∧ T'.good s :=
      ⟨(familyTwist_mem_K bulkDegree A' hA' s).mpr hs_mem,
       (familyTwist_good bulkDegree A' hA' s).mpr fun _ _ => Nat.zero_le _⟩
    have hind : ∀ p q : (P × ℤ) × (J →₀ ℕ), ∀ m₁ n₁ : ℕ,
        φ p + m₁ • s = φ q + n₁ • s → p = q ∧ m₁ = n₁ := by
      rintro ⟨x₁, m₁⟩ ⟨x₂, m₂⟩ k₁ k₂ h
      have h1 : x₁ = x₂ := by
        have := congrArg (fun y => y.1.1) h
        simpa [φ, unmarkToMark_apply, s] using this
      have h2 : (k₁ : ℤ) = (k₂ : ℤ) := by
        have := congrArg (fun y => y.1.2) h
        simpa [φ, unmarkToMark_apply, s] using this
      have h3 : m₁ = m₂ := by
        have := congrArg Prod.snd h
        simpa [φ, unmarkToMark_apply, s] using this
      exact ⟨Prod.ext h1 h3, Nat.cast_injective h2⟩
    have hsr : ∀ q, T'.sgn q s = 1 := fun q => by
      have h1 : T'.sgn q s = T'.sgn q 0 := by simp only [T', familyTwist_sgn, s]; rfl
      rw [h1, T'.sgn_zero_right]
    have hsl : ∀ q, T'.sgn s q = 1 := fun q => by
      have h1 : T'.sgn s q = T'.sgn 0 q := by simp only [T', familyTwist_sgn, s]; rfl
      rw [h1, T'.sgn_zero_left]
    have hg : ∀ q, T'.good q → T'.good (q + s) := fun q hq => by
      rw [familyTwist_good] at hq ⊢
      intro j hj
      simpa [s] using hq j hj
    have hSum := hasSum_familyValue_markedShift (T := T) (T' := T')
      φ π markToUnmark_unmarkToMark
      (fun p => by
        rw [familyTwist_mem_K, familyTwist_mem_K]
        exact unmarkToMark_mem_linearMarkedCone Eff rk C p)
      (fun p => by simp only [T', T, familyTwist_good, φ, unmarkToMark_apply])
      (fun p q => by simp only [T', T, familyTwist_sgn, φ, unmarkToMark_apply])
      s hs_good hind hsr hsl hg E E' (fun d q => by by_cases h : φ (π q) = q <;> simp [hE, h])
      (basisSolution Y B cor b deg) b hdata r c (fun d => (δ d : ℂ)) hS
      (fun q => τ q.1 q.2) (fun q => v q.1 q.2) hτ0 hx
      (fun q => τInt q.1 q.2) (fun q => vInt q.1 q.2)
      (fun q => by by_cases h1 : φ (π q) = q <;> by_cases h2 : q = s <;> simp [hτ', h1, h2])
      (fun q => by by_cases h1 : φ (π q) = q <;> simp [hv', h1])
      (l, m) z coordinate
    rw [hE_exp, hbr] at hSum
    have hmark : ∀ n : ℕ, φ (l, m) + n • s = (natMarkToIntMark (l, n), m) := by
      intro n
      refine Prod.ext (Prod.ext ?_ ?_) ?_ <;>
        simp [φ, unmarkToMark_apply, natMarkToIntMark_apply, s]
    simpa only [parts, partsInt, mid, hmark] using hSum

end HodgeAtoms
