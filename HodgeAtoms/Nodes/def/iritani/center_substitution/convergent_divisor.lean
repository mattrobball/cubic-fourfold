module

public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.cor_relations
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_tangent_first_chern_degree
public import HodgeAtoms.Nodes.«def».iritani.divisor_shifted_fourier_solution_value
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_convergent_value
import HodgeAtoms.Nodes.«def».iritani.center_substitution.marked_value_linear
import HodgeAtoms.Nodes.«def».iritani.center_substitution.raw_term_local
import HodgeAtoms.Nodes.«def».iritani.center_substitution.convergent_value_def.api
import HodgeAtoms.Nodes.«def».iritani.divisor_shifted_fourier_solution_value.api
import HodgeAtoms.Nodes.«def».iritani.divisor_shifted_fourier_solution_value.uniqueness
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.injective_maximal
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.exponent_cone
import HodgeAtoms.Nodes.«def».qrr_normalized_twist.twist_data

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical DirectSum

namespace HodgeAtoms

variable (Y : SmoothProjectiveComplexVariety)

local notation "HC" => OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ
local notation "toC" => DirectSum.map (rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over)))

/-- The value of the ordinary Fourier solution at one index depends only on the inputs at the
indices which divide it. -/
theorem ordinaryFourierSolutionValue_congr_of_parts {L J : Type} [AddCommMonoid L] [LinearOrder J]
    (bulkDegree : J → ℤ) (exponent : effectiveNumericalCurveClasses Y.structureMap → L)
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    (K : AddSubmonoid (L × (J →₀ ℕ))) (hexp : ∀ d, (exponent d, 0) ∈ K)
    {τ τ' : L → (J →₀ ℕ) → HC} {v v' : L → (J →₀ ℕ) → Polynomial HC}
    {out out' : L → (J →₀ ℕ) → ℤ → HC}
    (hτ : ∀ x, x ∉ K → τ x.1 x.2 = 0) (hτ' : ∀ x, x ∉ K → τ' x.1 x.2 = 0)
    (hv : ∀ x, x ∉ K → v x.1 x.2 = 0) (hv' : ∀ x, x ∉ K → v' x.1 x.2 = 0)
    (p : L × (J →₀ ℕ))
    (hp : ∀ x ∈ K, (∃ y ∈ K, x + y = p) → τ x.1 x.2 = τ' x.1 x.2 ∧ v x.1 x.2 = v' x.1 x.2)
    (h : OrdinaryFourierSolutionValue Y bulkDegree exponent character τ v out)
    (h' : OrdinaryFourierSolutionValue Y bulkDegree exponent character τ' v' out') (z : ℤ) :
    out p.1 p.2 z = out' p.1 p.2 z := by
  obtain ⟨B, cor, hin, hs⟩ :=
    (ordinaryFourierSolutionValue_def_rawTerm Y bulkDegree exponent character τ v out).mp h
  obtain ⟨B', cor', hin', hs'⟩ :=
    (ordinaryFourierSolutionValue_def_rawTerm Y bulkDegree exponent character τ' v' out').mp h'
  obtain ⟨rfl, rfl⟩ := ordinaryFundamentalSolutionInputs_unique Y B B' cor cor' hin hin'
  obtain ⟨n, b, deg, hb⟩ := exists_homogeneousBasis_ordinaryCohomologyRing Y
  rw [(hs n b deg hb p.1 p.2 z).2, (hs' n b deg hb p.1 p.2 z).2]
  exact finsum_congr fun t => ordinaryFourierSolutionRawTerm_congr_of_parts bulkDegree exponent
    character b deg B cor K hexp hτ hτ' hv hv' p hp z t

/-- A family is an ordinary Fourier solution value if at each index its value there is the
value of inputs which agree with the given ones at the indices dividing it. -/
theorem ordinaryFourierSolutionValue_of_local {L J : Type} [AddCommMonoid L] [LinearOrder J]
    (bulkDegree : J → ℤ) (exponent : effectiveNumericalCurveClasses Y.structureMap → L)
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    (K : AddSubmonoid (L × (J →₀ ℕ))) (hexp : ∀ d, (exponent d, 0) ∈ K)
    {τ : L → (J →₀ ℕ) → HC} {v : L → (J →₀ ℕ) → Polynomial HC}
    (hτ : ∀ x, x ∉ K → τ x.1 x.2 = 0) (hv : ∀ x, x ∉ K → v x.1 x.2 = 0)
    (τ' : L × (J →₀ ℕ) → L → (J →₀ ℕ) → HC) (v' : L × (J →₀ ℕ) → L → (J →₀ ℕ) → Polynomial HC)
    (out : L × (J →₀ ℕ) → L → (J →₀ ℕ) → ℤ → HC)
    (hτ' : ∀ p x, x ∉ K → τ' p x.1 x.2 = 0) (hv' : ∀ p x, x ∉ K → v' p x.1 x.2 = 0)
    (hp : ∀ p, ∀ x ∈ K, (∃ y ∈ K, x + y = p) →
      τ x.1 x.2 = τ' p x.1 x.2 ∧ v x.1 x.2 = v' p x.1 x.2)
    (h : ∀ p, OrdinaryFourierSolutionValue Y bulkDegree exponent character (τ' p) (v' p) (out p)) :
    OrdinaryFourierSolutionValue Y bulkDegree exponent character τ v
      fun l m z => out (l, m) l m z := by
  obtain ⟨B, cor, hin, -⟩ :=
    (ordinaryFourierSolutionValue_def_rawTerm Y bulkDegree exponent character _ _ _).mp (h 0)
  refine (ordinaryFourierSolutionValue_def_rawTerm Y bulkDegree exponent character τ v _).mpr
    ⟨B, cor, hin, fun n b deg hb l m z => ?_⟩
  obtain ⟨B', cor', hin', hs'⟩ :=
    (ordinaryFourierSolutionValue_def_rawTerm Y bulkDegree exponent character _ _ _).mp (h (l, m))
  obtain ⟨rfl, rfl⟩ := ordinaryFundamentalSolutionInputs_unique Y B B' cor cor' hin hin'
  have he := funext fun t => ordinaryFourierSolutionRawTerm_congr_of_parts bulkDegree exponent
    character b deg B cor K hexp hτ (hτ' (l, m)) hv (hv' (l, m)) (l, m) (hp (l, m)) z t
  dsimp only at he ⊢
  rw [he]
  exact hs' n b deg hb l m z

/-- The elements dividing a given element of a cone with a positive integral rank and a
bulk monomial form a finite set. -/
theorem finite_parts_of_rank {P J : Type*} [AddCommGroup P] (Eff : AddSubmonoid P) (rk : P →+ ℤ)
    (hrk : ∀ l ∈ Eff, l ≠ 0 → 0 < rk l) (hEff : ∀ n : ℤ, {l | l ∈ Eff ∧ rk l ≤ n}.Finite)
    (p : P × (J →₀ ℕ)) :
    {x : P × (J →₀ ℕ) | x.1 ∈ Eff ∧ ∃ y : P × (J →₀ ℕ), y.1 ∈ Eff ∧ x + y = p}.Finite := by
  refine ((hEff (rk p.1)).prod (finsupp_le_finite_heat p.2)).subset ?_
  rintro x ⟨hx, y, hy, rfl⟩
  have hy0 : 0 ≤ rk y.1 := by
    by_cases h : y.1 = 0
    · rw [h, map_zero]
    · exact (hrk _ hy h).le
  refine ⟨⟨hx, ?_⟩, ?_⟩
  · show rk x.1 ≤ rk (x.1 + y.1)
    rw [map_add]
    omega
  · show x.2 ≤ x.2 + y.2
    exact le_self_add

/-- The divisor equation for the convergent value `M(τ)v`. If the constant term of `τ` is the
divisor `c • ρ` and the pole orders of `τ - c • ρ` and `v` have a superadditive bound, then the
convergent value is the exponential of the divisor applied to the ordinary value at
`τ - c • ρ` with the Novikov character `exp (c δ)`. -/
theorem OrdinaryFourierSolutionConvergentValue.divisorShifted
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
    (bound : P → (J →₀ ℕ) → ℕ) (hb0 : bound 0 0 = 0)
    (hbadd : ∀ l ∈ Eff, ∀ l' ∈ Eff, ∀ m m', bound l m + bound l' m' ≤ bound (l + l') (m + m'))
    {τ : P × ℤ → (J →₀ ℕ) → HC} {v : P × ℤ → (J →₀ ℕ) → Polynomial HC}
    {out : P × ℤ → (J →₀ ℕ) → ℤ → HC}
    (hτ0 : τ 0 0 = c • (toC (DirectSum.of _ 2 ρ) : HC))
    (hsupp : ∀ (l : P) (k : ℤ) (m : J →₀ ℕ), ¬ (l ∈ Eff ∧ -(bound l m : ℤ) ≤ k) →
      τ (l, k) m = 0 ∧ v (l, k) m = 0)
    (hparity : ∀ l m n, (τ l m) n ≠ 0 →
      (Odd n ↔ Odd (m.sum fun j e => (e : ℤ) * bulkDegree j)))
    (h : OrdinaryFourierSolutionConvergentValue Y bulkDegree exponent τ v out) :
    DivisorShiftedFourierSolutionValue Y bulkDegree exponent
      (c • (toC (DirectSum.of _ 2 ρ) : HC)) (fun d => c * (δ d : ℂ)) τ v out := by
  set R : HC := c • (toC (DirectSum.of _ 2 ρ) : HC) with hR
  obtain ⟨parts0, hparts0, hsum0⟩ :=
    (ordinaryFourierSolutionConvergentValue_iff Y bulkDegree exponent τ v out).mp h
  have hfin := finite_parts_of_rank (J := J) Eff rk hrk hEff
  let Dv (p x : P × (J →₀ ℕ)) : Prop :=
    x.1 ∈ Eff ∧ ∃ y : P × (J →₀ ℕ), y.1 ∈ Eff ∧ x + y = p
  let Cp (p : P × (J →₀ ℕ)) : ℕ := C + (hfin p).toFinset.sup fun x => bound x.1 x.2
  let τ' (p : P × (J →₀ ℕ)) (l : P × ℤ) (m : J →₀ ℕ) : HC :=
    if Dv p (l.1, m) ∧ ¬ (l = 0 ∧ m = 0) then τ l m else 0
  let v' (p : P × (J →₀ ℕ)) (l : P × ℤ) (m : J →₀ ℕ) : Polynomial HC :=
    if Dv p (l.1, m) then v l m else 0
  have hrk0 : ∀ l ∈ Eff, 0 ≤ rk l := fun l hl => by
    by_cases h0 : l = 0
    · rw [h0, map_zero]
    · exact (hrk _ hl h0).le
  have key (p : P × (J →₀ ℕ)) := exists_markedFourierValue_of_linear_cone Y bulkDegree exponent
    Eff rk hrk hEff hexpEff hexp0 hexpFin (Cp p) (fun d => by
      have h1 := hexpC d
      have h2 := hrk0 _ (hexpEff d)
      have h3 : (C : ℤ) ≤ (Cp p : ℤ) := by exact_mod_cast Nat.le_add_right _ _
      nlinarith) wt hwt ρ δ hδ hδ0 c (τ' p) (v' p) (ite_eq_right fun h => h.2 ⟨rfl, rfl⟩)
    (fun l k m hlk => by
      by_cases hd : Dv p (l, m)
      · have hb1 : bound l m ≤ Cp p := (Finset.le_sup (f := fun x : P × (J →₀ ℕ) =>
          bound x.1 x.2) ((hfin p).mem_toFinset.mpr hd)).trans (Nat.le_add_left _ _)
        have hk : ¬ -(bound l m : ℤ) ≤ k := fun hk => hlk ⟨hd.1, by
          by_cases h0 : l = 0 ∧ m = 0
          · obtain ⟨rfl, rfl⟩ := h0
            rw [hb0] at hk
            simpa using hk
          · have h1 : (1 : ℤ) ≤ rk l + (m.degree : ℤ) := by
              by_cases hl : l = 0
              · have : m.degree ≠ 0 := fun hm => h0 ⟨hl, (Finsupp.degree_eq_zero_iff m).mp hm⟩
                rw [hl, map_zero]
                omega
              · have := hrk l hd.1 hl
                omega
            have h2 : (bound l m : ℤ) ≤ (Cp p : ℤ) := by exact_mod_cast hb1
            nlinarith⟩
        have h1 := hsupp l k m fun h => hk h.2
        exact ⟨(ite_eq_iff.mpr (Or.elim (em _) (fun h => Or.inl ⟨h, h1.1⟩) fun h => Or.inr ⟨h, rfl⟩)),
          (ite_eq_left hd).trans h1.2⟩
      · exact ⟨ite_eq_right fun h => hd h.1, ite_eq_right hd⟩)
    (fun l m n hn => by
      by_cases hd : Dv p (l.1, m) ∧ ¬ (l = 0 ∧ m = 0)
      · have e : τ' p l m = τ l m := ite_eq_left hd
        exact hparity l m n (by rwa [e] at hn)
      · have e : τ' p l m = 0 := ite_eq_right hd
        exact absurd (by rw [e]; rfl) hn)
  choose mid parts hmid hparts hsum using key
  have hnil : IsNilpotent R := by
    rw [hR]
    refine IsNilpotent.smul ?_ c
    rw [show (toC (DirectSum.of _ 2 ρ) : HC) = DirectSum.of _ 2 _ from DirectSum.map_of _ _ _]
    refine ⟨TopologicalSpace.dim Y.over.left + 1, ?_⟩
    apply QRR.cohomology_eq_zero Y (2 * (TopologicalSpace.dim Y.over.left + 1)) (by omega)
    rw [DirectSum.ofPow, show 2 * (TopologicalSpace.dim Y.over.left + 1) =
      (TopologicalSpace.dim Y.over.left + 1) • 2 by simp [mul_comm]]
    exact DirectSum.of_mem_summand _ _
  let K : AddSubmonoid ((P × ℤ) × (J →₀ ℕ)) :=
    Eff.comap ((AddMonoidHom.fst P ℤ).comp (AddMonoidHom.fst (P × ℤ) (J →₀ ℕ)))
  have hoff (x : (P × ℤ) × (J →₀ ℕ)) (hx : x ∉ K) : τ x.1 x.2 = 0 ∧ v x.1 x.2 = 0 :=
    hsupp x.1.1 x.1.2 x.2 fun h => hx h.1
  refine (divisorShiftedFourierSolutionValue_def Y bulkDegree exponent R _ τ v out).mpr
    ⟨hτ0, fun l m z => mid (l.1, m) l m z, ?_, fun l m z => ⟨?_, ?_⟩⟩
  · refine ordinaryFourierSolutionValue_of_local Y bulkDegree exponent _ K hexpEff
      (fun x hx => ?_) (fun x hx => (hoff x hx).2) (fun p => τ' (p.1.1, p.2))
      (fun p => v' (p.1.1, p.2)) (fun p => mid (p.1.1, p.2))
      (fun p x hx => ite_eq_right fun h => hx h.1.1) (fun p x hx => ite_eq_right fun h => hx h.1)
      (fun p x hx hy => ?_) (fun p => hmid (p.1.1, p.2))
    · refine (ite_eq_right fun h => hx ?_).trans (hoff x hx).1
      show x.1.1 ∈ Eff
      rw [h.1]
      exact Eff.zero_mem
    · obtain ⟨y, hy, rfl⟩ := hy
      have hd : Dv ((x + y).1.1, (x + y).2) (x.1.1, x.2) := ⟨hx, (y.1.1, y.2), hy, rfl⟩
      refine ⟨?_, (ite_eq_left hd).symm⟩
      by_cases h0 : x.1 = 0 ∧ x.2 = 0
      · rw [ite_eq_left h0, h0.1, h0.2, hτ0, sub_self]
        exact (ite_eq_right fun h => h.2 ⟨rfl, rfl⟩).symm
      · exact (ite_eq_right h0).trans (ite_eq_left ⟨hd, h0⟩).symm
  · obtain ⟨n, hn⟩ := hnil
    refine (Finset.range n).finite_toSet.subset fun k hk => ?_
    rw [Finset.coe_range, Set.mem_Iio]
    by_contra hge
    exact hk (by simp only [pow_eq_zero_of_le (not_lt.mp hge) hn, smul_zero, zero_mul])
  · refine sub_eq_zero.mp ((Module.forall_dual_apply_eq_zero_iff ℂ _).mp fun f => ?_)
    rw [map_sub, sub_eq_zero]
    refine (hsum0 l m z f).unique (((hsum (l.1, m) l m z f)).congr_fun ?_)
    intro n
    refine congrArg f ?_
    let K' : AddSubmonoid (((P × ℤ) × ℕ) × (J →₀ ℕ)) :=
      Eff.comap ((AddMonoidHom.fst P ℤ).comp ((AddMonoidHom.fst (P × ℤ) ℕ).comp
        (AddMonoidHom.fst ((P × ℤ) × ℕ) (J →₀ ℕ))))
    have h0K (x : ((P × ℤ) × ℕ) × (J →₀ ℕ)) (hx : x ∉ K') : ¬ x.1.1 = 0 := fun h => hx (by
      show x.1.1.1 ∈ Eff
      rw [h]
      exact Eff.zero_mem)
    refine Eq.symm (ordinaryFourierSolutionValue_congr_of_parts Y bulkDegree
      (fun d => (exponent d, (0 : ℕ))) (fun _ => 1) K' hexpEff
      (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_) ((l, n), m)
      (fun x hx hy => ?_) (hparts (l.1, m)) hparts0 z)
    · rw [show τ' (l.1, m) x.1.1 x.2 = 0 from ite_eq_right fun h => hx h.1.1,
        ite_eq_right (c := x.1.2 = 1 ∧ x.1.1 = 0 ∧ x.2 = 0) fun h => h0K x hx h.2.1, ite_self]
    · rw [(hoff (x.1.1, x.2) hx).1, ite_self]
    · split_ifs
      · exact ite_eq_right fun h => hx h.1
      · rfl
    · rw [(hoff (x.1.1, x.2) hx).2, ite_self]
    · obtain ⟨y, hy, he⟩ := hy
      have hd : Dv (l.1, m) (x.1.1.1, x.2) :=
        ⟨hx, (y.1.1.1, y.2), hy, Prod.ext (congrArg (fun w => w.1.1.1) he)
          (congrArg (fun w => w.2) he)⟩
      have hv : v' (l.1, m) x.1.1 x.2 = v x.1.1 x.2 := ite_eq_left hd
      refine ⟨?_, by rw [hv]⟩
      by_cases h0 : x.1.1 = 0 ∧ x.2 = 0
      · have ht : τ' (l.1, m) x.1.1 x.2 = 0 := ite_eq_right fun h => h.2 h0
        rw [ht, h0.1, h0.2, hτ0]
        by_cases h1 : x.1.2 = 0
        · rw [ite_eq_left h1, ite_eq_left (c := (0 : P × ℤ) = 0 ∧ (0 : J →₀ ℕ) = 0) ⟨rfl, rfl⟩,
            ite_eq_right fun h => zero_ne_one (h1.symm.trans h)]
        · rw [ite_eq_right h1, ite_eq_left (c := (0 : P × ℤ) = 0 ∧ (0 : J →₀ ℕ) = 0) ⟨rfl, rfl⟩]
          by_cases h2 : x.1.2 = 1
          · rw [ite_eq_left ⟨h2, rfl, rfl⟩, ite_eq_left h2]
          · rw [ite_eq_right fun h => h2 h.1, ite_eq_right h2]
      · have ht : τ' (l.1, m) x.1.1 x.2 = τ x.1.1 x.2 := ite_eq_left ⟨hd, h0⟩
        rw [ht, ite_eq_right (c := x.1.2 = 1 ∧ x.1.1 = 0 ∧ x.2 = 0) fun h => h0 h.2,
          ite_eq_right h0]

end HodgeAtoms
