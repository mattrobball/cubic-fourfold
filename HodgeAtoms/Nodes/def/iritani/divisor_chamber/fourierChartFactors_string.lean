module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.fourier_chart_factors
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value

import HodgeAtoms.Nodes.«def».iritani.divisor_chamber.string_ray
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.cone_existence
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.center_basis_one
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.solution_relations
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.solution_value_eq
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_divisor_derivative.family_basic
import HodgeAtoms.Nodes.«def».iritani.center_substitution.substitution_kernel
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.normalized_cone_factorization.center_stationary_factorization.center_cone_inputs
import Mathlib.Tactic
public section
open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
namespace HodgeAtoms

/-- The string equation restores the removed exponential on a chamber. -/
theorem fourierChartFactors_string
    (Y : SmoothProjectiveComplexVariety) {G J : Type} [AddCommGroup G] [LinearOrder J]
    (C : AddSubmonoid G) (wt : G →+ ℤ) (bulk : J → ℤ)
    (a : J) (heven : ∀ l, Even (wt l))
    (ex : effectiveNumericalCurveClasses Y.structureMap → G)
    (hex : ∀ d, ex d ∈ C) (hi : Function.Injective ex) (he : ex 0 = 0)
    (w : G →+ ℝ) (hw : ∀ l ∈ C, l ≠ 0 → 0 < w l)
    (hf : ∀ B : ℝ, {l : C | w l.val < B}.Finite)
    (rank : G →+ ℤ) (hrank : ∀ l ∈ C, l ≠ 0 → 0 < rank l)
    (s : G) (hs : s ∈ C) (hd : wt s = 2)
    (Q : FourierChartFactors (ComplexPoint Y.over) G J C wt bulk)
    (h0 : Q.primary 0 0 = 0) (hv : Q.regular 0 0 = 1) (h1 : Q.primary s 0 = 0)
    (mid out : G → (J →₀ ℕ) → ℤ → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (hsol : OrdinaryFourierSolutionValue Y bulk ex (fun _ => 1) Q.primary Q.regular mid)
    (hconv : ∀ l m z, let term := fun i : ℕ => ((i.factorial : ℂ)⁻¹) • mid (l - i • s) m (z + i)
      (Function.support term).Finite ∧ out l m z = ∑ᶠ i, term i) :
    ∃ R : FourierChartFactors (ComplexPoint Y.over) G J C wt bulk,
      R.primary 0 0 = 0 ∧ R.regular 0 0 = 1 ∧ R.primary s 0 = 1 ∧
      OrdinaryFourierSolutionValue Y bulk ex (fun _ => 1) R.primary R.regular out := by
  classical
  letI := smoothOfRelativeDimension_dim Y
  have hs0 : s ≠ 0 := by intro h; rw [h,map_zero] at hd; omega
  obtain ⟨N,b,deg,u,hu,hdu,hb⟩ := exists_homogeneousBasis_with_one Y
  obtain ⟨B,cor,hIn,_⟩ :=
    (ordinaryFourierSolutionValue_def_rawTerm Y bulk ex (fun _ => 1)
      Q.primary Q.regular mid).mp hsol
  let P := fun l m => if l = s ∧ m = 0 then (1 : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    else Q.primary l m
  have hP0 : P 0 0 = 0 := by simp [P,Ne.symm hs0,h0]
  have hP1 : P s 0 = 1 := by simp [P]
  have hPs (l m) (h : l ∉ (C : Set G) ∨ (∃ j, Odd (bulk j) ∧ 1 < m j)) :
      P l m = 0 ∧ Q.regular l m = 0 := by
    have hn : ¬ (l = s ∧ m = 0) := by
      rintro ⟨rfl,rfl⟩
      rcases h with h|⟨j,_,h⟩
      · exact h hs
      · simp at h
    rw [show P l m = Q.primary l m from ite_eq_right hn]
    exact Q.support l m h
  have hPd (l m n) (hn : (P l m) n ≠ 0) :
      (n : ℤ) + wt l + m.sum (fun j k => (k : ℤ) * bulk j) = 2 := by
    by_cases h : l = s ∧ m = 0
    · obtain ⟨rfl,rfl⟩ := h
      have hn0 : n = 0 := by
        by_contra hne
        obtain ⟨c,hc⟩ := hb u
        rw [hP1, ← hu, hc, DirectSum.of_eq_of_ne _ _ _ (by omega)] at hn
        exact hn rfl
      simp [hn0,hd]
    rw [show P l m = Q.primary l m from ite_eq_right h] at hn
    exact Q.primary_degree l m n hn
  let R : FourierChartFactors (ComplexPoint Y.over) G J C wt bulk :=
    ⟨P,Q.regular,hPs,hPd,Q.regular_degree⟩
  refine ⟨R,hP0,hv,hP1,?_⟩
  let A := C.prod (⊤ : AddSubmonoid (J →₀ ℕ))
  have hA := finite_decompositions_prod C (⊤ : AddSubmonoid (J →₀ ℕ))
    (finite_decompositions_of_energy C (w.comp C.subtype)
      (fun l hl => hw l l.property (fun he => hl (Subtype.ext he))) hf)
    (fun m _ => finite_decompositions_finsupp m)
  let T := familyTwist bulk A hA
  let E := novikovSeries bulk A hA ex (fun _ => 1)
  let S := basisSolution Y B cor b deg
  have hmem (d) : (ex d,0) ∈ A := ⟨hex d,trivial⟩
  have hbad (l : G) (m : J →₀ ℕ) (h : (l,m) ∉ A) : l ∉ (C : Set G) :=
    fun hl => h ⟨hl,trivial⟩
  have hτ := fun l m h => (Q.support l m (Or.inl (hbad l m h))).1
  have hv' := fun l m h => (Q.support l m (Or.inl (hbad l m h))).2
  have hmid := OrdinaryFourierSolutionValue.eq_familyValue Y B cor hIn b deg hb
    bulk ex (fun _ => 1) A hA hmem hτ hv' hsol
  have hpar (l m n) (hn : (P l m) n ≠ 0) :
      Odd n ↔ Odd (m.sum fun j k => (k : ℤ) * bulk j) := by
    have hh := hPd l m n hn
    obtain ⟨r,hr⟩ := heven l
    rw [Nat.odd_iff, Int.odd_iff]
    omega
  have hfib (l : G) : {d | ex d = l}.Finite :=
    Set.Subsingleton.finite fun _ h _ h' => hi (Eq.trans h (Eq.symm h'))
  have hnew := ordinaryFourierSolutionValue_familyValue Y B cor b deg bulk ex (fun _ => 1)
    A hA hfib hmem P Q.regular (fun l m h => (hPs l m (Or.inl (hbad l m h))).1)
    hP0 hv' hpar a ⟨C.zero_mem,trivial⟩ hIn hb
  suffices hout : out = fun l m z =>
      familyValue T E S b (fun g => P g.1 g.2) (fun g => Q.regular g.1 g.2) (l,m) z by
    rw [hout]
    exact hnew
  let x := fun i => TwistSeries.ofFun T fun g => b.repr (Q.primary g.1 g.2) i
  let v := fun k i => TwistSeries.ofFun T fun g => b.repr ((Q.regular g.1 g.2).coeff k) i
  let η := TwistSeries.ofFun T fun g => if g = (s,0) then 1 else 0
  have hTK (g) : g ∈ T.K ↔ g.1 ∈ C := by
    rw [familyTwist_mem_K]
    exact ⟨fun h => h.1,fun h => ⟨h,trivial⟩⟩
  have hTKs : (s,0) ∈ T.K := (hTK _).mpr hs
  have hgood : T.good (s,0) := (familyTwist_good bulk A hA _).mpr (fun _ _ => Nat.zero_le _)
  have hη (g) : η.coeff g = if g = (s,0) then 1 else 0 := by
    rw [TwistSeries.ofFun_coeff]
    by_cases h : g = (s,0)
    · subst g; rw [ite_eq_left ⟨hTKs,hgood⟩]
    · simp only [ite_eq_right h,ite_self]
  have hup : (fun i => TwistSeries.ofFun T fun g => b.repr (P g.1 g.2) i) =
      Function.update x u (x u + η) := by
    funext i
    apply TwistSeries.ext_of_mem
    intro g hg hgood'
    have eq : P g.1 g.2 = Q.primary g.1 g.2 + if g = (s,0) then b u else 0 := by
      by_cases h : g = (s,0)
      · subst g; simp [P,h1,hu]
      · rw [ite_eq_right h,add_zero]
        exact ite_eq_right (fun he => h (Prod.ext he.1 he.2))
    rw [TwistSeries.ofFun_coeff, ite_eq_left (show g ∈ T.K ∧ T.good g from ⟨hg,hgood'⟩), eq, map_add, Finsupp.add_apply]
    by_cases hiu : i = u
    · subst i
      rw [Function.update_self, TwistSeries.coeff_add,hη,TwistSeries.ofFun_coeff,ite_eq_left (show g ∈ T.K ∧ T.good g from ⟨hg,hgood'⟩)]
      split_ifs <;> simp
    · rw [Function.update_of_ne hiu,TwistSeries.ofFun_coeff,ite_eq_left (show g ∈ T.K ∧ T.good g from ⟨hg,hgood'⟩)]
      split_ifs <;> simp [hiu]
  have hx (i g) (h : (x i).coeff g ≠ 0) : b.repr (Q.primary g.1 g.2) i ≠ 0 := by
    rw [TwistSeries.ofFun_coeff] at h
    split_ifs at h
    · exact h
    · exact (h rfl).elim
  have hpar' (i g) (h : (x i).coeff g ≠ 0) :
      Odd (bulkOddExp bulk g.2) ↔ Odd (deg i : ℤ) := by
    have hh := fourierChartFactors_primary_repr_degree Q Q.primary (fun _ _ _ => rfl)
      h0 b deg hb g.1 g.2 i (hx i g h)
    obtain ⟨r,hr⟩ := heven g.1
    rw [← bulkOddExp_parity, Int.odd_iff, Int.odd_iff]
    omega
  have hc (i) : x i * x u = x u * x i := by
    rw [familyTwistSeries_mul_comm bulk A hA _ _ _ _ (hpar' i) (hpar' u)]
    simp [hdu]
  let rk : (G × (J →₀ ℕ)) →+ ℤ := familyExponentRank rank
  have hk {g} (hg : g ∈ T.K) : g ∈ effMonomialCone C :=
    mem_effMonomialCone.mpr ((hTK g).mp hg)
  have hfin : TwistFinite rk E x v := by
    constructor
    · exact fun _ hg => familyExponentRank_nonneg hrank (hk hg)
    · intro g
      apply (hfib g.1).subset
      intro d h
      exact (congrArg Prod.fst (novikovSeries_coeff_ne_zero bulk A hA ex (fun _ => 1) d g h)).symm
    · intro i g h
      have hg : g ∈ T.K := by
        by_contra hn
        exact h ((x i).coeff_eq_zero _ (fun e => hn e.1))
      apply familyExponentRank_pos hrank (hk hg)
      rintro rfl
      exact hx i 0 h (by simp [h0])
    · intro g
      refine ⟨(Q.regular g.1 g.2).natDegree + 1,fun k hk i => ?_⟩
      rw [TwistSeries.ofFun_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
      simp
  have hl (p) : T.sgn (s,0) p = 1 := by
    rw [← T.sgn_zero_left p, familyTwist_sgn, familyTwist_sgn]; rfl
  have hr (p) : T.sgn p (s,0) = 1 := by
    rw [← T.sgn_zero_right p, familyTwist_sgn, familyTwist_sgn]; rfl
  have hg (p) (h : T.good p) : T.good (p + (s,0)) := by
    rw [familyTwist_good] at h ⊢
    simpa using h
  have hpos : 0 < rk (s,0) := familyExponentRank_pos hrank (hk hTKs)
    (fun h => hs0 (congrArg Prod.fst h))
  funext l m z
  rw [(hconv l m z).2, familyValue_def, hup,
    twistValue_string_ray hfin S u hc s hTKs hpos hl hr hg η hη
      (basisSolution_string Y b deg hb B cor hIn u hu hdu)]
  apply finsum_congr
  intro j
  dsimp only
  rw [hmid, familyValue_def]

end HodgeAtoms
