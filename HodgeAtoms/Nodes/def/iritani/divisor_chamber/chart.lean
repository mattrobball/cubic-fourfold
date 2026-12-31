module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.fourier_chart_factors
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_convergent_value
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_tangent_first_chern_degree
import HodgeAtoms.Nodes.«def».iritani.divisor_chamber.channel
import HodgeAtoms.Nodes.«def».iritani.divisor_chamber.unmark
import HodgeAtoms.Nodes.«def».iritani.divisor_chamber.recover_support
import HodgeAtoms.Nodes.«def».iritani.divisor_chamber.line_rank
import Mathlib.Tactic.Linarith

public section
open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical
namespace HodgeAtoms
variable (Y : SmoothProjectiveComplexVariety)
local notation "HC" => OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ

/-- A homogeneous substituted solution supported on a divisor chamber
determines normalized factors there before restoring the string exponential. -/
theorem lineSubstitution_chart
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom]
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.structureMap]
    [IsProper (Y.over.left ↘ Spec (.of Complex))]
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left)
      (Y.over.left ↘ Spec (.of Complex))]
    {L J D : Type} [AddCommGroup L] [LinearOrder J] (θ : J → ℤ)
    (Eff : AddSubmonoid L) (rk : L →+ ℤ)
    (hrk : ∀ l ∈ Eff, l ≠ 0 → 0 < rk l) (hf : ∀ n : ℤ, {l ∈ Eff | rk l ≤ n}.Finite)
    (deg : L →+ ℤ) (heven : ∀ l, Even (deg l))
    (C : AddSubmonoid L) (s : L) (hs : deg s = 2)
    (t : L →+ ℤ) (ht : t s = 1) (hflat : ∀ l ∈ Eff, t l = 0)
    (ex : effectiveNumericalCurveClasses Y.structureMap → L × ℤ)
    (he : ∀ d, (ex d).1 ∈ Eff) (he0 : ex 0 = 0) (hne : ∀ d, d ≠ 0 → (ex d).1 ≠ 0)
    (hfinite : ∀ x, {d | ex d = x}.Finite)
    (hC : ∀ d, (ex d).1 - (ex d).2 • s ∈ C)
    (hc1 : ∀ d, deg (ex d).1 - 2 * (ex d).2 = 2 * numericalTangentFirstChernDegree
      (k := Complex) (X := Y.over.left) (TopologicalSpace.dim Y.over.left) d)
    (B : ℤ) (hB : 2 ≤ B) (hb : ∀ d, deg (ex d).1 - 2 * (ex d).2 ≤ B * rk (ex d).1)
    (a : J) (ha : θ a ≤ B)
    (coord : D → L) (hi : Function.Injective coord) (hc : ∀ d, coord d ∈ Eff)
    (hfib : ∀ l, {d | coord d = l}.Finite)
    (τ : L × ℤ → (J →₀ ℕ) → HC) (v : L × ℤ → (J →₀ ℕ) → Polynomial HC)
    (hτ : ∀ k : ℤ, k ≤ 0 → τ (0,k) 0 = 0)
    (hv : ∀ k : ℤ, k ≤ 0 → v (0,k) 0 = if k = 0 then 1 else 0)
    (hsupp : ∀ x m, x.1 ∉ Eff ∨ (∃ j, Odd (θ j) ∧ 1 < m j) → τ x m = 0 ∧ v x m = 0)
    (hτdeg : ∀ x m (n : ℕ), (τ x m) n ≠ 0 →
      (n : ℤ) + (deg x.1 - 2 * x.2) + m.sum (fun j k => (k : ℤ) * θ j) = 2)
    (hvdeg : ∀ x m (k n : ℕ), ((v x m).coeff k) n ≠ 0 →
      (n : ℤ) + 2 * (k : ℤ) + (deg x.1 - 2 * x.2) + m.sum (fun j k => (k : ℤ) * θ j) = 0)
    (out : L → (J →₀ ℕ) → ℤ → HC)
    (hoff : ∀ l, (¬∃ u : D × ℤ, coord u.1 + u.2 • s = l) → ∀ m z, out l m z = 0)
    (ho : ∀ l, l ∉ C → ∀ m z, out l m z = 0)
    (h : OrdinaryFourierSolutionConvergentValue Y θ ex τ v (fun x m z =>
      ∑ d ∈ (hfib x.1).toFinset, out (coord d + (-x.2) • s) m z)) :
    ∃ Q : FourierChartFactors (ComplexPoint Y.over) L J C deg θ,
      Q.primary 0 0 = 0 ∧ Q.regular 0 0 = 1 ∧ Q.primary s 0 = 0 ∧
      OrdinaryFourierSolutionValue Y θ (fun d => (ex d).1 - (ex d).2 • s)
        (fun _ => 1) Q.primary Q.regular out := by
  let wt : (L × ℤ) × (J →₀ ℕ) →+ ℤ :=
    { toFun := fun x => deg x.1.1 - 2 * x.1.2 + x.2.sum fun j k => (k : ℤ) * θ j
      map_zero' := by simp
      map_add' := by
        intro x y
        simp only [Prod.fst_add, Prod.snd_add, map_add]
        rw [Finsupp.sum_add_index' (by intros; simp) (by intros; simp [add_mul])]
        omega }
  have hw (x : L × ℤ) (m : J →₀ ℕ) :
      wt (x,m) = deg x.1 - 2 * x.2 + m.sum fun j k => (k : ℤ) * θ j := rfl
  obtain ⟨A,r,hA,hr,hAf⟩ := exists_lineSubstitutionCone Eff rk hrk hf wt (by
    intro l m i j hij
    simp only [hw] at hij
    omega) B
  have hex (d) : (ex d, (0 : J →₀ ℕ)) ∈ A := by
    rw [hA,hw]
    exact ⟨he d, by simpa using hb d⟩
  have h0 : τ 0 0 = 0 := hτ 0 le_rfl
  have h1 : v 0 0 = 1 := (hv 0 le_rfl).trans (ite_eq_left rfl)
  have hsol := ordinaryFourierSolutionValue_of_convergent_zero Y θ ex τ v _ h0 h
  have hsA : ∀ x m, (x,m) ∉ A ∨ (∃ j, Odd (θ j) ∧ 1 < m j) → τ x m = 0 ∧ v x m = 0 := by
    rintro ⟨l,i⟩ m (hn | hm)
    · by_cases hl : l ∈ Eff
      · have hn' : B * (rk l + (m.degree : ℤ)) < wt ((l,i),m) :=
          lt_of_not_ge fun hle => hn ((hA _).mpr ⟨hl,hle⟩)
        rw [hw] at hn'
        by_cases hz : (l,m) = 0
        · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show (l,m) = (0,0) from hz)
          simp only [map_zero, Nat.cast_zero, zero_add, mul_zero, Finsupp.sum_zero_index] at hn'
          exact ⟨hτ i (by omega), (hv i (by omega)).trans (ite_eq_right (by omega))⟩
        have hp := familyExponentRank_pos (rk := rk) hrk (mem_effMonomialCone.mpr hl) hz
        rw [familyExponentRank_apply] at hp
        change 0 < rk l + (m.degree : ℤ) at hp
        have hle := mul_le_mul_of_nonneg_left (show 1 ≤ rk l + (m.degree : ℤ) by omega)
          (show 0 ≤ B by omega)
        constructor
        · refine DFinsupp.ext fun n => ?_
          change (τ (l,i) m) n = 0
          by_contra hne'
          have := hτdeg (l,i) m n hne'
          omega
        · refine Polynomial.ext fun k => DFinsupp.ext fun n => ?_
          rw [Polynomial.coeff_zero]
          change ((v (l,i) m).coeff k) n = 0
          by_contra hne'
          have := hvdeg (l,i) m k n hne'
          omega
      · exact hsupp _ _ (.inl hl)
    · exact hsupp _ _ (.inr hm)
  let drop : L × ℤ →+ L :=
    { toFun := fun x => x.1 - x.2 • s
      map_zero' := by simp
      map_add' := by intros; simp only [Prod.fst_add, Prod.snd_add, add_smul]; abel }
  have hpar (x m) (n : ℕ) (hn : (τ x m) n ≠ 0) :
      Odd n ↔ Odd (m.sum fun j k => (k : ℤ) * θ j) := by
    have heq := hτdeg x m n hn
    obtain ⟨p,hp⟩ := heven x.1
    rw [← Int.odd_natCast]
    simp only [Odd]
    constructor
    · rintro ⟨u,hu⟩
      exact ⟨x.2 - p - u, by omega⟩
    · rintro ⟨u,hu⟩
      exact ⟨x.2 - p - u, by omega⟩
  have hsmall := ordinaryFourierSolutionValue_support_of_output Y θ ex (fun _ => 1) A hAf wt r
    hr he0 rfl hex (fun d hd h0' => hne d hd (congrArg Prod.fst h0')) hfinite
    (fun d => by rw [hw]; simpa using hc1 d) a (by
      rw [hA,hw]
      exact ⟨Eff.zero_mem, by simpa [Finsupp.sum_single_index] using ha⟩)
    (C.comap drop) hC τ v _ h0 h1 hsA hpar (by
      intro x m z hx
      refine Finset.sum_eq_zero fun d hd => ?_
      have hed : coord d = x.1 := (hfib _).mem_toFinset.mp hd
      rw [hed, neg_smul, ← sub_eq_add_neg]
      exact ho _ hx _ _) hsol
  let lift := fun l => (l - t l • s, -t l)
  have hd (l) : deg (lift l).1 - 2 * (lift l).2 = deg l := by
    simp [lift, map_zsmul, hs]
    <;> omega
  let Q : FourierChartFactors (ComplexPoint Y.over) L J C deg θ :=
    { primary := fun l => τ (lift l)
      regular := fun l => v (lift l)
      support := by
        rintro l m (hl | hm)
        · apply hsmall
          change drop (lift l) ∉ C
          simpa [drop,lift,neg_smul] using hl
        · exact hsupp _ _ (.inr hm)
      primary_degree := fun l m n hn => by simpa only [hd] using hτdeg (lift l) m n hn
      regular_degree := fun l m k n hn => by simpa only [hd] using hvdeg (lift l) m k n hn }
  have hl0 : lift 0 = 0 := by simp [lift]
  have hls : lift s = (0,-1) := by simp [lift,ht]
  refine ⟨Q, by simpa only [Q,hl0] using h0, by simpa only [Q,hl0] using h1,
    by simpa only [Q,hls] using hτ (-1) (by decide), ?_⟩
  exact ordinaryFourierSolutionValue_channel Y θ s t ht (fun d => (ex d).1) (fun d => (ex d).2)
    (fun d => hflat _ (he d)) coord hi (fun d => hflat _ (hc d)) hfib τ v
    (fun x m hx => hsupp x m (.inl fun he' => hx (hflat _ he'))) out hoff hsol

end HodgeAtoms
