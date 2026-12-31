module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value
public import TauCeti.RingTheory.SuperMvPowerSeries.Basic
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.raw_term.api
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.solution_degree
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.support
import Mathlib.Tactic.Ring

public section
open AlgebraicGeometry TauCeti
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical DirectSum
namespace HodgeAtoms

/-- The virtual dimension formula forces the parity of every component
of the solution at a homogeneous constant input. -/
theorem ordinaryFourierSolutionValue_column_parity
    (Y : SmoothProjectiveComplexVariety)
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.structureMap]
    [IsProper (Y.over.left ↘ Spec (.of Complex))]
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left)
      (Y.over.left ↘ Spec (.of Complex))]
    {L J : Type} [AddCommMonoid L] [LinearOrder J]
    (θ : J → ℤ) (p : J → ZMod 2)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → L)
    (ch : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    (τ : L → (J →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (hτ : ∀ l m n, (τ l m) n ≠ 0 → (oddDegree p m : ZMod 2) = n)
    {N : ℕ} (b : Module.Basis (Fin N) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (deg : Fin N → ℕ) (hb : ∀ a, ∃ c, b a = DirectSum.of _ (deg a) c)
    (x : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (j : ℕ) (hx : ∃ c, x = DirectSum.of _ j c)
    (out : L → (J →₀ ℕ) → ℤ → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (ho : OrdinaryFourierSolutionValue Y θ exponent ch τ
      (fun l m => if l = 0 ∧ m = 0 then Polynomial.C x else 0) out)
    (l : L) (m : J →₀ ℕ) (z : ℤ) (n : ℕ) (hne : out l m z n ≠ 0) :
    (oddDegree p m : ZMod 2) = n + (j : ZMod 2) := by
  have htwo : (2 : ZMod 2) = 0 := by decide
  have hneg : ∀ a : ZMod 2, -a = a := by decide
  have hweights (fs : List (Fin N × (L × (J →₀ ℕ))))
      (hfs : ∀ y ∈ fs, b.repr (τ y.2.1 y.2.2) y.1 ≠ 0) :
      ((((fs.map Prod.fst : List (Fin N)) : Multiset (Fin N)).toFinsupp.sum
        fun i r => (r : ℤ) * (2 - (deg i : ℤ)) : ℤ) : ZMod 2) =
        (oddDegree p (fs.map fun y => y.2.2).sum : ZMod 2) := by
    induction fs with
    | nil => simp
    | cons y ys ih =>
      have hy := hτ _ _ _ (bulkRepr_ne_zero_component_ne_zero Y b deg hb _ y.1 (hfs y (by simp)))
      have ht := ih (fun t h => hfs t (List.mem_cons_of_mem _ h))
      have hcons : ((y.1 :: ys.map Prod.fst : List (Fin N)) : Multiset (Fin N)).toFinsupp =
          Finsupp.single y.1 1 + ((ys.map Prod.fst : List (Fin N)) : Multiset (Fin N)).toFinsupp := by
        rw [show ((y.1 :: ys.map Prod.fst : List (Fin N)) : Multiset (Fin N)) =
          {y.1} + (ys.map Prod.fst : Multiset (Fin N)) by rw [Multiset.singleton_add]; rfl,
          map_add, Multiset.toFinsupp_singleton]
      rw [List.map_cons, hcons, Finsupp.sum_add_index' (fun _ => by simp)
        (fun _ _ _ => by push_cast; ring), Finsupp.sum_single_index (by simp), Int.cast_add, ht,
        List.map_cons, List.sum_cons, map_add, Nat.cast_add, hy]
      simp only [Nat.cast_one, one_mul, Int.cast_sub, Int.cast_ofNat, htwo, zero_sub,
        Int.cast_natCast, hneg]
  obtain ⟨B, cor, hin, hall⟩ :=
    (ordinaryFourierSolutionValue_def_rawTerm Y θ exponent ch τ _ out).mp ho
  rw [(hall N b deg hb l m z).2] at hne
  let term := ordinaryFourierSolutionRawTerm θ exponent ch b deg B cor τ
    (fun l m => if l = 0 ∧ m = 0 then Polynomial.C x else 0) l m z
  have hex : ∃ t, term t n ≠ 0 := by
    by_contra! h
    apply hne
    refine finsum_induction (fun y : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ =>
      y n = 0) (DirectSum.zero_apply _) ?_ h
    intro a b ha hb
    rw [DFinsupp.add_apply, ha, hb, zero_add]
  obtain ⟨⟨d, k, a, ⟨u,v⟩, fs⟩, hterm⟩ := hex
  unfold term at hterm
  rw [ordinaryFourierSolutionRawTerm_def] at hterm
  dsimp only at hterm
  split at hterm
  · exact (hterm (DirectSum.zero_apply _)).elim
  rename_i hguard
  push Not at hguard
  have hv : u = 0 ∧ v = 0 := by
    by_contra h
    exact hterm (by simp [h])
  obtain ⟨rfl,rfl⟩ := hv
  have hk : k = 0 := by
    by_contra h
    exact hterm (by simp [Polynomial.coeff_C, h])
  subst k
  have ha : b.repr x a ≠ 0 := by
    intro hz
    exact hterm (by simp [hz])
  have hj : deg a = j := by
    by_contra hj
    have hne' := bulkRepr_ne_zero_component_ne_zero Y b deg hb x a ha
    obtain ⟨c,hc⟩ := hx
    rw [hc, DirectSum.of_eq_of_ne _ _ _ hj] at hne'
    exact hne' rfl
  have hfs : ∀ y ∈ fs, b.repr (τ y.2.1 y.2.2) y.1 ≠ 0 := by
    intro y hy h
    have hprod : (fs.map fun t => b.repr (τ t.2.1 t.2.2) t.1).prod = 0 :=
      List.prod_eq_zero (List.mem_map.mpr ⟨y, hy, h⟩)
    exact hterm (by rw [hprod, mul_zero, mul_zero, zero_smul, DirectSum.zero_apply])
  let P := ((fs.map Prod.fst : List (Fin N)) : Multiset (Fin N)).toFinsupp
  have hsol : (basisSolution Y B cor b deg a (d,P) ((0 : ℤ) - z).toNat) n ≠ 0 := by
    intro h
    apply hterm
    rw [basisSolution_def] at h
    change (_ • genusZeroFundamentalSolution B b (fun t => decide (deg t % 2 = 1)) cor (b a)
      (decide (deg a % 2 = 1)) d P ((0 : ℤ) - z).toNat) n = 0
    rw [DFinsupp.smul_apply, h, smul_zero]
  have hw := mem_integerDegreePart.mp
    (basisSolution_mem Y B cor hin b deg hb a d P ((0 : ℤ) - z).toNat) n hsol
  have hm : (fs.map fun y => y.2.2).sum = m := by
    simpa only [List.map_cons, List.sum_cons, zero_add, List.map_map, Function.comp_def] using
      hguard.2.1
  have hP := hweights fs hfs
  rw [hm] at hP
  have hcast := congrArg (Int.cast : ℤ → ZMod 2) hw
  simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast,
    htwo, zero_mul, add_zero, sub_zero, hj, P, hP] at hcast
  rw [sub_eq_add_neg, hneg] at hcast
  rw [hcast, add_right_comm, ← two_mul, htwo, zero_mul, zero_add]
end HodgeAtoms
