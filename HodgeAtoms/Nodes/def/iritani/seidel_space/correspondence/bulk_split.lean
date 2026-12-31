module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.correspondence.api
public import HodgeAtoms.Nodes.change.effective_curve_antidiagonal
public import Mathlib.Data.Set.Finite.Basic

public noncomputable section

namespace HodgeAtoms

set_option quotPrecheck false

local notation "Index" => {a : ℕ // 0 < a}
local notation "EvenIdx[" d "]" => {a : {n : ℕ // 0 < n} // Even (d a)}
local notation "OddIdx[" d "]" => {a : {n : ℕ // 0 < n} // Odd (d a)}
local notation "BulkMonomial[" degree "]" =>
  (({a : Index // Even (degree a)} →₀ ℕ) × Finset {a : Index // Odd (degree a)})

/-- Evaluating `bulkIndexExponent m` at an even-degree bulk index recovers its even exponent. -/
theorem bulkIndexExponent_apply_even (degree : Index → ℕ) (m : BulkMonomial[degree])
    (a : EvenIdx[degree]) :
    bulkIndexExponent (d := degree) m a.1 = m.1 a := by
  classical
  rw [bulkIndexExponent_eq, Finsupp.add_apply,
    Finsupp.mapDomain_apply_of_injective Subtype.val_injective]
  have hodd0 : (∑ x ∈ m.2, Finsupp.single x.1 (1 : ℕ)) a.1 = 0 := by
    rw [Finsupp.finsetSum_apply]
    refine Finset.sum_eq_zero fun x _ => ?_
    refine Finsupp.single_eq_of_ne fun h => ?_
    have hodd : Odd (degree a.1) := h ▸ x.2
    exact (Nat.not_odd_iff_even.mpr a.2) hodd
  rw [hodd0, add_zero]

/-- Evaluating `bulkIndexExponent m` at an odd-degree bulk index gives `1` if the index lies in
the odd support and `0` otherwise. -/
theorem bulkIndexExponent_apply_odd (degree : Index → ℕ) (m : BulkMonomial[degree])
    (a : OddIdx[degree]) :
    bulkIndexExponent (d := degree) m a.1 = if a ∈ m.2 then 1 else 0 := by
  classical
  rw [bulkIndexExponent_eq, Finsupp.add_apply, Finsupp.mapDomain_apply]
  have heven0 : (m.1.sum fun x n => Finsupp.single x.1 n a.1) = 0 := by
    rw [Finsupp.sum]
    refine Finset.sum_eq_zero fun x _ => ?_
    refine Finsupp.single_eq_of_ne fun h => ?_
    have hev : Even (degree a.1) := h ▸ x.2
    exact (Nat.not_odd_iff_even.mpr hev) a.2
  rw [heven0, zero_add, Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply, Subtype.val_inj, Finset.sum_ite_eq']

/-- The bulk exponent map is injective: even exponents are read off from even indices and odd
support is read off from the odd indices where the exponent is `1`. -/
theorem bulkIndexExponent_injective (degree : Index → ℕ) :
    Function.Injective (bulkIndexExponent (d := degree)) := by
  intro m m' h
  have he : m.1 = m'.1 := by
    ext a
    rw [← bulkIndexExponent_apply_even degree m a,
      ← bulkIndexExponent_apply_even degree m' a]
    exact congrArg (fun f : Index →₀ ℕ => f a.1) h
  have ho : m.2 = m'.2 := by
    ext a
    have ha := congrArg (fun f : Index →₀ ℕ => f a.1) h
    rw [bulkIndexExponent_apply_odd degree m a,
      bulkIndexExponent_apply_odd degree m' a] at ha
    by_cases h1 : a ∈ m.2 <;> by_cases h2 : a ∈ m'.2 <;> simp [h1, h2] at ha ⊢
  exact Prod.ext he ho

/-- The split set of a bulk multi-index is finite: it is contained in the preimage of the
finsupp antidiagonal of the total exponent under the injective pair of exponent maps. -/
theorem seidelBulkSplit_finite (degree : Index → ℕ) (b : BulkMonomial[degree]) :
    Set.Finite {p : BulkMonomial[degree] × BulkMonomial[degree] |
      bulkIndexExponent (d := degree) p.1 + bulkIndexExponent (d := degree) p.2 =
        bulkIndexExponent (d := degree) b} := by
  classical
  have hinj : Function.Injective
      (fun p : BulkMonomial[degree] × BulkMonomial[degree] =>
        (bulkIndexExponent (d := degree) p.1, bulkIndexExponent (d := degree) p.2)) := by
    intro p p' h
    have h1 : p.1 = p'.1 := bulkIndexExponent_injective degree (congrArg Prod.fst h)
    have h2 : p.2 = p'.2 := bulkIndexExponent_injective degree (congrArg Prod.snd h)
    exact Prod.ext h1 h2
  have hfin : Set.Finite
      (Finset.antidiagonal (bulkIndexExponent (d := degree) b) : Set ((Index →₀ ℕ) × (Index →₀ ℕ))) :=
    (Finset.antidiagonal (bulkIndexExponent (d := degree) b)).finite_toSet
  refine Set.Finite.subset (Set.Finite.preimage hinj.injOn hfin) ?_
  rintro p hp
  show (bulkIndexExponent (d := degree) p.1, bulkIndexExponent (d := degree) p.2) ∈
    (↑(Finset.antidiagonal (bulkIndexExponent (d := degree) b)) : Set ((Index →₀ ℕ) × (Index →₀ ℕ)))
  rw [Finset.mem_coe, Finset.mem_antidiagonal]
  exact hp

end HodgeAtoms
