module

public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.quantum
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_tangent_first_chern_degree
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.quantum.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.support
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.star_weight
import HodgeAtoms.Nodes.change.descendant_bulk_coefficient.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.graded_sign.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_product_hodge_equivariance.quantum_product_constants_expansion

public section

open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped Classical

namespace HodgeAtoms

/-- The sum of an integer weight over the letters of a word of a monomial. -/
private theorem wordWeight_sum {J : Type*} (m : J →₀ ℕ) (f : J → ℤ) {word : List J}
    (hword : word ∈ m.toMultiset.toList.permutations) :
    (word.map f).sum = m.sum fun j n => (n : ℤ) * f j := by
  have hperm : List.Perm word m.toMultiset.toList :=
    List.mem_permutations.mp hword
  have h1 : (m.toMultiset.toList.map f).sum = (m.toMultiset.map f).sum := by
    rw [← Multiset.sum_coe, ← Multiset.map_coe, Multiset.coe_toList]
  have hswap : ∀ (s : Finset J) (g : J → Multiset J),
      ((∑ a ∈ s, g a).map f).sum = ∑ a ∈ s, ((g a).map f).sum := by
    intro s g
    induction s using Finset.induction with
    | empty => simp
    | insert a s has ih =>
      rw [Finset.sum_insert has, Multiset.map_add, Multiset.sum_add, ih, Finset.sum_insert has]
  rw [(hperm.map f).sum_eq, h1, Finsupp.toMultiset_apply, Finsupp.sum, hswap]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Multiset.map_nsmul]
  simp [Multiset.sum_nsmul, nsmul_eq_mul]

/-- The value at a class of the normalized bulk coefficient of a family of functionals which all
vanish at the class is zero. -/
private theorem descendantBulkCoefficient_apply_eq_zero {J : Type*} [LinearOrder J] {H : Type}
    [AddCommGroup H] [Module ℂ H] (odd : J → Bool) (m : J →₀ ℕ)
    (ev : List J → Module.Dual ℂ H) (x : H)
    (h : ∀ word ∈ m.toMultiset.toList.permutations.toFinset, ev word x = 0) :
    (descendantBulkCoefficient odd m ev) x = 0 := by
  unfold descendantBulkCoefficient
  dsimp only
  split_ifs with h'
  · rfl
  · rw [LinearMap.smul_apply, LinearMap.sum_apply, Finset.sum_eq_zero, smul_zero]
    intro word hword
    rw [LinearMap.smul_apply, h word hword, smul_zero]

/-- A graded sign takes a pure class to a pure class of the same degree. -/
private theorem gradedSign_of_exists {F : ℕ → Type} [∀ w, AddCommGroup (F w)] (P : ℕ → Prop)
    [DecidablePred P] (k : ℕ) (x : F k) : ∃ x' : F k, gradedSign P (DirectSum.of F k x) = DirectSum.of F k x' := by
  by_cases h : P k
  · exact ⟨-x, (gradedSign_of_pos P h x).trans (map_neg _ _).symm⟩
  · exact ⟨x, gradedSign_of_zero P h x⟩

variable (Y : SmoothProjectiveComplexVariety)
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom]
    [IsProper (Y.over.left ↘ Spec (.of Complex))]
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left)
      (Y.over.left ↘ Spec (.of Complex))]
    {N : ℕ} (b : Module.Basis (Fin N) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (deg : Fin N → ℕ)
    (hb : ∀ t, ∃ x : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (deg t)),
      b t = DirectSum.of
        (fun r : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
          (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) (deg t) x)
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hIn : OrdinaryFundamentalSolutionInputs Y B cor)
    (i t : Fin N) (d : effectiveNumericalCurveClasses Y.structureMap) (P : Fin N →₀ ℕ)

include hb hIn

/-- The correlator of two basis classes and a word of a bulk monomial vanishes at a pure class of
the wrong degree. -/
private theorem bulkProdOrd_word_eq_zero (Q : ℕ → Prop) [DecidablePred Q] (r : ℕ)
    (c : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r))
    (hr : (deg i : ℤ) + deg t + P.sum (fun j n => (n : ℤ) * ((deg j : ℤ) - 2)) + r ≠
      2 * TopologicalSpace.dim Y.over.left +
        2 * numericalTangentFirstChernDegree (k := Complex) (X := Y.over.left)
          (TopologicalSpace.dim Y.over.left) d)
    (word : List (Fin N)) (hword : word ∈ P.toMultiset.toList.permutations.toFinset) :
    cor d 0 (b i :: (gradedSign Q (b t) : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) ::
      word.map (⇑b)) (DirectSum.of (fun k : ℕ => ↥((TopCat.of
        (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k)) r c) =
      0 := by
  haveI : SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.structureMap :=
    inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom)
  have hlist : b i :: (gradedSign Q (b t) : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) ::
      word.map (⇑b) = List.ofFn (Fin.cons (b i) (Fin.cons
        (gradedSign Q (b t) : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
        fun j : Fin word.length => b word[(j : ℕ)]) :
          Fin (word.length + 1 + 1) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) := by
    rw [List.ofFn_succ, List.ofFn_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [List.ofFn_getElem_eq_map]
  rw [hlist]
  refine bulkCor_eq_zero_of_homogeneous_degree_ne Y B cor hIn d (word.length + 1 + 1)
    (Fin.cons (deg i) (Fin.cons (deg t) fun j : Fin word.length => deg word[(j : ℕ)]) :
      Fin (word.length + 1 + 1) → ℕ) _ ?_ _ r ⟨c, rfl⟩ ?_
  · refine Fin.cases ?_ (Fin.cases ?_ fun j => ?_)
    · exact hb i
    · obtain ⟨x, hx⟩ := hb t
      obtain ⟨x', hx'⟩ := gradedSign_of_exists (F := fun r : ℕ => ↥((TopCat.of
        (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r))
        Q (deg t) x
      exact ⟨x', by rw [Fin.cons_succ, Fin.cons_zero, hx]; exact hx'⟩
    · exact hb _
  · have hsum : (∑ a, (Fin.cons (deg i) (Fin.cons (deg t)
        fun j : Fin word.length => deg word[(j : ℕ)]) : Fin (word.length + 1 + 1) → ℕ) a) =
        deg i + (deg t + ∑ j : Fin word.length, deg word[(j : ℕ)]) := by
      rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
    have hw := wordWeight_sum P (fun j => (deg j : ℤ) - 2) (List.mem_toFinset.mp hword)
    rw [← Fin.sum_univ_fun_getElem, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at hw
    rw [hsum]
    intro h
    apply hr
    rw [← hw]
    push_cast at h ⊢
    linarith

/-- The ordinary quantum product coefficient of two basis classes is pure of the degree given by
the virtual dimension. -/
theorem bulkProdOrd_component_eq_zero (k : ℕ)
    (hk : (k : ℤ) + 2 * numericalTangentFirstChernDegree (k := Complex) (X := Y.over.left)
        (TopologicalSpace.dim Y.over.left) d ≠
      deg i + deg t + P.sum (fun j n => (n : ℤ) * ((deg j : ℤ) - 2))) :
    (bulkProdOrd Y b (fun k => decide (deg k % 2 = 1)) B cor
      (b i) (decide (deg i % 2 = 1)) (b t) d P) k = 0 := by
  haveI : SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.structureMap :=
    inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom)
  have hpair : ∀ (r : ℕ) (c : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)), k + r = 2 * TopologicalSpace.dim Y.over.left →
      B (bulkProdOrd Y b (fun k => decide (deg k % 2 = 1)) B cor
        (b i) (decide (deg i % 2 = 1)) (b t) d P) (DirectSum.of (fun k : ℕ => ↥((TopCat.of
        (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k)) r c) =
        0 := by
    intro r c hkr
    rw [bulkProdOrd_def, map_zsmul, LinearEquiv.apply_symm_apply, LinearMap.smul_apply,
      descendantBulkCoefficient_apply_eq_zero, smul_zero]
    refine bulkProdOrd_word_eq_zero Y b deg hb B cor hIn i t d P _ r c fun h => hk ?_
    have hkr' : (k : ℤ) + r = 2 * TopologicalSpace.dim Y.over.left := by exact_mod_cast hkr
    linarith
  generalize bulkProdOrd Y b (fun k => decide (deg k % 2 = 1)) B cor
      (b i) (decide (deg i % 2 = 1)) (b t) d P = x at hpair
  have hzero : B (DirectSum.of (fun k : ℕ => ↥((TopCat.of
        (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) k)) k
        (x k)) = 0 := by
    refine LinearMap.ext fun y => ?_
    rw [LinearMap.zero_apply]
    refine DirectSum.induction_on y (map_zero _) (fun r c => ?_)
      (fun y₁ y₂ h₁ h₂ => by rw [map_add, h₁, h₂, add_zero])
    by_cases hkr : k + r = 2 * TopologicalSpace.dim Y.over.left
    · refine Eq.trans ?_ (hpair r c hkr)
      conv_rhs => rw [← DirectSum.sum_support_of x]
      rw [map_sum, LinearMap.sum_apply, Finset.sum_eq_single k]
      · intro j _ hj
        exact bulkPairing_eq_zero_of_degree_ne Y B cor hIn j r (x j) c (by omega)
      · intro hkx
        rw [DFinsupp.notMem_support_iff.mp hkx, map_zero, map_zero, LinearMap.zero_apply]
    · exact bulkPairing_eq_zero_of_degree_ne Y B cor hIn k r (x k) c hkr
  have h1 := B.injective (hzero.trans (map_zero B).symm)
  have h2 := congrFun (congrArg DFunLike.coe h1) k
  rwa [DirectSum.of_eq_same, DirectSum.zero_apply] at h2

/-- Degree formula for a nonzero basis coefficient of the ordinary quantum product
coefficient. -/
theorem bulkProdOrd_weight (o : Fin N)
    (hrep : (b.repr (bulkProdOrd Y b (fun k => decide (deg k % 2 = 1)) B cor
      (b i) (decide (deg i % 2 = 1)) (b t) d P)) o ≠ 0) :
    (deg o : ℤ) + 2 * numericalTangentFirstChernDegree (k := Complex) (X := Y.over.left)
        (TopologicalSpace.dim Y.over.left) d =
      deg i + deg t + P.sum (fun j n => (n : ℤ) * ((deg j : ℤ) - 2)) := by
  by_contra hne
  exact bulkRepr_ne_zero_component_ne_zero Y b deg hb _ o hrep
    (bulkProdOrd_component_eq_zero Y b deg hb B cor hIn i t d P (deg o) hne)

end HodgeAtoms
