module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.quantum
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.quantum.api
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs.cor_swap
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs.cor_complex
public import HodgeAtoms.Nodes.change.descendant_bulk_coefficient
import HodgeAtoms.Nodes.change.descendant_bulk_coefficient.api
import HodgeAtoms.Nodes.change.descendant_bulk_coefficient.sorted
import HodgeAtoms.Nodes.change.descendant_bulk_coefficient.words.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.complex_descendant_correlator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.actual_genus_zero_givental_cone.complex_descendant_correlator.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.numerical_primary_correlator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.quantum_product.numerical_primary_correlator.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.descendant_correlators.perm
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.reduced_structure_constants.bulk_correlator_coefficient_divisor.divisor_equation_numerical
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.reduced_structure_constants.bulk_correlator_coefficient_divisor.even_to_snoc
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.ample
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.admissible_parameter_pullback.product_coefficients.word_series
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open scoped Classical DirectSum BigOperators

namespace HodgeAtoms

/-- `gradedSign` commutes with complex scalar multiplication. -/
theorem gradedSign_smul {W : Type*} [DecidableEq W] {F : W → Type*}
    [∀ w, AddCommGroup (F w)] [∀ w, Module ℂ (F w)]
    (P : W → Prop) [DecidablePred P] (c : ℂ) (x : DirectSum W F) :
    gradedSign P (c • x) = c • gradedSign P x := by
  classical
  induction x using DirectSum.induction_on with
  | zero => simp
  | of w u =>
      rw [← DirectSum.of_smul]
      unfold gradedSign
      rw [DirectSum.map_of, DirectSum.map_of, ← DirectSum.of_smul]
      congr 1
      by_cases h : P w <;> simp [h]
  | add x y hx hy => simp only [smul_add, map_add, hx, hy]

/-- Adding a monomial supported on degree-two classes does not change the odd degree
for the parity labelling by degree. -/
theorem oddDegree_add_of_degreeTwo {N : ℕ} (deg : Fin N → ℕ) (P Q : Fin N →₀ ℕ)
    (hQ : ∀ k, Q k ≠ 0 → deg k = 2) :
    let odd : Fin N → Bool := fun k => decide (deg k % 2 = 1)
    TauCeti.oddDegree (fun t => if odd t = true then (1 : ZMod 2) else 0) (P + Q) =
      TauCeti.oddDegree (fun t => if odd t = true then (1 : ZMod 2) else 0) P := by
  classical
  intro odd
  have hQodd : TauCeti.oddDegree (fun t => if odd t = true then (1 : ZMod 2) else 0) Q = 0 := by
    rw [oddDegree_eq_countP odd Q, List.countP_eq_zero]
    intro a ha
    have hmem : a ∈ Q.toMultiset := Multiset.mem_toList.mp ha
    have hne : Q a ≠ 0 :=
      Finsupp.mem_support_iff.mp ((Finsupp.mem_toMultiset Q a).mp hmem)
    have hdeg2 := hQ a hne
    simp [odd, hdeg2]
  rw [map_add, hQodd, add_zero]

/-- The numerical pairing of the degree-two component of a basis class with a curve class. -/
noncomputable def degreeTwoPairing
    (Y : SmoothProjectiveComplexVariety)
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom]
    {N : ℕ}
    (b : Module.Basis (Fin N) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (d : effectiveNumericalCurveClasses Y.structureMap) (k : Fin N) : ℂ := by
  classical
  haveI : IsLocallyNoetherian Y.over.left := inferInstanceAs (IsLocallyNoetherian Y.scheme)
  haveI : LocallyOfFiniteType (Y.over.left ↘ Spec (CommRingCat.of ℂ)) :=
    inferInstanceAs (LocallyOfFiniteType Y.structureMap)
  haveI : SecondCountableTopology (ComplexPoint Y.over) :=
    ComplexPoint.secondCountableTopology Y.over
  exact ((numericalPairing Y.over (TopologicalSpace.dim Y.over.left)).2.choose
    (DirectSum.component ℂ ℕ (fun r : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) 2 (b k)) d.1)

/-- The complex descendant correlator with all cotangent powers zero is the numerical
primary correlator. -/
theorem complexDescendantCorrelator_zero_eq_numericalPrimaryCorrelator
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (d : effectiveNumericalCurveClasses Y.structureMap) :
    complexDescendantCorrelator Y n (fun _ => 0) d =
      numericalPrimaryCorrelator Y n d := by
  classical
  let change := DirectSum.map (rationalToComplexCohomology (TopCat.of (ComplexPoint Y.over)))
  have hnum : ∀ x : Fin n → OrdinaryCohomologyRing (ComplexPoint Y.over) ℚ,
      numericalPrimaryCorrelator Y n d (change ∘ x) =
        ((descendantCorrelators Y n (fun _ => 0)).2 d x : ℂ) := by
    intro x
    simp only [numericalPrimaryCorrelator, change, sum_apply]
    rw [descendantCorrelators_snd_apply]
    push_cast
    refine Finset.sum_congr rfl fun β _ => ?_
    exact (descendantCorrelators_one_cast_eq_primaryCorrelator Y n β x).symm
  refine (existsUnique_complexDescendantCorrelator Y n (fun _ => 0) d).unique ?_ ?_
  · intro x
    exact complexDescendantCorrelator_rational Y n (fun _ => 0) d x
  · intro x
    exact hnum x

/-- A correlator with cotangent power zero is the numerical primary correlator on the
tuple of the list and its final test class. -/
theorem cor_zero_eq_numericalPrimaryCorrelator
    (Y : SmoothProjectiveComplexVariety)
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hIn : OrdinaryFundamentalSolutionInputs Y B cor)
    (d : effectiveNumericalCurveClasses Y.structureMap)
    (xs : List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (y : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) :
    cor d 0 xs y =
      numericalPrimaryCorrelator Y (xs.length + 1) d
        (Fin.snoc (fun i : Fin xs.length => xs.get i) y) := by
  classical
  let n := xs.length
  have hof : List.ofFn (fun i : Fin n => xs.get i) = xs := List.ofFn_get xs
  have hpow : (Fin.snoc (fun _ : Fin n => (0 : ℕ)) 0 : Fin (n + 1) → ℕ) =
      fun _ => 0 := by
    funext i
    refine Fin.lastCases ?_ ?_ i <;> simp [Fin.snoc_last, Fin.snoc_castSucc]
  have h1 : cor d 0 xs y =
      complexDescendantCorrelator Y (n + 1) (fun _ => 0) d
        (Fin.snoc (fun i : Fin n => xs.get i) y) := by
    conv_lhs => rw [← hof]
    rw [ordinaryCorrelator_eq_complexDescendantCorrelator Y B cor hIn d 0 n
      (fun i : Fin n => xs.get i) y, hpow]
  rw [h1, complexDescendantCorrelator_zero_eq_numericalPrimaryCorrelator]

end HodgeAtoms
namespace HodgeAtoms

/-- The primary divisor equation for the ordinary correlator: deleting a degree-two basis
class at the head of a list of basis classes multiplies by its numerical pairing. -/
theorem ordinaryCor_divisor_basis_degree_two
    (Y : SmoothProjectiveComplexVariety)
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom]
    {N : ℕ}
    (b : Module.Basis (Fin N) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (deg : Fin N → ℕ)
    (hb : ∀ t, ∃ x : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (deg t)),
      b t = DirectSum.of _ (deg t) x)
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hIn : OrdinaryFundamentalSolutionInputs Y B cor)
    (d : effectiveNumericalCurveClasses Y.structureMap)
    (k : Fin N) (hk : deg k = 2) (l : List (Fin N)) (hl : 2 ≤ l.length) :
    cor d 0 ((k :: l).map (⇑b)) =
      degreeTwoPairing Y b d k • cor d 0 (l.map (⇑b)) := by
  classical
  choose γ hγ using hb
  let m := l.length
  have hm : 2 ≤ m := hl
  obtain ⟨ω⟩ := smoothProjectiveComplexVariety_exists_ample Y
  let A := ω.lineBundle ⟨0, ω.count_pos⟩
  have hA : IsAmple Y.scheme A := ω.lineBundle_ample ⟨0, ω.count_pos⟩
  haveI : IsLocallyNoetherian Y.over.left := inferInstanceAs (IsLocallyNoetherian Y.scheme)
  haveI : LocallyOfFiniteType (Y.over.left ↘ Spec (CommRingCat.of ℂ)) :=
    inferInstanceAs (LocallyOfFiniteType Y.structureMap)
  haveI : SecondCountableTopology (ComplexPoint Y.over) :=
    ComplexPoint.secondCountableTopology Y.over
  apply b.ext
  intro t
  simp only [LinearMap.smul_apply, smul_eq_mul]
  let δ : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2) :=
    cast (congrArg (fun r : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) hk) (γ k)
  have hofcast : ∀ {a b' : ℕ} (h : a = b')
      (x : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) a)),
      DirectSum.of (fun r : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) b' (cast (congrArg (fun r : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) h) x) =
        DirectSum.of (fun r : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) a x := by
    intro a b' h x
    subst h
    rfl
  have hbk : b k = DirectSum.of (fun r : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) 2 δ := by
    rw [hγ k]
    exact (hofcast hk (γ k)).symm
  have hcomp : DirectSum.component ℂ ℕ (fun r : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) 2 (b k) = δ := by
    rw [hbk]
    change DirectSum.component ℂ ℕ (fun r : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) 2 (DirectSum.lof ℂ ℕ (fun r : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) 2 δ) = δ
    rw [DirectSum.component.lof_self]
  have hpair_eq : degreeTwoPairing Y b d k =
      ((numericalPairing Y.over (TopologicalSpace.dim Y.over.left)).2.choose δ d.1) := by
    unfold degreeTwoPairing
    rw [hcomp]
  let listGet : Fin (m + 1) → Fin N := fun i =>
    (k :: l).get ⟨i.val, by
      have hi := i.isLt
      dsimp only [m] at hi
      simp only [List.length_cons]
      omega⟩
  let p : Fin (m + 2) → Fin N := Fin.cons k (Fin.snoc (fun i : Fin m => l.get i) t)
  let q : Fin (m + 1) → Fin N := Fin.snoc (fun i : Fin m => l.get i) t
  let F : Fin (m + 2) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ := fun j => b (p j)
  have hp0 : p 0 = k := by simp [p]
  have hF_eq : F = Fin.snoc (α := fun _ : Fin (m + 2) => OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) (fun i : Fin (m + 1) => b (listGet i)) (b t) := by
    funext j
    refine Fin.lastCases ?_ ?_ j
    · simp only [F, Fin.snoc_last]
      have hp_last : p (Fin.last (m + 1)) = t := by
        rw [show Fin.last (m + 1) = Fin.succ (Fin.last m) by ext; rfl]
        simp [p]
      rw [hp_last]
    · intro i
      simp only [F, Fin.snoc_castSucc]
      refine Fin.cases ?_ ?_ i
      · simp [p, listGet, List.get_eq_getElem]
      · intro i'
        have h1 : (Fin.succ i').castSucc = Fin.succ i'.castSucc := by ext; rfl
        rw [h1]
        simp [p, listGet, Fin.cons_succ, Fin.snoc_castSucc, List.get_eq_getElem]
  let degT : Fin (m + 2) → ℕ := fun j => deg (p j)
  let c : ∀ j : Fin (m + 2), ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (degT j)) := fun j => γ (p j)
  have hF_direct : ∀ j : Fin (m + 2), F j = DirectSum.of (fun r : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) (degT j) (c j) :=
    fun j => hγ (p j)
  have hEven0 : Even (degT 0) := by
    dsimp only [degT]
    rw [hp0, hk]
    exact ⟨1, rfl⟩
  have hlist_ofFn : List.ofFn (fun i : Fin (m + 1) => b (listGet i)) =
      (k :: l).map (⇑b) := by
    apply List.ext_getElem
    · simp [m]
    · intro i h1 h2
      simp only [List.getElem_ofFn, List.getElem_map]
      simp [listGet, List.get_eq_getElem]
  have hcor_list : cor d 0 (List.ofFn (fun i : Fin (m + 1) => b (listGet i))) (b t) =
      numericalPrimaryCorrelator Y (m + 2) d
        (Fin.snoc (α := fun _ : Fin (m + 2) => OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
          (fun i : Fin (m + 1) => b (listGet i)) (b t)) := by
    rw [ordinaryCorrelator_eq_complexDescendantCorrelator Y B cor hIn d 0 (m + 1)
      (fun i : Fin (m + 1) => b (listGet i)) (b t)]
    have hpow : (Fin.snoc (fun _ : Fin (m + 1) => (0 : ℕ)) 0 : Fin (m + 2) → ℕ) =
        fun _ => 0 := by
      funext i
      refine Fin.lastCases ?_ ?_ i <;> simp [Fin.snoc_last, Fin.snoc_castSucc]
    rw [hpow, complexDescendantCorrelator_zero_eq_numericalPrimaryCorrelator]
  have hcor_left : cor d 0 ((k :: l).map (⇑b)) (b t) =
      numericalPrimaryCorrelator Y (m + 2) d F := by
    rw [← hlist_ofFn, hcor_list, ← hF_eq]
  have hF_apply : (fun i : Fin (m + 2) => DirectSum.of (fun r : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) (degT i) (c i)) = F :=
    funext fun i => (hF_direct i).symm
  have hstep := numericalPrimaryCorrelator_even_to_snoc Y d degT c 0 hEven0
  dsimp only at hstep
  rw [hF_apply] at hstep
  let rfun : Fin (m + 1) → ℕ := fun j => degT ((0 : Fin (m + 2)).succAbove j)
  let cfun : ∀ j : Fin (m + 1), ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (rfun j)) := fun j => c ((0 : Fin (m + 2)).succAbove j)
  have hlast : DirectSum.of (fun r : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) (degT 0) (c 0) = DirectSum.of (fun r : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) 2 δ := by
    rw [← hF_direct 0]
    change b (p 0) = _
    rw [hp0, hbk]
  have hsnoc : (Fin.snoc (α := fun _ : Fin (m + 2) => OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
        (fun j : Fin (m + 1) =>
        DirectSum.of (fun r : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) (degT ((0 : Fin (m + 2)).succAbove j))
          (c ((0 : Fin (m + 2)).succAbove j)))
        (DirectSum.of (fun r : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) (degT 0) (c 0))) =
      Fin.snoc (α := fun _ : Fin (m + 2) => OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
        (fun j : Fin (m + 1) => DirectSum.of (fun r : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) (rfun j) (cfun j))
        (DirectSum.of (fun r : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) 2 δ) := by
    funext i
    refine Fin.lastCases ?_ ?_ i
    · rw [Fin.snoc_last, Fin.snoc_last, hlast]
    · intro j
      rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
  have hstep2 : numericalPrimaryCorrelator Y (m + 2) d F =
      numericalPrimaryCorrelator Y (m + 2) d
        (Fin.snoc (α := fun _ : Fin (m + 2) => OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
          (fun j : Fin (m + 1) => DirectSum.of (fun r : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) (rfun j) (cfun j))
          (DirectSum.of (fun r : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) 2 δ)) := by
    rw [hstep, hsnoc]
  have hdiv := numericalPrimaryCorrelator_divisor Y A hA
    (TopologicalSpace.dim Y.over.left) (m + 1) (by omega) d δ rfun cfun
  dsimp only at hdiv
  have hdiv' : numericalPrimaryCorrelator Y (m + 2) d
        (Fin.snoc (α := fun _ : Fin (m + 2) => OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
          (fun j : Fin (m + 1) => DirectSum.of (fun r : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) (rfun j) (cfun j))
          (DirectSum.of (fun r : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) 2 δ)) =
      ((numericalPairing Y.over (TopologicalSpace.dim Y.over.left)).2.choose δ d.1) *
        numericalPrimaryCorrelator Y (m + 1) d
          (fun j : Fin (m + 1) => DirectSum.of (fun r : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) (rfun j) (cfun j)) := by
    simpa only [DirectSum.lof_eq_of] using hdiv
  have hsucc_p : ∀ j : Fin (m + 1),
      p ((0 : Fin (m + 2)).succAbove j) = q j := by
    intro j
    rw [Fin.succAbove_zero_apply]
    simp [p, q]
  have hright_tuple : (fun j : Fin (m + 1) => DirectSum.of (fun r : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) (rfun j) (cfun j)) =
      Fin.snoc (α := fun _ : Fin (m + 1) => OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) (fun i : Fin m => b (l.get i)) (b t) := by
    funext j
    have hFj : DirectSum.of (fun r : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) (rfun j) (cfun j) =
        F ((0 : Fin (m + 2)).succAbove j) := (hF_direct _).symm
    rw [hFj]
    refine Fin.lastCases ?_ ?_ j
    · change F ((0 : Fin (m + 2)).succAbove (Fin.last m)) =
        (Fin.snoc (α := fun _ : Fin (m + 1) => OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) (fun i : Fin m => b (l.get i)) (b t)) (Fin.last m)
      dsimp only [F]
      rw [hsucc_p, Fin.snoc_last]
      simp [q]
    · intro i
      change F ((0 : Fin (m + 2)).succAbove i.castSucc) =
        (Fin.snoc (α := fun _ : Fin (m + 1) => OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) (fun i : Fin m => b (l.get i)) (b t)) i.castSucc
      dsimp only [F]
      rw [hsucc_p, Fin.snoc_castSucc]
      simp [q]
  have hright_cor : numericalPrimaryCorrelator Y (m + 1) d
        (fun j : Fin (m + 1) => DirectSum.of (fun r : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) (rfun j) (cfun j)) =
      cor d 0 (l.map (⇑b)) (b t) := by
    rw [hright_tuple]
    have hlist : List.ofFn (fun i : Fin m => b (l.get i)) = l.map (⇑b) := by
      apply List.ext_getElem
      · simp [m]
      · intro i h1 h2
        simp [List.get_eq_getElem]
    rw [← hlist]
    rw [ordinaryCorrelator_eq_complexDescendantCorrelator Y B cor hIn d 0 m
      (fun i : Fin m => b (l.get i)) (b t)]
    have hpow : (Fin.snoc (fun _ : Fin m => (0 : ℕ)) 0 : Fin (m + 1) → ℕ) =
        fun _ => 0 := by
      funext i
      refine Fin.lastCases ?_ ?_ i <;> simp [Fin.snoc_last, Fin.snoc_castSucc]
    rw [hpow, complexDescendantCorrelator_zero_eq_numericalPrimaryCorrelator]
  calc cor d 0 ((k :: l).map (⇑b)) (b t)
      = numericalPrimaryCorrelator Y (m + 2) d F := hcor_left
    _ = numericalPrimaryCorrelator Y (m + 2) d
          (Fin.snoc (α := fun _ : Fin (m + 2) => OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
            (fun j : Fin (m + 1) => DirectSum.of (fun r : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) (rfun j) (cfun j))
            (DirectSum.of (fun r : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) 2 δ)) := hstep2
    _ = ((numericalPairing Y.over (TopologicalSpace.dim Y.over.left)).2.choose δ d.1) *
          numericalPrimaryCorrelator Y (m + 1) d
            (fun j : Fin (m + 1) => DirectSum.of (fun r : ℕ => ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)) (rfun j) (cfun j)) := hdiv'
    _ = ((numericalPairing Y.over (TopologicalSpace.dim Y.over.left)).2.choose δ d.1) *
          cor d 0 (l.map (⇑b)) (b t) := by rw [hright_cor]
    _ = degreeTwoPairing Y b d k * cor d 0 (l.map (⇑b)) (b t) := by rw [hpair_eq]

/-- Swapping an even basis class leftwards through a list of basis classes does not change
the ordinary correlator. -/
theorem cor_move_even_to_front
    (Y : SmoothProjectiveComplexVariety)
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom]
    {N : ℕ}
    (b : Module.Basis (Fin N) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (deg : Fin N → ℕ)
    (hb : ∀ t, ∃ x : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (deg t)),
      b t = DirectSum.of _ (deg t) x)
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hIn : OrdinaryFundamentalSolutionInputs Y B cor)
    (d : effectiveNumericalCurveClasses Y.structureMap)
    (k : Fin N) (hk : deg k = 2) (pre l : List (Fin N)) :
    cor d 0 ((pre ++ (k :: l)).map (⇑b)) =
      cor d 0 ((k :: (pre ++ l)).map (⇑b)) := by
  classical
  have hkdec : decide (deg k % 2 = 1) = false := by rw [hk]; norm_num
  induction pre using List.reverseRecOn generalizing l with
  | nil => simp
  | append_singleton pre a ih =>
      have hstep := ordinaryCor_adjacent_swap Y b deg (fun t => decide (deg t % 2 = 1))
        (fun _ => rfl) hb B cor hIn d pre a k l
      have hstep' : cor d 0 ((pre ++ a :: k :: l).map (⇑b)) =
          cor d 0 ((pre ++ k :: a :: l).map (⇑b)) := by
        simpa [hkdec] using hstep
      calc cor d 0 (((pre ++ [a]) ++ (k :: l)).map (⇑b))
          = cor d 0 ((pre ++ (a :: k :: l)).map (⇑b)) := by
              rw [show (pre ++ [a]) ++ (k :: l) = pre ++ a :: k :: l by simp]
        _ = cor d 0 ((pre ++ (k :: (a :: l))).map (⇑b)) := hstep'
        _ = cor d 0 ((k :: (pre ++ (a :: l))).map (⇑b)) := ih (a :: l)
        _ = cor d 0 ((k :: ((pre ++ [a]) ++ l)).map (⇑b)) := by
              congr 1
              simp [List.append_assoc]

/-- Deleting all degree-two basis classes from a list of basis classes in a correlator
multiplies by the product of their numerical pairings. -/
theorem ordinaryCor_delete_degreeTwo_list
    (Y : SmoothProjectiveComplexVariety)
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom]
    {N : ℕ}
    (b : Module.Basis (Fin N) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (deg : Fin N → ℕ)
    (hb : ∀ t, ∃ x : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (deg t)),
      b t = DirectSum.of _ (deg t) x)
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hIn : OrdinaryFundamentalSolutionInputs Y B cor)
    (d : effectiveNumericalCurveClasses Y.structureMap)
    (pre l : List (Fin N)) (hpre : 2 ≤ pre.length) :
    cor d 0 ((pre ++ l).map (⇑b)) =
      (((l.filter (fun k => decide (deg k = 2))).map
          (fun k => degreeTwoPairing Y b d k)).prod) •
        cor d 0 ((pre ++ l.filter (fun k => decide (deg k ≠ 2))).map (⇑b)) := by
  classical
  have hmain : ∀ (l : List (Fin N)) (pre : List (Fin N)), 2 ≤ pre.length →
      cor d 0 ((pre ++ l).map (⇑b)) =
        (((l.filter (fun k => decide (deg k = 2))).map
            (fun k => degreeTwoPairing Y b d k)).prod) •
          cor d 0 ((pre ++ l.filter (fun k => decide (deg k ≠ 2))).map (⇑b)) := by
    intro l
    induction l with
    | nil =>
        intro pre hpre
        simp
    | cons k l ih =>
        intro pre hpre
        by_cases hk : deg k = 2
        · have hkdec : decide (deg k = 2) = true := decide_eq_true hk
          have hkne : decide (deg k ≠ 2) = false := by simp [hk]
          have hfilter2 : List.filter (fun t => decide (deg t = 2)) (k :: l) =
              k :: List.filter (fun t => decide (deg t = 2)) l := by
            simp [List.filter_cons, hk]
          have hfilterne : List.filter (fun t => decide (deg t ≠ 2)) (k :: l) =
              List.filter (fun t => decide (deg t ≠ 2)) l := by
            simp [List.filter_cons, hk]
          rw [hfilter2, hfilterne]
          have hmove := cor_move_even_to_front Y b deg hb B cor hIn d k hk pre l
          have hlen : 2 ≤ (pre ++ l).length := by
            rw [List.length_append]; omega
          have hdel := ordinaryCor_divisor_basis_degree_two Y b deg hb B cor hIn d k hk
            (pre ++ l) hlen
          have hih := ih pre hpre
          calc cor d 0 ((pre ++ (k :: l)).map (⇑b))
              = cor d 0 ((k :: (pre ++ l)).map (⇑b)) := hmove
            _ = degreeTwoPairing Y b d k • cor d 0 ((pre ++ l).map (⇑b)) := hdel
            _ = degreeTwoPairing Y b d k •
                  ((((l.filter (fun t => decide (deg t = 2))).map
                    (fun t => degreeTwoPairing Y b d t)).prod) •
                    cor d 0 ((pre ++ l.filter (fun t => decide (deg t ≠ 2))).map (⇑b))) := by
                  rw [hih]
            _ = ((degreeTwoPairing Y b d k *
                    (((l.filter (fun t => decide (deg t = 2))).map
                      (fun t => degreeTwoPairing Y b d t)).prod)) •
                  cor d 0 ((pre ++ l.filter (fun t => decide (deg t ≠ 2))).map (⇑b))) := by
                  rw [smul_smul]
            _ = ((((k :: l.filter (fun t => decide (deg t = 2))).map
                    (fun t => degreeTwoPairing Y b d t)).prod) •
                  cor d 0 ((pre ++ l.filter (fun t => decide (deg t ≠ 2))).map (⇑b))) := by
                  simp [List.map_cons, List.prod_cons]
        · have hkdec : decide (deg k = 2) = false := decide_eq_false hk
          have hkne : decide (deg k ≠ 2) = true := by simp [hk]
          have hfilter2 : List.filter (fun t => decide (deg t = 2)) (k :: l) =
              List.filter (fun t => decide (deg t = 2)) l := by
            simp [List.filter_cons, hk]
          have hfilterne : List.filter (fun t => decide (deg t ≠ 2)) (k :: l) =
              k :: List.filter (fun t => decide (deg t ≠ 2)) l := by
            simp [List.filter_cons, hk]
          rw [hfilter2, hfilterne]
          have hpre' : 2 ≤ (pre ++ [k]).length := by
            simp; omega
          have hlist : (pre ++ (k :: l)) = ((pre ++ [k]) ++ l) := by
            simp [List.append_assoc]
          have hlist' : (pre ++ (k :: List.filter (fun t => decide (deg t ≠ 2)) l)) =
              ((pre ++ [k]) ++ List.filter (fun t => decide (deg t ≠ 2)) l) := by
            simp [List.append_assoc]
          rw [hlist, hlist', ih (pre ++ [k]) hpre']
  exact hmain l pre hpre

/-- Filtering the sorted word of `P + Q` by removing degree-two classes recovers the
sorted word of `P`. -/
theorem sorted_add_degreeTwo_filter_eq_sorted {N : ℕ} (deg : Fin N → ℕ) (P Q : Fin N →₀ ℕ)
    (hP : ∀ k, deg k = 2 → P k = 0)
    (hQ : ∀ k, Q k ≠ 0 → deg k = 2) :
    ((P + Q).toMultiset.sort (· ≤ ·)).filter (fun k => decide (deg k ≠ 2)) =
      P.toMultiset.sort (· ≤ ·) := by
  classical
  have hsortPQ : (((P + Q).toMultiset.sort (· ≤ ·)) : Multiset (Fin N)) =
      (P + Q).toMultiset := by
    exact Multiset.sort_eq (P + Q).toMultiset (· ≤ ·)
  have hsortP : ((P.toMultiset.sort (· ≤ ·)) : Multiset (Fin N)) = P.toMultiset := by
    exact Multiset.sort_eq P.toMultiset (· ≤ ·)
  apply List.Perm.eq_of_pairwise'
    (List.Pairwise.filter (fun k => decide (deg k ≠ 2))
      (Multiset.pairwise_sort (r := (· ≤ ·)) (s := (P + Q).toMultiset)))
    (Multiset.pairwise_sort (r := (· ≤ ·)) (s := P.toMultiset))
  rw [← Multiset.coe_eq_coe]
  rw [← Multiset.filter_coe (fun k => deg k ≠ 2) ((P + Q).toMultiset.sort (· ≤ ·))]
  rw [hsortPQ, hsortP]
  ext k
  rw [Multiset.count_filter, Finsupp.count_toMultiset, Finsupp.count_toMultiset,
    Finsupp.add_apply]
  by_cases hk : deg k = 2
  · have hp0 := hP k hk
    rw [if_neg (by simp [hk])]
    simp [hp0]
  · have hq0 : Q k = 0 := by
      by_contra h
      exact hk (hQ k h)
    rw [if_pos hk]
    simp [hq0]

end HodgeAtoms
namespace HodgeAtoms

/-- The divisor factor for the descendant bulk coefficient at a monomial augmented by
degree-two classes, with the two fixed insertions `b i` and `b t`. -/
theorem descendantBulkCoefficient_add_degreeTwo_basis
    (Y : SmoothProjectiveComplexVariety)
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom]
    {N : ℕ}
    (b : Module.Basis (Fin N) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (deg : Fin N → ℕ)
    (hb : ∀ t, ∃ x : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (deg t)),
      b t = DirectSum.of _ (deg t) x)
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hIn : OrdinaryFundamentalSolutionInputs Y B cor)
    (d : effectiveNumericalCurveClasses Y.structureMap) (i t : Fin N)
    (P Q : Fin N →₀ ℕ)
    (hP : ∀ k, deg k = 2 → P k = 0)
    (hQ : ∀ k, Q k ≠ 0 → deg k = 2) :
    descendantBulkCoefficient (fun k => decide (deg k % 2 = 1)) (P + Q)
        (fun word => cor d 0 ((i :: t :: word).map (⇑b))) =
      (∏ k : Fin N, (degreeTwoPairing Y b d k) ^ (Q k) / ((Q k).factorial : ℂ)) •
        descendantBulkCoefficient (fun k => decide (deg k % 2 = 1)) P
          (fun word => cor d 0 ((i :: t :: word).map (⇑b))) := by
  classical
  let odd : Fin N → Bool := fun k => decide (deg k % 2 = 1)
  change descendantBulkCoefficient odd (P + Q)
      (fun word => cor d 0 ((i :: t :: word).map (⇑b))) =
    (∏ k : Fin N, (degreeTwoPairing Y b d k) ^ (Q k) / ((Q k).factorial : ℂ)) •
      descendantBulkCoefficient odd P
        (fun word => cor d 0 ((i :: t :: word).map (⇑b)))
  let HC := OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ
  let G : List (Fin N) → Module.Dual ℂ HC := fun word =>
    cor d 0 ((i :: t :: word).map (⇑b))
  have hsym : ∀ (l₁ : List (Fin N)) (x y : Fin N) (l₂ : List (Fin N)),
      G (l₁ ++ x :: y :: l₂) =
        ((-1 : ℚ) ^ (if odd x = true ∧ odd y = true then 1 else 0)) •
          G (l₁ ++ y :: x :: l₂) := by
    intro l₁ x y l₂
    have h := ordinaryCor_adjacent_swap Y b deg odd (fun _ => rfl) hb B cor hIn d
      (i :: t :: l₁) x y l₂
    have h' : G (l₁ ++ x :: y :: l₂) =
        ((-1 : ℂ) ^ (if odd x = true ∧ odd y = true then 1 else 0)) •
          G (l₁ ++ y :: x :: l₂) := by
      simpa [G, List.cons_append, List.map_append] using h
    have hpow : (((((-1 : ℚ) ^ (if odd x = true ∧ odd y = true then 1 else 0)) : ℚ) : ℂ)) =
        (-1 : ℂ) ^ (if odd x = true ∧ odd y = true then 1 else 0) := by
      push_cast
      rfl
    calc G (l₁ ++ x :: y :: l₂)
        = ((-1 : ℂ) ^ (if odd x = true ∧ odd y = true then 1 else 0)) •
            G (l₁ ++ y :: x :: l₂) := h'
      _ = ((((-1 : ℚ) ^ (if odd x = true ∧ odd y = true then 1 else 0)) : ℚ) : ℂ) •
            G (l₁ ++ y :: x :: l₂) := by rw [← hpow]
      _ = ((-1 : ℚ) ^ (if odd x = true ∧ odd y = true then 1 else 0)) •
            G (l₁ ++ y :: x :: l₂) := Rat.cast_smul_eq_qsmul ℂ _ _
  by_cases hrep : ∃ k ∈ P.support, odd k = true ∧ 1 < P k
  · have hrep' : ∃ k ∈ (P + Q).support, odd k = true ∧ 1 < (P + Q) k := by
      obtain ⟨k, hkP, hkodd, hkgt⟩ := hrep
      have hQk : Q k = 0 := by
        by_contra hne
        have hdeg2 := hQ k hne
        simp [odd, hdeg2] at hkodd
      refine ⟨k, ?_, hkodd, ?_⟩
      · rw [Finsupp.mem_support_iff, Finsupp.add_apply, hQk, add_zero]
        exact Finsupp.mem_support_iff.mp hkP
      · rw [Finsupp.add_apply, hQk, add_zero]
        exact hkgt
    rw [descendantBulkCoefficient_of_repeated odd (P + Q) G hrep',
      descendantBulkCoefficient_of_repeated odd P G hrep, smul_zero]
  · have hmP : ∀ k ∈ P.support, odd k = true → P k ≤ 1 := by
      intro k hkP hkodd
      by_contra hgt
      exact hrep ⟨k, hkP, hkodd, Nat.lt_of_not_le hgt⟩
    have hmPQ : ∀ k ∈ (P + Q).support, odd k = true → (P + Q) k ≤ 1 := by
      intro k hkPQ hkodd
      have hQk : Q k = 0 := by
        by_contra hne
        have hdeg2 := hQ k hne
        simp [odd, hdeg2] at hkodd
      have hkPmem : k ∈ P.support := by
        rw [Finsupp.mem_support_iff] at hkPQ ⊢
        rwa [Finsupp.add_apply, hQk, add_zero] at hkPQ
      rw [Finsupp.add_apply, hQk, add_zero]
      exact hmP k hkPmem hkodd
    have hdegOdd : TauCeti.oddDegree
        (fun t : Fin N => if odd t = true then (1 : ZMod 2) else 0) (P + Q) =
        TauCeti.oddDegree
          (fun t : Fin N => if odd t = true then (1 : ZMod 2) else 0) P :=
      oddDegree_add_of_degreeTwo deg P Q hQ
    have hcount : (P + Q).toMultiset.countP (fun i => odd i = true) =
        P.toMultiset.countP (fun i => odd i = true) := by
      have hcP : P.toMultiset.toList.countP odd =
          P.toMultiset.countP (fun i => odd i = true) := by
        conv_rhs => rw [← Multiset.coe_toList (s := P.toMultiset)]
        rw [Multiset.coe_countP]
        apply List.countP_congr
        intro a _
        simp
      have hcPQ : (P + Q).toMultiset.toList.countP odd =
          (P + Q).toMultiset.countP (fun i => odd i = true) := by
        conv_rhs => rw [← Multiset.coe_toList (s := (P + Q).toMultiset)]
        rw [Multiset.coe_countP]
        apply List.countP_congr
        intro a _
        simp
      rw [← hcP, ← hcPQ, ← oddDegree_eq_countP odd P,
        ← oddDegree_eq_countP odd (P + Q)]
      exact hdegOdd
    let wPQ := (P + Q).toMultiset.sort (· ≤ ·)
    let wP := P.toMultiset.sort (· ≤ ·)
    let pair : Fin N → ℂ := fun k => degreeTwoPairing Y b d k
    have hprod_pair :
        (((wPQ.filter (fun k => decide (deg k = 2))).map pair).prod) =
          ∏ k : Fin N, pair k ^ (Q k) := by
      have hsortPQ : (wPQ : Multiset (Fin N)) = (P + Q).toMultiset := by
        dsimp only [wPQ]
        exact Multiset.sort_eq (P + Q).toMultiset (· ≤ ·)
      have hfilterQ : ((P + Q).toMultiset.filter (fun k => deg k = 2)) = Q.toMultiset := by
        ext k
        rw [Multiset.count_filter, Finsupp.count_toMultiset, Finsupp.count_toMultiset,
          Finsupp.add_apply]
        by_cases hk : deg k = 2
        · rw [if_pos hk]
          have hp0 := hP k hk
          simp [hp0]
        · rw [if_neg hk]
          have hq0 : Q k = 0 := by
            by_contra h
            exact hk (hQ k h)
          simp [hq0]
      rw [← Multiset.prod_coe (((wPQ.filter (fun k => decide (deg k = 2))).map pair))]
      rw [← Multiset.map_coe pair (wPQ.filter (fun k => decide (deg k = 2)))]
      rw [← Multiset.filter_coe (fun k => deg k = 2) wPQ]
      rw [hsortPQ, hfilterQ]
      rw [Finset.prod_multiset_map_count]
      have hts : Q.toMultiset.toFinset = Q.support := by
        ext k
        simp [Finsupp.mem_toMultiset]
      rw [hts]
      simp only [Finsupp.count_toMultiset]
      exact Finset.prod_subset (Finset.subset_univ Q.support)
        (fun k hk hnot => by rw [Finsupp.notMem_support_iff.mp hnot, pow_zero])
    have hGdel : G wPQ = (∏ k : Fin N, pair k ^ (Q k)) • G wP := by
      have hdel := ordinaryCor_delete_degreeTwo_list Y b deg hb B cor hIn d [i, t] wPQ
        (by norm_num : 2 ≤ ([i, t] : List (Fin N)).length)
      have hfilter := sorted_add_degreeTwo_filter_eq_sorted deg P Q hP hQ
      calc G wPQ = cor d 0 (([i, t] ++ wPQ).map (⇑b)) := by
              simp [G, wPQ, List.append_assoc]
        _ = ((((wPQ.filter (fun k => decide (deg k = 2))).map pair).prod)) •
              cor d 0 (([i, t] ++ wPQ.filter (fun k => decide (deg k ≠ 2))).map (⇑b)) := by
              simpa [pair] using hdel
        _ = ((((wPQ.filter (fun k => decide (deg k = 2))).map pair).prod)) • G wP := by
              have hG2 : cor d 0 (([i, t] ++ wPQ.filter (fun k => decide (deg k ≠ 2))).map (⇑b)) =
                  G wP := by
                have : wPQ.filter (fun k => decide (deg k ≠ 2)) = wP := by
                  simpa [wPQ, wP] using hfilter
                rw [this]
                simp [G, wP, List.append_assoc]
              rw [hG2]
        _ = (∏ k : Fin N, pair k ^ (Q k)) • G wP := by rw [hprod_pair]
    have hsortPQ := descendantBulkCoefficient_eq_sorted odd G hsym (P + Q) hmPQ
    have hsortP := descendantBulkCoefficient_eq_sorted odd G hsym P hmP
    rw [hsortPQ, hsortP, hcount]
    let sign : ℚ := (-1 : ℚ) ^ (P.toMultiset.countP (fun i => odd i = true) *
      (P.toMultiset.countP (fun i => odd i = true) - 1) / 2)
    let X : Module.Dual ℂ HC := G wP
    let prodPow : ℂ := ∏ k : Fin N, pair k ^ (Q k)
    let prodFac : ℂ := ∏ k : Fin N, pair k ^ (Q k) / ((Q k).factorial : ℂ)
    let factP : ℚ := P.prod fun _ n => (n.factorial : ℚ)
    let factQ : ℚ := Q.prod fun _ n => (n.factorial : ℚ)
    let factPQ : ℚ := (P + Q).prod fun _ n => (n.factorial : ℚ)
    have hGdel' : G wPQ = prodPow • X := by
      simpa [prodPow, X] using hGdel
    rw [hGdel']
    change ((factPQ : ℚ)⁻¹) • (sign • (prodPow • X)) =
      prodFac • (((factP : ℚ)⁻¹) • (sign • X))
    have hfactP_ne : factP ≠ 0 := by
      dsimp only [factP]
      rw [Finsupp.prod_fintype P (fun _ n => (n.factorial : ℚ)) (by intro k; simp)]
      exact Finset.prod_ne_zero_iff.mpr fun k _ => by
        exact_mod_cast Nat.factorial_ne_zero (P k)
    have hfactQ_ne : factQ ≠ 0 := by
      dsimp only [factQ]
      rw [Finsupp.prod_fintype Q (fun _ n => (n.factorial : ℚ)) (by intro k; simp)]
      exact Finset.prod_ne_zero_iff.mpr fun k _ => by
        exact_mod_cast Nat.factorial_ne_zero (Q k)
    have hfactPQ_eq : factPQ = factP * factQ := by
      dsimp only [factPQ, factP, factQ]
      have hdisj : Disjoint P.support Q.support := by
        rw [Finset.disjoint_left]
        intro k hkP hkQ
        have hdeg2 := hQ k (Finsupp.mem_support_iff.mp hkQ)
        exact (Finsupp.mem_support_iff.mp hkP) (hP k hdeg2)
      rw [Finsupp.prod_add_index_of_disjoint hdisj]
    have hfactQ_cast : ((factQ : ℚ) : ℂ) = ∏ k : Fin N, ((Q k).factorial : ℂ) := by
      dsimp only [factQ]
      rw [Finsupp.prod_fintype Q (fun _ n => (n.factorial : ℚ)) (by intro k; simp)]
      push_cast
      rfl
    have hprodFac_eq : prodFac = prodPow / ((factQ : ℚ) : ℂ) := by
      dsimp only [prodFac, prodPow, pair]
      rw [hfactQ_cast, ← Finset.prod_div_distrib]
    have hcastPQinv : (((factPQ : ℚ)⁻¹ : ℚ) : ℂ) =
        (((factP : ℚ) : ℂ))⁻¹ * (((factQ : ℚ) : ℂ))⁻¹ := by
      rw [hfactPQ_eq]
      push_cast
      rw [mul_inv]
    have hcastPinv : (((factP : ℚ)⁻¹ : ℚ) : ℂ) = (((factP : ℚ) : ℂ))⁻¹ := by
      push_cast
      rfl
    have hfactPc_ne : ((factP : ℚ) : ℂ) ≠ 0 := by exact_mod_cast hfactP_ne
    have hfactQc_ne : ((factQ : ℚ) : ℂ) ≠ 0 := by exact_mod_cast hfactQ_ne
    simp only [← Rat.cast_smul_eq_qsmul ℂ]
    rw [hcastPQinv, hcastPinv, hprodFac_eq]
    simp only [smul_smul]
    congr 1
    field_simp [hfactPc_ne, hfactQc_ne]

/-- The divisor equation for `bulkProdOrd` at basis insertions, adding any monomial of
degree-two classes to a monomial without degree-two classes. -/
theorem bulkProdOrd_add_degreeTwo_basis
    (Y : SmoothProjectiveComplexVariety)
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom]
    {N : ℕ}
    (b : Module.Basis (Fin N) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (deg : Fin N → ℕ)
    (hb : ∀ t, ∃ x : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (deg t)),
      b t = DirectSum.of _ (deg t) x)
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hIn : OrdinaryFundamentalSolutionInputs Y B cor)
    (i t : Fin N) (xOdd : Bool)
    (d : effectiveNumericalCurveClasses Y.structureMap)
    (P Q : Fin N →₀ ℕ)
    (hP : ∀ k, deg k = 2 → P k = 0)
    (hQ : ∀ k, Q k ≠ 0 → deg k = 2) :
    bulkProdOrd Y b (fun k => decide (deg k % 2 = 1)) B cor (b i) xOdd (b t) d (P + Q) =
      (∏ k : Fin N, (degreeTwoPairing Y b d k) ^ (Q k) / ((Q k).factorial : ℂ)) •
        bulkProdOrd Y b (fun k => decide (deg k % 2 = 1)) B cor (b i) xOdd (b t) d P := by
  classical
  let odd : Fin N → Bool := fun k => decide (deg k % 2 = 1)
  change bulkProdOrd Y b odd B cor (b i) xOdd (b t) d (P + Q) =
    (∏ k : Fin N, (degreeTwoPairing Y b d k) ^ (Q k) / ((Q k).factorial : ℂ)) •
      bulkProdOrd Y b odd B cor (b i) xOdd (b t) d P
  let HC := OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ
  let G : List (Fin N) → Module.Dual ℂ HC := fun word =>
    cor d 0 ((i :: t :: word).map (⇑b))
  let Pmm : (Fin N →₀ ℕ) → ℕ → Prop := fun mm k =>
    Odd k ∧ Odd (TauCeti.oddDegree (fun t => if odd t then (1 : ZMod 2) else 0) mm)
  have hgraded : ∀ (mm : Fin N →₀ ℕ) (word : List (Fin N)),
      cor d 0 (b i :: (gradedSign (Pmm mm) (b t)) :: word.map (⇑b)) =
        (if Pmm mm (deg t) then (-1 : ℂ) else 1) • G word := by
    intro mm word
    have hgsb := gradedSign_basis Y b deg hb (Pmm mm) t
    rw [hgsb]
    have h := ordinaryCor_smul_insert Y B cor hIn d 0 [b i] (word.map (⇑b))
      (if Pmm mm (deg t) then (-1 : ℂ) else 1) (b t)
    simpa [G, List.map_cons] using h
  have hDBC_scalar : ∀ (mm : Fin N →₀ ℕ),
      descendantBulkCoefficient odd mm
        (fun word => cor d 0 (b i :: gradedSign (Pmm mm) (b t) :: word.map (⇑b))) =
        (if Pmm mm (deg t) then (-1 : ℂ) else 1) •
          descendantBulkCoefficient odd mm (fun word => cor d 0 ((i :: t :: word).map (⇑b))) := by
    intro mm
    let s : ℂ := if Pmm mm (deg t) then (-1 : ℂ) else 1
    have hfun : (fun word : List (Fin N) =>
        cor d 0 (b i :: gradedSign (Pmm mm) (b t) :: word.map (⇑b))) =
        (fun word : List (Fin N) => s • G word) := by
      funext word
      simpa [s, G] using hgraded mm word
    rw [hfun]
    have hmap := descendantBulkCoefficient_map
      ((LinearMap.lsmul ℂ (Module.Dual ℂ HC) s).restrictScalars ℚ)
      odd mm (fun word => cor d 0 ((i :: t :: word).map (⇑b)))
    simpa [s, G] using hmap.symm
  have hdegOdd : TauCeti.oddDegree
      (fun t : Fin N => if odd t = true then (1 : ZMod 2) else 0) (P + Q) =
      TauCeti.oddDegree
        (fun t : Fin N => if odd t = true then (1 : ZMod 2) else 0) P :=
    oddDegree_add_of_degreeTwo deg P Q hQ
  let QPred : ℕ → Prop := fun k => Odd k ∧
    Odd (TauCeti.oddDegree (fun t => if odd t then (1 : ZMod 2) else 0) P)
  have hPmmEq : Pmm (P + Q) = Pmm P := by
    funext k
    dsimp only [Pmm]
    rw [hdegOdd]
  have hDBC_P : descendantBulkCoefficient odd P
      (fun word => cor d 0 (b i :: gradedSign QPred (b t) :: word.map (⇑b))) =
      (if QPred (deg t) then (-1 : ℂ) else 1) •
        descendantBulkCoefficient odd P (fun word => cor d 0 ((i :: t :: word).map (⇑b))) := by
    have h := hDBC_scalar P
    simpa only [Pmm, QPred] using h
  have hDBC_PQ : descendantBulkCoefficient odd (P + Q)
      (fun word => cor d 0 (b i :: gradedSign QPred (b t) :: word.map (⇑b))) =
      (if QPred (deg t) then (-1 : ℂ) else 1) •
        descendantBulkCoefficient odd (P + Q)
          (fun word => cor d 0 ((i :: t :: word).map (⇑b))) := by
    have h := hDBC_scalar (P + Q)
    simp only [Pmm] at h
    rw [hdegOdd] at h
    simpa only [QPred] using h
  rw [bulkProdOrd_def, bulkProdOrd_def]
  rw [hdegOdd]
  rw [hDBC_PQ, hDBC_P]
  rw [descendantBulkCoefficient_add_degreeTwo_basis Y b deg hb B cor hIn d i t P Q hP hQ]
  simp only [← Int.cast_smul_eq_zsmul (R := ℂ)]
  simp only [map_smul, smul_smul]
  congr 1
  ring

end HodgeAtoms
namespace HodgeAtoms

/-- `bulkProdOrd` is additive in its first class. -/
theorem bulkProdOrd_add_left
    (Y : SmoothProjectiveComplexVariety) {N : ℕ}
    (b : Module.Basis (Fin N) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (odd : Fin N → Bool)
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hIn : OrdinaryFundamentalSolutionInputs Y B cor)
    (x₁ x₂ : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) (xOdd : Bool)
    (y : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (d : effectiveNumericalCurveClasses Y.structureMap) (mm : Fin N →₀ ℕ) :
    bulkProdOrd Y b odd B cor (x₁ + x₂) xOdd y d mm =
      bulkProdOrd Y b odd B cor x₁ xOdd y d mm +
        bulkProdOrd Y b odd B cor x₂ xOdd y d mm := by
  classical
  let HC := OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ
  rw [bulkProdOrd_def, bulkProdOrd_def, bulkProdOrd_def]
  set g : HC := gradedSign (fun k => Odd k ∧
    Odd (TauCeti.oddDegree (fun t => if odd t then (1 : ZMod 2) else 0) mm)) y
  have hfun : (fun word : List (Fin N) => cor d 0 ((x₁ + x₂) :: g :: word.map (⇑b))) =
      (fun word : List (Fin N) =>
        cor d 0 (x₁ :: g :: word.map (⇑b)) + cor d 0 (x₂ :: g :: word.map (⇑b))) := by
    funext word
    have h := ordinaryCor_add_insert Y B cor hIn d 0 ([] : List HC) (g :: word.map (⇑b)) x₁ x₂
    simpa using h
  rw [hfun, descendantBulkCoefficient_add, map_add, smul_add]

/-- `bulkProdOrd` is complex-linear in its first class. -/
theorem bulkProdOrd_smul_left
    (Y : SmoothProjectiveComplexVariety) {N : ℕ}
    (b : Module.Basis (Fin N) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (odd : Fin N → Bool)
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hIn : OrdinaryFundamentalSolutionInputs Y B cor)
    (c : ℂ) (x : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) (xOdd : Bool)
    (y : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (d : effectiveNumericalCurveClasses Y.structureMap) (mm : Fin N →₀ ℕ) :
    bulkProdOrd Y b odd B cor (c • x) xOdd y d mm =
      c • bulkProdOrd Y b odd B cor x xOdd y d mm := by
  classical
  let HC := OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ
  rw [bulkProdOrd_def, bulkProdOrd_def]
  set g : HC := gradedSign (fun k => Odd k ∧
    Odd (TauCeti.oddDegree (fun t => if odd t then (1 : ZMod 2) else 0) mm)) y
  have hfun : (fun word : List (Fin N) => cor d 0 ((c • x) :: g :: word.map (⇑b))) =
      (fun word : List (Fin N) => c • cor d 0 (x :: g :: word.map (⇑b))) := by
    funext word
    have h := ordinaryCor_smul_insert Y B cor hIn d 0 ([] : List HC) (g :: word.map (⇑b)) c x
    simpa using h
  have hmap : descendantBulkCoefficient odd mm
        (fun word : List (Fin N) => c • cor d 0 (x :: g :: word.map (⇑b))) =
      c • descendantBulkCoefficient odd mm
        (fun word : List (Fin N) => cor d 0 (x :: g :: word.map (⇑b))) := by
    have h := descendantBulkCoefficient_map
      ((LinearMap.lsmul ℂ (Module.Dual ℂ HC) c).restrictScalars ℚ)
      odd mm (fun word : List (Fin N) => cor d 0 (x :: g :: word.map (⇑b)))
    simpa using h.symm
  rw [hfun, hmap, map_smul]
  simp only [← Int.cast_smul_eq_zsmul (R := ℂ), smul_smul]
  congr 1
  ring

/-- `bulkProdOrd` is additive in its second class. -/
theorem bulkProdOrd_add_right
    (Y : SmoothProjectiveComplexVariety) {N : ℕ}
    (b : Module.Basis (Fin N) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (odd : Fin N → Bool)
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hIn : OrdinaryFundamentalSolutionInputs Y B cor)
    (x : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) (xOdd : Bool)
    (y₁ y₂ : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (d : effectiveNumericalCurveClasses Y.structureMap) (mm : Fin N →₀ ℕ) :
    bulkProdOrd Y b odd B cor x xOdd (y₁ + y₂) d mm =
      bulkProdOrd Y b odd B cor x xOdd y₁ d mm +
        bulkProdOrd Y b odd B cor x xOdd y₂ d mm := by
  classical
  let HC := OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ
  let P : ℕ → Prop := fun k => Odd k ∧
    Odd (TauCeti.oddDegree (fun t => if odd t then (1 : ZMod 2) else 0) mm)
  have hysum : gradedSign P (y₁ + y₂) = gradedSign P y₁ + gradedSign P y₂ :=
    map_add (gradedSign P) y₁ y₂
  rw [bulkProdOrd_def, bulkProdOrd_def, bulkProdOrd_def]
  change (((-1 : ℤ) ^ (if xOdd then
      TauCeti.oddDegree (fun t => if odd t then (1 : ZMod 2) else 0) mm else 0)) •
      B.symm (descendantBulkCoefficient odd mm
        (fun word => cor d 0 (x :: (gradedSign P (y₁ + y₂) : HC) :: word.map (⇑b))))) =
    (((-1 : ℤ) ^ (if xOdd then
      TauCeti.oddDegree (fun t => if odd t then (1 : ZMod 2) else 0) mm else 0)) •
      B.symm (descendantBulkCoefficient odd mm
        (fun word => cor d 0 (x :: (gradedSign P y₁ : HC) :: word.map (⇑b))))) +
    (((-1 : ℤ) ^ (if xOdd then
      TauCeti.oddDegree (fun t => if odd t then (1 : ZMod 2) else 0) mm else 0)) •
      B.symm (descendantBulkCoefficient odd mm
        (fun word => cor d 0 (x :: (gradedSign P y₂ : HC) :: word.map (⇑b)))))
  rw [hysum]
  have hfun : (fun word : List (Fin N) =>
        cor d 0 (x :: (gradedSign P y₁ + gradedSign P y₂ : HC) :: word.map (⇑b))) =
      (fun word : List (Fin N) =>
        cor d 0 (x :: (gradedSign P y₁ : HC) :: word.map (⇑b)) +
        cor d 0 (x :: (gradedSign P y₂ : HC) :: word.map (⇑b))) := by
    funext word
    have h := ordinaryCor_add_insert Y B cor hIn d 0 ([x] : List HC) (word.map (⇑b))
      (gradedSign P y₁) (gradedSign P y₂)
    simpa using h
  rw [hfun, descendantBulkCoefficient_add, map_add, smul_add]

/-- `bulkProdOrd` is complex-linear in its second class. -/
theorem bulkProdOrd_smul_right
    (Y : SmoothProjectiveComplexVariety) {N : ℕ}
    (b : Module.Basis (Fin N) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (odd : Fin N → Bool)
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hIn : OrdinaryFundamentalSolutionInputs Y B cor)
    (x : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) (xOdd : Bool)
    (c : ℂ) (y : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (d : effectiveNumericalCurveClasses Y.structureMap) (mm : Fin N →₀ ℕ) :
    bulkProdOrd Y b odd B cor x xOdd (c • y) d mm =
      c • bulkProdOrd Y b odd B cor x xOdd y d mm := by
  classical
  let HC := OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ
  let P : ℕ → Prop := fun k => Odd k ∧
    Odd (TauCeti.oddDegree (fun t => if odd t then (1 : ZMod 2) else 0) mm)
  have hsmul : gradedSign P (c • y) = c • gradedSign P y := gradedSign_smul P c y
  rw [bulkProdOrd_def, bulkProdOrd_def]
  change (((-1 : ℤ) ^ (if xOdd then
      TauCeti.oddDegree (fun t => if odd t then (1 : ZMod 2) else 0) mm else 0)) •
      B.symm (descendantBulkCoefficient odd mm
        (fun word => cor d 0 (x :: (gradedSign P (c • y) : HC) :: word.map (⇑b))))) =
    c • (((-1 : ℤ) ^ (if xOdd then
      TauCeti.oddDegree (fun t => if odd t then (1 : ZMod 2) else 0) mm else 0)) •
      B.symm (descendantBulkCoefficient odd mm
        (fun word => cor d 0 (x :: (gradedSign P y : HC) :: word.map (⇑b)))))
  rw [hsmul]
  have hfun : (fun word : List (Fin N) =>
        cor d 0 (x :: (c • gradedSign P y : HC) :: word.map (⇑b))) =
      (fun word : List (Fin N) =>
        c • cor d 0 (x :: (gradedSign P y : HC) :: word.map (⇑b))) := by
    funext word
    have h := ordinaryCor_smul_insert Y B cor hIn d 0 ([x] : List HC) (word.map (⇑b))
      c (gradedSign P y)
    simpa using h
  have hmap : descendantBulkCoefficient odd mm
        (fun word : List (Fin N) => c • cor d 0 (x :: (gradedSign P y : HC) :: word.map (⇑b))) =
      c • descendantBulkCoefficient odd mm
        (fun word : List (Fin N) => cor d 0 (x :: (gradedSign P y : HC) :: word.map (⇑b))) := by
    have h := descendantBulkCoefficient_map
      ((LinearMap.lsmul ℂ (Module.Dual ℂ HC) c).restrictScalars ℚ)
      odd mm (fun word : List (Fin N) =>
        cor d 0 (x :: (gradedSign P y : HC) :: word.map (⇑b)))
    simpa using h.symm
  rw [hfun, hmap, map_smul]
  simp only [← Int.cast_smul_eq_zsmul (R := ℂ), smul_smul]
  congr 1
  ring

/-- The divisor equation for `bulkProdOrd` for all classes `alpha` and `beta`: adding a
monomial of degree-two basis classes multiplies by the product of their pairings over
factorials. -/
theorem bulkProdOrd_add_degreeTwo
    (Y : SmoothProjectiveComplexVariety)
    [SmoothOfRelativeDimension (TopologicalSpace.dim Y.over.left) Y.over.hom]
    {N : ℕ}
    (b : Module.Basis (Fin N) ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (deg : Fin N → ℕ)
    (hb : ∀ t, ∃ x : ↥((TopCat.of (ComplexPoint Y.over)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (deg t)),
      b t = DirectSum.of _ (deg t) x)
    (B : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ ≃ₗ[ℂ]
      Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (cor : effectiveNumericalCurveClasses Y.structureMap → ℕ →
      List (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) →
        Module.Dual ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (hIn : OrdinaryFundamentalSolutionInputs Y B cor)
    (x : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ) (xOdd : Bool)
    (y : OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (d : effectiveNumericalCurveClasses Y.structureMap)
    (P Q : Fin N →₀ ℕ)
    (hP : ∀ k, deg k = 2 → P k = 0)
    (hQ : ∀ k, Q k ≠ 0 → deg k = 2) :
    bulkProdOrd Y b (fun k => decide (deg k % 2 = 1)) B cor x xOdd y d (P + Q) =
      (∏ k : Fin N, (degreeTwoPairing Y b d k) ^ (Q k) / ((Q k).factorial : ℂ)) •
        bulkProdOrd Y b (fun k => decide (deg k % 2 = 1)) B cor x xOdd y d P := by
  classical
  let odd : Fin N → Bool := fun k => decide (deg k % 2 = 1)
  let HC := OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ
  change bulkProdOrd Y b odd B cor x xOdd y d (P + Q) =
    (∏ k : Fin N, (degreeTwoPairing Y b d k) ^ (Q k) / ((Q k).factorial : ℂ)) •
      bulkProdOrd Y b odd B cor x xOdd y d P
  let prodFac : ℂ :=
    ∏ k : Fin N, (degreeTwoPairing Y b d k) ^ (Q k) / ((Q k).factorial : ℂ)
  change bulkProdOrd Y b odd B cor x xOdd y d (P + Q) =
    prodFac • bulkProdOrd Y b odd B cor x xOdd y d P
  have hleft_sum : ∀ (s : Finset (Fin N)) (c : Fin N → ℂ) (z : HC) (mm : Fin N →₀ ℕ),
      bulkProdOrd Y b odd B cor (∑ i ∈ s, c i • b i) xOdd z d mm =
        ∑ i ∈ s, c i • bulkProdOrd Y b odd B cor (b i) xOdd z d mm := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        intro c z mm
        simp only [Finset.sum_empty]
        rw [show (0 : HC) = (0 : ℂ) • (0 : HC) by simp]
        rw [bulkProdOrd_smul_left Y b odd B cor hIn]
        simp
    | insert a s ha ih =>
        intro c z mm
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        rw [bulkProdOrd_add_left Y b odd B cor hIn, bulkProdOrd_smul_left Y b odd B cor hIn]
        rw [ih c z mm]
  have hright_sum : ∀ (z : HC) (s : Finset (Fin N)) (c : Fin N → ℂ) (mm : Fin N →₀ ℕ),
      bulkProdOrd Y b odd B cor z xOdd (∑ t ∈ s, c t • b t) d mm =
        ∑ t ∈ s, c t • bulkProdOrd Y b odd B cor z xOdd (b t) d mm := by
    intro z s
    induction s using Finset.induction_on with
    | empty =>
        intro c mm
        simp only [Finset.sum_empty]
        rw [show (0 : HC) = (0 : ℂ) • (0 : HC) by simp]
        rw [bulkProdOrd_smul_right Y b odd B cor hIn]
        simp
    | insert a s ha ih =>
        intro c mm
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        rw [bulkProdOrd_add_right Y b odd B cor hIn, bulkProdOrd_smul_right Y b odd B cor hIn]
        rw [ih c mm]
  have hstep : ∀ mm : Fin N →₀ ℕ,
      bulkProdOrd Y b odd B cor x xOdd y d mm =
        ∑ i : Fin N, ∑ t : Fin N, (b.repr x i * b.repr y t) •
          bulkProdOrd Y b odd B cor (b i) xOdd (b t) d mm := by
    intro mm
    conv_lhs => rw [← b.sum_repr x]
    rw [hleft_sum Finset.univ (fun i => b.repr x i) y mm]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_lhs => rw [← b.sum_repr y]
    rw [hright_sum (b i) Finset.univ (fun t => b.repr y t) mm]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [smul_smul]
  have hrewrite : ∀ i t : Fin N,
      bulkProdOrd Y b odd B cor (b i) xOdd (b t) d (P + Q) =
        prodFac • bulkProdOrd Y b odd B cor (b i) xOdd (b t) d P := by
    intro i t
    exact bulkProdOrd_add_degreeTwo_basis Y b deg hb B cor hIn i t xOdd d P Q hP hQ
  have pull_sum : ∀ (f : Fin N → HC) (c : Fin N → ℂ),
      ∑ t : Fin N, c t • (prodFac • f t) = prodFac • ∑ t : Fin N, c t • f t := by
    intro f c
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [smul_smul, smul_smul, mul_comm]
  rw [hstep (P + Q), hstep P]
  calc ∑ i : Fin N, ∑ t : Fin N, (b.repr x i * b.repr y t) •
        bulkProdOrd Y b odd B cor (b i) xOdd (b t) d (P + Q)
      = ∑ i : Fin N, ∑ t : Fin N, (b.repr x i * b.repr y t) •
          (prodFac • bulkProdOrd Y b odd B cor (b i) xOdd (b t) d P) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun t _ => ?_
          rw [hrewrite i t]
    _ = ∑ i : Fin N, prodFac • ∑ t : Fin N, (b.repr x i * b.repr y t) •
          bulkProdOrd Y b odd B cor (b i) xOdd (b t) d P := by
          refine Finset.sum_congr rfl fun i _ => ?_
          exact pull_sum (fun t => bulkProdOrd Y b odd B cor (b i) xOdd (b t) d P)
            (fun t => b.repr x i * b.repr y t)
    _ = prodFac • ∑ i : Fin N, ∑ t : Fin N, (b.repr x i * b.repr y t) •
          bulkProdOrd Y b odd B cor (b i) xOdd (b t) d P := by
          rw [Finset.smul_sum]

end HodgeAtoms
