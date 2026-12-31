module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.correspondence
import all HodgeAtoms.Nodes.«def».iritani.seidel_space.correspondence
public import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_quantum_d_module_public.novikovCurveDegree
import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.IsSectionClass.degree.api
import HodgeAtoms.Nodes.«def».iritani.seidel_space.correspondence.degree
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.grading.api
import HodgeAtoms.Nodes.«def».iritani.center_substitution.substitution_kernel
import HodgeAtoms.Nodes.change.descendant_bulk_coefficient.api

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- At constant section degree the two parameter exponents are constrained by the
fibre degrees and the bulk weight, independently of word order and parity. -/
theorem seidelSectionCoefficient_homogeneous_of_const_deg {k : ℤ}
    {Y : SmoothProjectiveComplexVariety} [ModObj (T).X Y.over]
    [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (E : SeidelVariety k Y) (d : {a : ℕ // 0 < a} → ℕ)
    (e : {a : ℕ // 0 < a} → BorelCohomologyRing (ComplexPoint Y.over) ℂ)
    (he : ∀ a q, q ≠ d a → (e a) q = 0) (odd : {a : ℕ // 0 < a} → Bool)
    (sec : EquivariantNumericalCurveGroup Y.over) (b : ℤ)
    (hb : ∀ ε, E.IsSectionClass ε sec → novikovCurveDegree E.variety ε = b)
    (p : {a : ℕ // 0 < a} →₀ ℕ) {w₀ wInf : ℤ}
    {a₀ : SeidelFibreCohomology 0 (ComplexPoint Y.over)}
    (ha₀ : a₀ ∈ (seidelFibreGrading 0 (ComplexPoint Y.over)).piece w₀)
    {aInf : SeidelFibreCohomology k (ComplexPoint Y.over)}
    (haInf : aInf ∈ (seidelFibreGrading k (ComplexPoint Y.over)).piece wInf)
    (m : Bool →₀ ℕ) (hm : (seidelSectionCoefficient E e odd sec p a₀ aInf).coeff m ≠ 0) :
    2 * ((m true + m false : ℕ) : ℤ) =
      w₀ - (p.sum fun j c => (c : ℤ) * (2 - (d j : ℤ))) + 4 - b + wInf -
        2 * (TopologicalSpace.dim Y.over.left : ℤ) := by
  classical
  let := seidelFibreAction 0 (ComplexPoint Y.over)
  let f := (MvPolynomial.lcoeff ℂ m : MvPolynomial Bool ℂ →ₗ[ℂ] ℂ).restrictScalars ℚ
  change f (seidelSectionCoefficient E e odd sec p a₀ aInf) ≠ 0 at hm
  unfold seidelSectionCoefficient at hm
  rw [descendantBulkCoefficient_map] at hm
  obtain ⟨word, hw, hne⟩ :=
    exists_evaluate_ne_zero_of_descendantBulkCoefficient_ne_zero _ _ _ hm
  have perm {α : Type} [LinearOrder α] (l s : List α)
      (h : l ∈ s.permutations.toFinset) : l.Perm s :=
    List.mem_permutations.mp (List.mem_toFinset.mp h)
  have hmult : (word : Multiset _) = p.toMultiset :=
    (Multiset.coe_eq_coe.mpr (perm word p.toMultiset.toList hw)).trans
      (Multiset.coe_toList _)
  let wt := fun j => (d j : ℤ)
  have count (l : List {a : ℕ // 0 < a}) :
      (l.map (fun j => 2 - wt j)).sum = 2 * (l.length : ℤ) - (l.map wt).sum := by
    induction l with
    | nil => simp
    | cons j l ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, ih]
      omega
  have total := sum_map_of_toMultiset_eq_int word p (fun j => 2 - wt j) hmult
  rw [count] at total
  have hsign (n : ℕ) : ((torusBorelSign Bool (ComplexPoint Y.over))^[n]) a₀ ∈
      (seidelFibreGrading 0 (ComplexPoint Y.over)).piece w₀ := by
    change _ ∈ (torusBorelGrading Bool (ComplexPoint Y.over)).piece w₀
    rw [torusBorelGrading_piece]
    induction n with
    | zero =>
      rw [← torusBorelGrading_piece]
      exact ha₀
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact torusBorelSign_mem_degree _ _ ih
  let lift := fun j => seidelBulkLift k (ComplexPoint Y.over) (e j)
  let last := seidelGysinInfinity k (ComplexPoint Y.over) aInf
  have tailDeg (l : List {a : ℕ // 0 < a}) :
      List.Forall₂ (fun x t => x ∈ torusBorelDegree Bool (SeidelSpace k (ComplexPoint Y.over)) t)
        (l.map lift ++ [last]) (l.map wt ++ [wInf + 2]) := by
    induction l with
    | nil => exact .cons (seidelGysinInfinity_mem_degree _ _ haInf) .nil
    | cons j l ih => exact .cons (seidelBulkLift_mem_degree _ _ (he j)) ih
  have hd := E.sectionCorrelator_coeff_degree sec b hb _ _
    (List.Forall₂.cons (seidelGysinZero_mem_degree k _ (hsign (word.countP odd)))
      (tailDeg word)) m hne
  simp only [List.sum_cons, List.sum_append, List.sum_nil, List.length_cons, List.length_append,
    List.length_map, List.length_nil, Nat.cast_add, Nat.cast_zero, Nat.cast_one] at hd
  unfold wt at total hd
  omega

end HodgeAtoms
