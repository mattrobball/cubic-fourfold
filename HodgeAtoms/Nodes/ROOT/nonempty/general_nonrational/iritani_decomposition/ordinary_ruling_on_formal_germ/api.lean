module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.ordinary_ruling_on_formal_germ
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.ordinary_ruling_on_formal_germ

public noncomputable section

open scoped BigOperators
open Filter
open HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.zero_origin_inverse

namespace HodgeAtoms

/-- Unfolding characterization of `OrdinaryRulingAtCoefficients`. -/
@[blueprint "ordinary_ruling_at_coefficients_iff"]
theorem ordinaryRulingAtCoefficients_iff
    {K A : Type*} [CommRing K] [Ring A] [Algebra K A]
    [SupercommutativeRing A] [TopologicalSpace A] [IsTopologicalRing A] [T2Space A]
    {ι : Type*} [Fintype ι] [LinearOrder ι]
    (unitIndex : ι) (degree : ι → ℕ) (dim : ℕ)
    (dualBasis : (ι → K) ≃ₗ[K] (ι → K))
    (F : ((ℕ ×ₗ ι) →₀ ℕ) → A) :
    OrdinaryRulingAtCoefficients unitIndex degree dim dualBasis F ↔
      (by
        classical
        let grading := SupercommutativeRing.grading (A := A)
        letI : GradedRing grading := SupercommutativeRing.graded (A := A)
        let Index := ℕ ×ₗ ι
        let Series := (Index →₀ ℕ) → A
        let Loop := ℤ → ι → A
        let signDegree (a : ι) : ZMod 2 := degree a
        let coordWeight (j : Index) : ℤ := 2 - degree j.2 - 2 * (j.1 : ℤ)
        let oddOrder (m : Index →₀ ℕ) : ℕ := m.sum fun j e => (signDegree j.2).val * e
        let valid (m : Index →₀ ℕ) : Prop :=
          ∀ j : Index, signDegree j.2 = 1 → m j ≤ 1
        let D (j : Index) (f : Series) : Series := fun m =>
          let next := m + Finsupp.single j 1
          if valid next then
            let exponent := (signDegree j.2).val *
              m.sum (fun l e => if l < j then (signDegree l.2).val * e else 0)
            (-1 : A) ^ exponent * (m j + 1 : ℕ) * f next
          else 0
        let term (f : Series) (t : Loop) (m : Index →₀ ℕ) : A :=
          f m * ((m.support.sort (· ≤ ·)).map fun j => t j.1 j.2 ^ m j).prod
        let eval (f : Series) (t : Loop) : A := ∑' m, term f t m
        let z : Loop → Loop := fun v n a => v (n - 1) a
        let unit : Loop := fun n a => if n = 0 ∧ a = unitIndex then 1 else 0
        let ofWeight (w : ℤ × ZMod 2) (v : Loop) : Prop :=
          ∀ n a, v n a ∈ grading (w.1 - degree a - 2 * n, w.2 - signDegree a)
        let completed (v : Loop) : Prop :=
          (∀ U ∈ nhds (0 : A), {j : ℤ × ι | v j.1 j.2 ∉ U}.Finite) ∧
          (∃ W : Finset (ℤ × ZMod 2), ∀ n a, v n a ∈
            ⨆ w ∈ W, grading (w.1 - degree a - 2 * n, w.2 - signDegree a))
        let small : Loop → Prop := fun v => ∀ n a, IsTopologicallyNilpotent (v n a)
        let pos : Loop → Loop := fun v n a => if n < 0 then 0 else v n a
        let P : Set Loop := {v | completed v ∧ pos v = v}
        let displacements : Set Loop := {t ∈ P | ofWeight (2, 0) t ∧ small t}
        let primaries : Set Loop := {τ ∈ displacements | ∀ n ≠ 0, ∀ a, τ n a = 0}
        let units : Set Loop := {v ∈ P | ofWeight (0, 0) v ∧ small (v - unit)}
        let residue (f : Index → A) : Loop := fun n b =>
          if n < 0 then
            let k := (-n - 1).toNat
            ∑ a, algebraMap K A (dualBasis (Pi.single a 1) b) *
              (-1 : A) ^ (k + (signDegree a).val) * f (k, a)
          else 0
        let gradient (t : Loop) : Loop := residue fun j => eval (D j F) t
        let graph (t : Loop) : Loop := z unit + t + gradient t
        let second (t : Loop) (l : Index) : Loop := residue fun j => eval (D l (D j F)) t
        let hessTerm (t v : Loop) (n : ℤ) (a : ι) (l : Index) : A :=
          v l.1 l.2 * second t l n a
        let tangent (t v : Loop) : Loop :=
          v + fun n a => ∑' l, hessTerm t v n a l
        let solutionTerm (τ v : Loop) (n : ℤ) (a : ι) (l : Index) : A :=
          v l.1 l.2 * second τ (0, l.2) (n - l.1) a
        let M (τ v : Loop) : Loop :=
          v + fun n a => ∑' l, solutionTerm τ v n a l
        exact
          (∀ c : K, algebraMap K A c ∈ grading (0, 0)) ∧
          degree unitIndex = 0 ∧
          (∀ a b, dualBasis (Pi.single a 1) b ≠ 0 → degree a + degree b = 2 * dim) ∧
          (∀ a b, dualBasis (Pi.single a 1) b =
            (-1 : K) ^ ((signDegree a).val * (signDegree b).val) * dualBasis (Pi.single b 1) a) ∧
          (∀ m, F m ∈ grading (6 - 2 * (dim : ℤ) -
            m.sum (fun j e => (e : ℤ) * coordWeight j), 0)) ∧
          (∀ m, (¬ valid m ∨ Odd (oddOrder m)) → F m = 0) ∧
          (∀ m, m.sum (fun _ e => e) < 3 → IsTopologicallyNilpotent (F m)) ∧
          (∀ t ∈ displacements,
            Summable (term F t) ∧ (∀ j, Summable (term (D j F) t)) ∧
            (∀ j l, Summable (term (D l (D j F)) t)) ∧
            completed (graph t) ∧ ofWeight (2, 0) (graph t) ∧
            (∀ v ∈ P, (∀ n a, Summable (hessTerm t v n a)) ∧ completed (tangent t v))) ∧
          (∀ τ ∈ primaries,
            (∀ v ∈ P, (∀ n a, Summable (solutionTerm τ v n a)) ∧ completed (M τ v)) ∧
            z (M τ unit) = graph τ ∧
            ∀ v ∈ P, ∃ w ∈ P, z (M τ v) = M τ w) ∧
          (∀ τ ∈ primaries, ∀ v ∈ units,
            let x := z (M τ v)
            let t := pos x - z unit
            t ∈ displacements ∧ x = graph t ∧ tangent t '' P = M τ '' P) ∧
          (∀ t ∈ displacements,
            ∃! p : primaries × units, graph t = z (M p.1.1 p.2.1))) :=
  Iff.rfl

/-- Unfolding characterization of `OrdinaryRulingOnFormalGerm`. -/
@[blueprint "ordinary_ruling_on_formal_germ_iff"]
theorem ordinaryRulingOnFormalGerm_iff
    {K : Type*} {R : Type u} [CommRing K] [Ring R] [Algebra K R]
    [SupercommutativeRing R] [UniformSpace R] [IsUniformAddGroup R]
    [IsTopologicalRing R] [T2Space R]
    {ι : Type*} [Fintype ι] [LinearOrder ι]
    (unitIndex : ι) (degree : ι → ℕ) (dim : ℕ)
    (dualBasis : (ι → K) ≃ₗ[K] (ι → K))
    (F : ((ℕ ×ₗ ι) →₀ ℕ) → R) :
    OrdinaryRulingOnFormalGerm unitIndex degree dim dualBasis F ↔
      (by
        let admissible (A : Type u) [Ring A] [Algebra K A] [SupercommutativeRing A]
            [UniformSpace A] : Prop :=
          let grading := SupercommutativeRing.grading (A := A)
          letI : GradedRing grading := SupercommutativeRing.graded (A := A)
          (∀ U ∈ nhds (0 : A), ∃ I : Ideal A, I.IsTwoSided ∧ I.IsHomogeneous grading ∧
            IsOpen (I : Set A) ∧ (I : Set A) ⊆ U) ∧
          (∀ w, IsComplete (grading w : Set A)) ∧
          (∀ c : K, algebraMap K A c ∈ grading (0, 0)) ∧
          (∀ w x, x ∈ grading (w, 1) → x * x = 0)
        exact admissible R ∧
          ∀ (A : Type u) [Ring A] [Algebra K A] [SupercommutativeRing A]
            [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A] [T2Space A],
            admissible A →
            ∀ f : R →A[K] A,
              (∀ w r, r ∈ SupercommutativeRing.grading (A := R) w →
                f r ∈ SupercommutativeRing.grading (A := A) w) →
              OrdinaryRulingAtCoefficients unitIndex degree dim dualBasis (fun m => f (F m))) :=
  Iff.rfl

end HodgeAtoms
