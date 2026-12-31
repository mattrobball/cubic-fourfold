module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.IsSectionClass
import all HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.IsSectionClass
import HodgeAtoms.Nodes.«def».iritani.seidel_space.pairing.perfect

public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.grading
public import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_quantum_d_module_public.novikovCurveDegree
public import Mathlib.Data.List.Forall2
import HodgeAtoms.Nodes.«def».iritani.seidel_space.correspondence.degree
import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.seidelVariety_dim_eq.api
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.value.api
import Mathlib.Algebra.BigOperators.Fin

public section

open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms

/-- A common Novikov degree determines the parameter degree of every nonzero
coefficient of the section correlator of a homogeneous list. -/
theorem SeidelVariety.sectionCorrelator_coeff_degree {k : ℤ} {Y : SmoothProjectiveComplexVariety}
    [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (E : SeidelVariety k Y) (sec : EquivariantNumericalCurveGroup Y.over) (b : ℤ)
    (hb : ∀ ε, E.IsSectionClass ε sec → novikovCurveDegree E.variety ε = b)
    (v : List (torusBorelCohomology Bool (SeidelSpace k (ComplexPoint Y.over))))
    (ds : List ℤ)
    (hv : List.Forall₂ (fun x d => x ∈ torusBorelDegree Bool
      (SeidelSpace k (ComplexPoint Y.over)) d) v ds)
    (m : Bool →₀ ℕ) (hm : (E.sectionCorrelator sec v).coeff m ≠ 0) :
    2 * ((m true + m false : ℕ) : ℤ) =
      ds.sum - 2 * (TopologicalSpace.dim Y.over.left : ℤ) - b - 2 * (v.length : ℤ) + 4 := by
  classical
  let := E.action
  let := E.pointsAction
  let := E.pointsAction_continuousSMul
  let u := fun i => E.classes (v.get i)
  let term (ε : effectiveNumericalCurveClasses E.variety.structureMap) :=
    if E.IsSectionClass ε sec then
      torusGromovWitten E.variety E.isLoopTorusAction v.length ε u else 0
  change (MvPolynomial.lcoeff ℂ m : MvPolynomial Bool ℂ →ₗ[ℂ] ℂ) (∑ᶠ ε, term ε) ≠ 0 at hm
  have hfin : Function.HasFiniteSupport term := by
    by_contra hn
    exact hm (by rw [finsum_of_not_hasFiniteSupport hn, map_zero])
  rw [map_finsum _ hfin] at hm
  obtain ⟨ε, hε⟩ : ∃ ε, (term ε).coeff m ≠ 0 := by
    by_contra! hall
    exact hm (finsum_eq_zero_of_forall_eq_zero hall)
  have hs : E.IsSectionClass ε sec := by
    by_contra hn
    exact hε (by simp [term, hn])
  unfold term at hε
  rw [ite_eq_left hs] at hε
  let d (i : Fin v.length) := ds.get ⟨i.val, by rw [← hv.length_eq]; exact i.isLt⟩
  have hu (i : Fin v.length) :
      u i ∈ torusBorelDegree Bool (ComplexPoint E.variety.over) (d i) :=
    E.classes_mem_degree (hv.get i.isLt (by rw [← hv.length_eq]; exact i.isLt))
  have hn (i : Fin v.length) : 0 ≤ d i := by
    by_contra! hneg
    have hz : u i = 0 := by
      ext n q
      exact (torusBorelDegree_mem_iff _ _).mp (hu i) n q (by omega)
    have hh := torusGromovWitten_smul E.variety E.isLoopTorusAction v.length ε u i 0
    have hslot : (torusBorelParameterHom Bool (ComplexPoint E.variety.over) 0).val * u i =
        u i := by rw [hz, mul_zero]
    rw [hslot, Function.update_eq_self, zero_mul] at hh
    exact hε (by simp [hh])
  have hnat (i : Fin v.length) : ((d i).toNat : ℤ) = d i := Int.toNat_of_nonneg (hn i)
  have hdeg := isTorusGromovWittenValue_coeff_degree E.variety v.length ε u
    (fun i => (d i).toNat) (fun i => by rw [hnat]; exact hu i) _
    (isTorusGromovWittenValue_torusGromovWitten E.variety E.isLoopTorusAction v.length ε u) m hε
  have hlist : List.ofFn d = ds := by
    apply List.ext_getElem (by rw [List.length_ofFn, hv.length_eq])
    intro i hi _
    rw [List.getElem_ofFn]
    rfl
  have hsum : ∑ i, d i = ds.sum := by rw [← List.sum_ofFn, hlist]
  simp only [hnat, hsum, hb ε hs, E.dim_eq, Nat.cast_add, Nat.cast_one] at hdeg
  omega

end HodgeAtoms
