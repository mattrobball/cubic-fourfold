module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
public import TauCeti.AlgebraicGeometry.LineBundle.Dual
public import TauCeti.Topology.VectorBundle.Orientation.Complex.Basic
public import TauCeti.Topology.VectorBundle.RestrictScalars
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.Analysis.Analytic.Order
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.effective_divisor_chern_degree.analytic_divisor_of_effective_cartier
public import HodgeAtoms.Nodes.«def».general_analytic_line_bundle_of_invertible_sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.effective_divisor_chern_degree.pairing.section_index.analytic_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.effective_divisor_chern_degree.pairing.section_index.zero_index
public import Mathlib.Data.Finsupp.Interval

public section

open AlgebraicGeometry CategoryTheory

attribute [local instance 10000] NormedSpace.complexToReal

namespace HodgeAtoms

/-- The analytified dual ideal line bundle of an effective Cartier ideal on a smooth connected
projective complex curve admits a continuous section with finitely many zeros, together with
ℝ-linear local trivializations near each zero that carry the complex bundle orientation to
`Complex.basisOneI.orientation`, such that the local coordinate function in the holomorphic
chart at each zero is complex-analytic and the sum of its analytic zero orders equals the degree
of the analytic divisor of the ideal. -/
@[blueprint "effective_divisor_section_index"]
theorem effectiveDivisorSectionIndex
    (C : Over (Spec ↧ℂ)) [SmoothOfRelativeDimension 1 C.hom]
    [IsProjective C.hom] [ConnectedSpace C.left]
    (I : C.left.IdealSheafData) (hI : I.IsEffectiveCartierIdeal) :
    let hCartier : I.IsEffectiveCartier :=
      (I.isEffectiveCartier_iff).2 (fun x => by
        obtain ⟨U, hx, g, hg, hIg⟩ := hI x
        refine ⟨U, hx, g, ?_, hIg⟩
        rw [isSMulRegular_iff_right_eq_zero_of_smul]
        intro y hy
        exact (mem_nonZeroDivisors_iff.mp hg).1 y (by simpa [smul_eq_mul] using hy))
    let D := analyticDivisorOfEffectiveCartier C I hI
    let Z := generalAnalyticLineBundle C hCartier.toInvertibleSheaf.dual
    letI : ∀ x : ComplexPoint C, Module ℝ (Z.Fiber x) := fun _ => inferInstanceAs (Module ℝ ℂ)
    letI : ∀ x : ComplexPoint C, IsScalarTower ℝ ℂ (Z.Fiber x) :=
      fun _ => inferInstanceAs (IsScalarTower ℝ ℂ ℂ)
    letI : VectorBundle ℝ ℂ Z.Fiber := VectorBundle.restrictScalars ℝ ℂ ℂ Z.Fiber
    let o : TauCeti.VectorBundleOrientation ℂ Z.Fiber (Fin (1 + 1)) :=
      (TauCeti.VectorBundleOrientation.complex ℂ Z.Fiber).reindex
        (finCongr (by simp : 2 * Module.finrank ℂ ℂ = 1 + 1))
    let e1 : (Fin 1 → ℂ) ≃L[ℂ] ℂ := ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ
    let φ : ComplexPoint C → OpenPartialHomeomorph (ComplexPoint C) ℂ :=
      fun z => (ComplexPoint.localChart C 1 z).trans
        (e1.toHomeomorph.transOpenPartialHomeomorph (OpenPartialHomeomorph.refl ℂ))
    ∃ (s : (x : ComplexPoint C) → Z.Fiber x)
      (hs : Continuous fun x : ComplexPoint C => (⟨x, s x⟩ : Bundle.TotalSpace ℂ Z.Fiber))
      (hZfin : {x | s x = 0}.Finite)
      (e : ComplexPoint C → Bundle.Trivialization ℂ (Bundle.TotalSpace.proj (F := ℂ) (E := Z.Fiber)))
      (_ : ∀ z, (e z).IsLinear ℝ),
      (∀ z, s z = 0 → z ∈ (φ z).source) ∧
      (∀ z, s z = 0 → z ∈ (e z).baseSet) ∧
      (∀ z, s z = 0 → ∀ᶠ x in nhds z, ∀ hx : x ∈ (e z).baseSet,
        (e z).mapOrientation (Fin (1 + 1)) hx (o x) = Complex.basisOneI.orientation) ∧
      (∀ z, s z = 0 → AnalyticAt ℂ (fun y => (e z ⟨(φ z).symm y, s ((φ z).symm y)⟩).2) (φ z z)) ∧
      (∑ z ∈ hZfin.toFinset,
        (analyticOrderNatAt (fun y => (e z ⟨(φ z).symm y, s ((φ z).symm y)⟩).2) (φ z z) : ℤ) =
      TauCeti.AlgebraicGeometry.WeilDivisor.degree D.val) := by
  classical
  let hCartier : I.IsEffectiveCartier :=
    (I.isEffectiveCartier_iff).2 (fun x => by
      obtain ⟨U, hx, g, hg, hIg⟩ := hI x
      refine ⟨U, hx, g, ?_, hIg⟩
      rw [isSMulRegular_iff_right_eq_zero_of_smul]
      intro y hy
      exact (mem_nonZeroDivisors_iff.mp hg).1 y (by simpa [smul_eq_mul] using hy))
  let D := analyticDivisorOfEffectiveCartier C I hI
  let e1 : (Fin 1 → ℂ) ≃L[ℂ] ℂ := ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ
  let φ : ComplexPoint C → OpenPartialHomeomorph (ComplexPoint C) ℂ :=
    fun z => (ComplexPoint.localChart C 1 z).trans
      (e1.toHomeomorph.transOpenPartialHomeomorph (OpenPartialHomeomorph.refl ℂ))
  rcases effectiveDivisorSectionAnalyticData C I hI with
    ⟨s, _hs, hZfin, e, heLinear, hzφ, hze, ho, hA, hzeros, horders⟩
  refine ⟨s, _hs, hZfin, e, heLinear, hzφ, hze, ho, hA, ?_⟩
  calc
    (∑ z ∈ hZfin.toFinset,
        (analyticOrderNatAt
          (fun y => (e z ⟨(φ z).symm y, s ((φ z).symm y)⟩).2) (φ z z) : ℤ)) =
      ∑ z ∈ D.val.support, D.val z :=
        effectiveDivisorSectionZeroIndex D.val hZfin.toFinset
          (fun z => (analyticOrderNatAt
            (fun y => (e z ⟨(φ z).symm y, s ((φ z).symm y)⟩).2) (φ z z) : ℤ)) hzeros horders
    _ = TauCeti.AlgebraicGeometry.WeilDivisor.degree D.val := by
      rw [TauCeti.AlgebraicGeometry.WeilDivisor.degree_apply]

end HodgeAtoms
