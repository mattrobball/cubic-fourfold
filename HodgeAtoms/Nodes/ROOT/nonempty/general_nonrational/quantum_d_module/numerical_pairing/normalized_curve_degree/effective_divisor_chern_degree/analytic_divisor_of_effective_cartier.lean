module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Order.Monoid.Submonoid
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.effective_divisor_chern_degree.analytic_cartier_support_finite

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- The finite effective analytic Weil divisor of an actual effective Cartier
ideal on a smooth connected projective complex curve. Each coefficient is the
analytic order of an evaluated regular local generator in the existing algebraic
coordinate chart. The local generators are chosen from `hI` itself.
Only the finite-support proof is supplied by the separately owned proposition;
all points, equations, evaluations and coefficients are native data. -/
@[blueprint "change.b2381b29614545c4db8cc843"]
noncomputable def analyticDivisorOfEffectiveCartier
    (C : Over (Spec ↧ℂ)) [SmoothOfRelativeDimension 1 C.hom]
    [IsProjective C.hom] [ConnectedSpace C.left]
    (I : C.left.IdealSheafData) (hI : I.IsEffectiveCartierIdeal) :
    AddSubmonoid.nonneg (TauCeti.AlgebraicGeometry.WeilDivisor (ComplexPoint C)) := by
  classical
  let U : ComplexPoint C → C.left.affineOpens := fun p => (hI p.underlying).choose
  let g : ∀ p : ComplexPoint C, Γ(C.left, U p) :=
    fun p => (hI p.underlying).choose_spec.2.choose
  have hpU : ∀ p : ComplexPoint C, p.underlying ∈ (U p).1 :=
    fun p => (hI p.underlying).choose_spec.1
  have hg : ∀ p : ComplexPoint C, g p ∈ nonZeroDivisors Γ(C.left, U p) :=
    fun p => (hI p.underlying).choose_spec.2.choose_spec.1
  have hIg : ∀ p : ComplexPoint C, I.ideal (U p) = Ideal.span {g p} :=
    fun p => (hI p.underlying).choose_spec.2.choose_spec.2
  let m : ComplexPoint C → ℤ := fun p =>
    (analyticOrderNatAt
      (fun z : ℂ => Point.evaluate (U p).1 (g p)
        ((ComplexPoint.localChart C 1 p).symm (fun _ => z)))
      (ComplexPoint.localChart C 1 p p 0) : ℤ)
  refine ⟨Finsupp.ofSupportFinite m
    (analyticCartierSupportFinite C I U g hpU hg hIg).1, ?_⟩
  rw [AddSubmonoid.mem_nonneg, TauCeti.AlgebraicGeometry.WeilDivisor.nonneg_iff]
  intro p
  change 0 ≤ (Finsupp.ofSupportFinite m _ : ComplexPoint C → ℤ) p
  rw [Finsupp.ofSupportFinite_coe]
  exact Int.natCast_nonneg _

end HodgeAtoms
