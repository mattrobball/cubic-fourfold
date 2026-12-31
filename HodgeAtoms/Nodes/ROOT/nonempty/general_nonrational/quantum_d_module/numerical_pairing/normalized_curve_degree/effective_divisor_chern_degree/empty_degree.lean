module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.effective_divisor_chern_degree.analytic_divisor_of_effective_cartier

public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- The analytic divisor of the unit ideal has degree zero. -/
@[blueprint "effective_divisor_empty_degree"]
theorem effectiveDivisorEmptyDegree
    (C : Over (Spec ↧ℂ)) [SmoothOfRelativeDimension 1 C.hom]
    [IsProjective C.hom] [ConnectedSpace C.left]
    (I : C.left.IdealSheafData) (hI : I.IsEffectiveCartierIdeal) :
    let D := analyticDivisorOfEffectiveCartier C I hI
    I = ⊤ → TauCeti.AlgebraicGeometry.WeilDivisor.degree D.val = 0 := by
  intro D hTop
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
  have hfin := analyticCartierSupportFinite C I U g hpU hg hIg
  have hempty : ∀ p : ComplexPoint C, p.underlying ∉ I.support := by
    intro p
    rw [hTop, Scheme.IdealSheafData.support_top]
    intro hp
    rw [← SetLike.mem_coe, TopologicalSpace.Closeds.coe_bot] at hp
    exact hp.elim
  let m : ComplexPoint C → ℤ := fun p =>
    (analyticOrderNatAt
      (fun z : ℂ => Point.evaluate (U p).1 (g p)
        ((ComplexPoint.localChart C 1 p).symm (fun _ => z)))
      (ComplexPoint.localChart C 1 p p 0) : ℤ)
  have hm0 : ∀ p, m p = 0 := by
    intro p
    have hnot : p ∉ Function.support m := by
      rw [hfin.2.1]
      simpa using hempty p
    simpa [Function.mem_support] using hnot
  have hzero : D.val = 0 := by
    apply TauCeti.AlgebraicGeometry.WeilDivisor.ext
    intro p
    rw [TauCeti.AlgebraicGeometry.WeilDivisor.coeff_zero]
    have hm : TauCeti.AlgebraicGeometry.WeilDivisor.coeff D.val p = m p := by
      change (Finsupp.ofSupportFinite m (hfin.1) : ComplexPoint C → ℤ) p = m p
      rw [Finsupp.ofSupportFinite_coe]
    rw [hm, hm0]
  rw [hzero]
  exact map_zero _

end HodgeAtoms
