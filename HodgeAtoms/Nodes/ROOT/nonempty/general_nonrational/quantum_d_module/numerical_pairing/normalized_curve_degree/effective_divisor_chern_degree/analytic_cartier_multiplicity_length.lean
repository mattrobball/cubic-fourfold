module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.effective_divisor_chern_degree.analytic_divisor_of_effective_cartier
public import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.AlgebraicGeometry.IdealSheaf.Rank
import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.DimensionFormula
import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Component.Dimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.effective_divisor_chern_degree.analytic_cartier_local_stalk_length
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.effective_divisor_chern_degree.analytic_cartier_stalk_length_sum

@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- The sum of the actual analytic vanishing multiplicities of an effective
Cartier divisor on a smooth connected projective complex curve is the complex
dimension of the actual scheme divisor's global sections. This includes the
empty divisor. This proposition is stated, with its proof left to its own node. -/
@[blueprint "change.f201a0ce027e75e82d26ccca"]
theorem analyticCartierMultiplicityLength
    (C : Over (Spec ↧ℂ)) [SmoothOfRelativeDimension 1 C.hom]
    [IsProjective C.hom] [ConnectedSpace C.left]
    (I : C.left.IdealSheafData) (hI : I.IsEffectiveCartierIdeal) :
    letI : Algebra ℂ Γ(I.subscheme, ⊤) :=
      (((Scheme.ΓSpecIso (.of ℂ)).inv ≫
        (I.subschemeι ≫ C.hom).appTop).hom).toAlgebra
    TauCeti.AlgebraicGeometry.WeilDivisor.degree
      (analyticDivisorOfEffectiveCartier C I hI).val =
        (Module.finrank ℂ Γ(I.subscheme, ⊤) : ℤ) := by
  classical
  let alg : Algebra ℂ Γ(I.subscheme, ⊤) :=
    (((Scheme.ΓSpecIso (.of ℂ)).inv ≫
      (I.subschemeι ≫ C.hom).appTop).hom).toAlgebra
  change TauCeti.AlgebraicGeometry.WeilDivisor.degree
      (analyticDivisorOfEffectiveCartier C I hI).val =
    (Module.finrank ℂ Γ(I.subscheme, ⊤) : ℤ)
  -- Same local generators the analytic divisor chooses from `hI`.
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
  have hval :
      (analyticDivisorOfEffectiveCartier C I hI).val =
        Finsupp.ofSupportFinite m
          (analyticCartierSupportFinite C I U g hpU hg hIg).1 := by
    unfold analyticDivisorOfEffectiveCartier
    rfl
  have hdeg :
      TauCeti.AlgebraicGeometry.WeilDivisor.degree
        (analyticDivisorOfEffectiveCartier C I hI).val =
      ∑ p ∈ (Finsupp.ofSupportFinite m
        (analyticCartierSupportFinite C I U g hpU hg hIg).1).support, m p := by
    rw [hval, TauCeti.AlgebraicGeometry.WeilDivisor.degree_apply]
    refine Finset.sum_congr rfl ?_
    intro p _
    exact congrArg (fun f : ComplexPoint C → ℤ => f p) Finsupp.ofSupportFinite_coe
  -- Global sections of the scheme divisor have dimension equal to the sum of
  -- stalk colengths. The analytic degree is the same sum once each colength
  -- equals the analytic order of the chosen local equation.
  have hsum_eq :
      (∑ p ∈ (Finsupp.ofSupportFinite m
          (analyticCartierSupportFinite C I U g hpU hg hIg).1).support, m p) =
        (Module.finrank ℂ Γ(I.subscheme, ⊤) : ℤ) := by
    let S := (Finsupp.ofSupportFinite m
      (analyticCartierSupportFinite C I U g hpU hg hIg).1).support
    change (∑ p ∈ S, m p) = (Module.finrank ℂ Γ(I.subscheme, ⊤) : ℤ)
    have hpoint (p : ComplexPoint C) :
        m p =
          ((Module.length (C.left.presheaf.stalk p.underlying)
            (C.left.presheaf.stalk p.underlying ⧸
              (Scheme.IdealSheafData.stalkIdeal I.subschemeι.ker) p.underlying)).toNat : ℤ) := by
      dsimp [m]
      exact analyticCartierLocalStalkLength_localChart C I hI p (U p) (g p)
        (hpU p) (hg p) (hIg p)
    have hS : ∀ p : ComplexPoint C,
        (Module.length (C.left.presheaf.stalk p.underlying)
          (C.left.presheaf.stalk p.underlying ⧸
            (Scheme.IdealSheafData.stalkIdeal I.subschemeι.ker) p.underlying)).toNat ≠ 0 → p ∈ S := by
      intro p hp
      have hm : m p ≠ 0 := by
        rw [hpoint p]
        exact_mod_cast hp
      simpa [S, Finsupp.mem_support_iff, Finsupp.ofSupportFinite_coe] using hm
    calc
      (∑ p ∈ S, m p) =
          ∑ p ∈ S,
            ((Module.length (C.left.presheaf.stalk p.underlying)
              (C.left.presheaf.stalk p.underlying ⧸
                (Scheme.IdealSheafData.stalkIdeal I.subschemeι.ker) p.underlying)).toNat : ℤ) := by
        apply Finset.sum_congr rfl
        intro p hp
        exact hpoint p
      _ = (Module.finrank ℂ Γ(I.subscheme, ⊤) : ℤ) :=
        analyticCartierStalkLengthSum C I hI S hS
  exact hdeg.trans hsum_eq

end HodgeAtoms
