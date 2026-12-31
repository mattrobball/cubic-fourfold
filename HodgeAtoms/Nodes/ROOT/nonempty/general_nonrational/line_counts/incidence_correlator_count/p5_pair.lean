module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.standard_projective_comparison
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.p5_pair_public.p5Pair
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.Algebra.MvPolynomial.Nilpotent
public import Mathlib.Algebra.Polynomial.GroupRingAction
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Order.SuccPred.Int
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
public import Mathlib.RingTheory.Smooth.StandardSmooth
public import Mathlib.Topology.AlexandrovDiscrete
public import Mathlib.Topology.Sheaves.Abelian

/-! The fixed data shared by the incidence correlator count: `ℙ⁵_ℂ × ℙ⁵_ℂ`, its off-diagonal open
`(ℙ⁵ × ℙ⁵) ∖ Δ`, the comparison with the product of standard projective spaces, the two pulled-back
`𝒪(1)` line bundles on the off-diagonal, and the coefficients of `F(x + t y)`. -/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory Limits
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms.LineIncidence

attribute [local instance] MvPolynomial.gradedAlgebra















/-- The product of two copies of the standard projective space `Proj ℂ[v₀, …, v₅]` over `Spec ℂ`. -/
abbrev w55 : Scheme.{0} := pullback (standardProjectiveO1 5).1.hom (standardProjectiveO1 5).1.hom

/-- The standard comparison `Proj ℂ[v₀, …, v₅] ≅ ℙ⁵` lies over `Spec ℂ`. -/
lemma standardProjectiveComparison_hom_toBase :
    (standardProjectiveComparison 5).hom ≫ P5.toBase = (standardProjectiveO1 5).1.hom := by
  have h1 : (standardProjectiveComparison 5).hom ≫ P5.toBase =
      Proj.projToSpec (Fin 6) ℂ := IsPullback.isoPullback_hom_fst _
  have hProj : (standardProjectiveO1 5).1.hom = Proj.projToSpec (Fin 6) ℂ := by
    change Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) = _
    rw [Proj.toSpecCoeff_def]
    rfl
  exact h1.trans hProj.symm

/-- The comparison isomorphism (as a morphism) from the product of standard projective spaces to
`ℙ⁵ × ℙ⁵`, the product of the two standard comparisons. -/
def w55ToP5Pair : w55 ⟶ p5Pair :=
  pullback.map (standardProjectiveO1 5).1.hom (standardProjectiveO1 5).1.hom P5.toBase P5.toBase
    (standardProjectiveComparison 5).hom
    (standardProjectiveComparison 5).hom (𝟙 _)
    (by rw [Category.comp_id, standardProjectiveComparison_hom_toBase])
    (by rw [Category.comp_id, standardProjectiveComparison_hom_toBase])

/-- The comparison `w55ToP5Pair` is an isomorphism. -/
instance w55ToP5Pair_isIso : IsIso w55ToP5Pair := by
  have hcmp := standardProjectiveComparison_hom_toBase
  let invW : p5Pair ⟶ w55 :=
    pullback.map P5.toBase P5.toBase (standardProjectiveO1 5).1.hom (standardProjectiveO1 5).1.hom
      (standardProjectiveComparison 5).inv (standardProjectiveComparison 5).inv
      (𝟙 _)
      (by rw [Category.comp_id, ← hcmp, ← Category.assoc, Iso.inv_hom_id, Category.id_comp])
      (by rw [Category.comp_id, ← hcmp, ← Category.assoc, Iso.inv_hom_id, Category.id_comp])
  exact ⟨⟨invW, by apply pullback.hom_ext <;> simp [w55ToP5Pair, invW],
    by apply pullback.hom_ext <;> simp [w55ToP5Pair, invW]⟩⟩

/-- The open immersion `(ℙ⁵ × ℙ⁵) ∖ Δ ⟶ Proj ℂ[v] × Proj ℂ[v]`. -/
def p5IncToW55 : p5Inc ⟶ w55 := p5OffDiagonal.ι ≫ inv w55ToP5Pair

/-- The first projection `(ℙ⁵ × ℙ⁵) ∖ Δ ⟶ Proj ℂ[v₀, …, v₅]`. -/
def p5IncFst : p5Inc ⟶ (standardProjectiveO1 5).1.left := p5IncToW55 ≫ pullback.fst _ _

/-- The second projection `(ℙ⁵ × ℙ⁵) ∖ Δ ⟶ Proj ℂ[v₀, …, v₅]`. -/
def p5IncSnd : p5Inc ⟶ (standardProjectiveO1 5).1.left := p5IncToW55 ≫ pullback.snd _ _

/-- The line bundle `pr₁^* 𝒪(1)` on `(ℙ⁵ × ℙ⁵) ∖ Δ`. -/
def p5IncO1Fst : InvertibleSheaf p5Inc :=
  (InvertibleSheaf.pullback p5IncFst).obj (standardProjectiveO1 5).2

/-- The line bundle `pr₂^* 𝒪(1)` on `(ℙ⁵ × ℙ⁵) ∖ Δ`. -/
def p5IncO1Snd : InvertibleSheaf p5Inc :=
  (InvertibleSheaf.pullback p5IncSnd).obj (standardProjectiveO1 5).2

/-- For a form `F` in six variables, `lineCoeff F k` is the coefficient of `t ^ k` in
`F(x + t y)`, a bihomogeneous polynomial of bidegree `(3 - k, k)` when `F` is a cubic. -/
def lineCoeff (F : MvPolynomial (Fin 6) ℂ) (k : ℕ) : MvPolynomial (Fin 6 ⊕ Fin 6) ℂ :=
  (MvPolynomial.eval₂ (Polynomial.C.comp MvPolynomial.C)
    (fun r => Polynomial.C (MvPolynomial.X (Sum.inl r)) +
      Polynomial.C (MvPolynomial.X (Sum.inr r)) * Polynomial.X) F).coeff k

end HodgeAtoms.LineIncidence

end
