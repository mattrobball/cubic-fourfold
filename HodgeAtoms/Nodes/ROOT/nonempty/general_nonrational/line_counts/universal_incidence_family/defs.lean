module

public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Hironaka.Algebra.Proj.BaseChange
public import HodgeAtoms.Nodes.def.concept.stable_map_polarization.data_leaf1
public import HodgeAtoms.Nodes.def.concept.stable_map_polarization.data_leaf1.api

public section

open AlgebraicGeometry CategoryTheory Limits MvPolynomial

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

noncomputable section

/-- Index set for the entries of the pair of matrices `(M, N)` (sizes `(a+1) × 6` and
`(b+1) × 6`). -/
abbrev ParamIdx (a b : ℕ) := (Fin (a + 1) × Fin 6) ⊕ (Fin (b + 1) × Fin 6)

/-- The polynomial ring on the matrix entries: the coordinate ring of the parameter space. -/
abbrev paramRing (a b : ℕ) := MvPolynomial (ParamIdx a b) ℂ

/-- The parameter space `Spec (MvPolynomial (ParamIdx a b) ℂ)` of pairs of matrices. -/
abbrev paramBase (a b : ℕ) : Scheme.{0} := Spec (CommRingCat.of (paramRing a b))

/-- The product of the two standard complex projective spaces `ℙ^a × ℙ^b`. -/
abbrev projPair (a b : ℕ) : Scheme.{0} :=
  pullback (standardProjectiveO1 a).1.hom (standardProjectiveO1 b).1.hom

/-- Structure morphism `ℙ^a × ℙ^b ⟶ Spec ℂ`. -/
abbrev projPairToBase (a b : ℕ) : projPair a b ⟶ Spec (CommRingCat.of ℂ) :=
  pullback.fst (standardProjectiveO1 a).1.hom (standardProjectiveO1 b).1.hom ≫
    (standardProjectiveO1 a).1.hom

/-- The ambient space `W = (ℙ^a × ℙ^b) ×_{Spec ℂ} Spec (MvPolynomial I' ℂ)`. -/
abbrev univAmbient (a b : ℕ) : Scheme.{0} :=
  pullback (projPairToBase a b)
    (Spec.map (CommRingCat.ofHom (algebraMap ℂ (paramRing a b))))

/-- Projection `W ⟶ ℙ^a × ℙ^b`. -/
abbrev univAmbientToProjPair (a b : ℕ) : univAmbient a b ⟶ projPair a b :=
  pullback.fst _ _

/-- Projection `W ⟶ Spec (MvPolynomial I' ℂ)`. -/
abbrev univAmbientToBase (a b : ℕ) : univAmbient a b ⟶ paramBase a b :=
  pullback.snd _ _

end

end HodgeAtoms
