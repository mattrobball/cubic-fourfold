module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.closed_subscheme_cycle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.projective_coordinate_point
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.standard_projective_comparison
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Mathlib.Algebra.MvPolynomial.Polynomial
public import Mathlib.RingTheory.MvPolynomial.Ideal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_zero_scheme_public.standardProjectivePair_isProper
public import HodgeAtoms.Nodes.«def».proper_degree_of_zero_cycles_public.properDegreeOfZeroCycles
import Mathlib.RingTheory.MvPolynomial

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits MvPolynomial
open TauCeti.AlgebraicGeometry.Chow

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Let `F` be homogeneous of degree three in six variables over `ℂ`, and let the rows of the complex matrices
`M` and `N` span linear subspaces `A ≅ P^a` and `B ≅ P^b` of `P^5`. This is the ideal sheaf on
`P^a × P^b` of the common zero scheme of the four coefficients of `F(s·Mu + t·Nv)` as a binary
form in `(s,t)`, namely `c₀, c₁, c₂, c₃`, where `cₖ` is the coefficient of `s^(3-k) t^k`
for `k = 0,1,2,3` (equivalently the coefficient of `t^k` in `F(Mu + t·Nv)`, which is what is
written below). It is the infimum of the kernels of all points `(u,v)` of `P^a × P^b`, with
values in a complex algebra and given by homogeneous coordinates, at which the four coefficients
vanish; so its closed subscheme is the smallest one through which all such points factor. Each
point is `projectiveCoordinatePoint` carried to `P^a` or `P^b` by the inverse of
`standardProjectiveComparison`. The base field is specialized to `ℂ` (as in `incidence_nonnegative`). -/
@[blueprint "ROOT.nonempty.general_nonrational.line_counts.incidence_zero_scheme"]
noncomputable def incidenceZeroIdeal (a b : ℕ) (F : MvPolynomial (Fin 6) ℂ)
    (hF : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (M : Matrix (Fin (a + 1)) (Fin 6) ℂ) (N : Matrix (Fin (b + 1)) (Fin 6) ℂ) :
    (pullback (standardProjectiveO1 a).1.hom (standardProjectiveO1 b).1.hom).IdealSheafData :=
  ⨅ (A : Type) (_ : CommRing A) (_ : Algebra ℂ A)
    (u : Fin (a + 1) → A) (v : Fin (b + 1) → A)
    (hu : Ideal.span (Set.range u) = ⊤) (hv : Ideal.span (Set.range v) = ⊤)
    (w : (projectiveCoordinatePoint (R := ℂ) u hu ≫ (standardProjectiveComparison a).inv) ≫
        (standardProjectiveO1 a).1.hom =
      (projectiveCoordinatePoint (R := ℂ) v hv ≫ (standardProjectiveComparison b).inv) ≫
        (standardProjectiveO1 b).1.hom)
    (_ : ∀ k : Fin 4,
      (aeval (fun j : Fin 6 =>
          Polynomial.C (∑ i, algebraMap ℂ A (M i j) * u i) +
            Polynomial.C (∑ i, algebraMap ℂ A (N i j) * v i) * Polynomial.X) F :
        Polynomial A).coeff k = 0),
    (pullback.lift (projectiveCoordinatePoint (R := ℂ) u hu ≫ (standardProjectiveComparison a).inv)
      (projectiveCoordinatePoint (R := ℂ) v hv ≫ (standardProjectiveComparison b).inv) w).ker


/-- The degree over `ℂ` of the class in `CH_0(P^a × P^b)` of the zero-cycle `[Z]_0` of the incidence
zero scheme `Z ⊂ P^a × P^b` (with `F` homogeneous of degree three, as in `incidenceZeroIdeal`). When `Z` is finite (e.g. under the hypotheses of `incidence_nonnegative`),
`[Z]_0` is the sum of its closed points with coefficient the length of `O_{Z,x}`, and this integer is
the scheme length of `Z`. For infinite `Z` the degree is defined generally without the local-length
description. -/
noncomputable def incidenceZeroLength (a b : ℕ) (F : MvPolynomial (Fin 6) ℂ)
    (hF : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (M : Matrix (Fin (a + 1)) (Fin 6) ℂ) (N : Matrix (Fin (b + 1)) (Fin 6) ℂ) : ℤ :=
  let W := pullback (standardProjectiveO1 a).1.hom (standardProjectiveO1 b).1.hom
  letI : W.Over (Spec (.of ℂ)) := ⟨pullback.fst _ _ ≫ (standardProjectiveO1 a).1.hom⟩
  haveI : IsProper (W ↘ Spec (.of ℂ)) := standardProjectivePair_isProper a b
  haveI : IsLocallyNoetherian W := LocallyOfFiniteType.isLocallyNoetherian (W ↘ Spec (.of ℂ))
  (Chow.properDegreeOfZeroCycles ℂ W).1
    (cycleClass (Chow.closedSubschemeCycle (incidenceZeroIdeal a b F hF M N).subschemeι (0 : ℤ)))

end HodgeAtoms
