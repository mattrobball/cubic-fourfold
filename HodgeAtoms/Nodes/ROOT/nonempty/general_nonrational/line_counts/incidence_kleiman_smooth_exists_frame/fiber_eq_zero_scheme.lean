module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_zero_scheme
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_zero_scheme.ideal_bound.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_kleiman_smooth_exists_frame.fiber_eq_zero_scheme.coordinate_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_kleiman_smooth_exists_frame.incidence_zero_ideal_of_test_points

public section

open AlgebraicGeometry CategoryTheory Limits MvPolynomial

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The pullback of the universal two-pointed line incidence ideal sheaf `I` on `(P⁵ × P⁵) \ Δ`
along the linear-subspace embedding `φ : P^a × P^b → (P⁵ × P⁵) \ Δ` induced by `(M, N)` equals
`incidenceZeroIdeal a b F hhom M N`. -/
@[blueprint "incidence_fiber_eq_zero_scheme"]
theorem incidence_fiber_eq_zero_scheme
    (a b : ℕ)
    (F : MvPolynomial (Fin 6) ℂ)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (M : Matrix (Fin (a + 1)) (Fin 6) ℂ)
    (N : Matrix (Fin (b + 1)) (Fin 6) ℂ) :
    let P5 : Scheme.{0} := ProjectiveSpace (Fin 6) (Spec (CommRingCat.of ℂ))
    let toBaseP5 : P5 ⟶ Spec (CommRingCat.of ℂ) :=
      ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of ℂ))
    let Prod5 : Scheme.{0} := pullback toBaseP5 toBaseP5
    let diag5 : P5 ⟶ Prod5 := pullback.diagonal toBaseP5
    let Uopen5 : Prod5.Opens := ⟨(Set.range diag5)ᶜ,
      isOpen_compl_iff.mpr diag5.isClosedEmbedding.isClosed_range⟩
    let Inc : Scheme.{0} := Uopen5.toScheme
    let openImm5 : Inc ⟶ Prod5 := Uopen5.ι
    let coeff : Fin 4 → MvPolynomial (Fin 6 ⊕ Fin 6) ℂ := fun k =>
      (MvPolynomial.eval₂ (Polynomial.C.comp MvPolynomial.C)
        (fun i => Polynomial.C (MvPolynomial.X (Sum.inl i)) +
          Polynomial.C (MvPolynomial.X (Sum.inr i)) * Polynomial.X)
        F).coeff k
    let Pab : Scheme.{0} :=
      pullback (standardProjectiveO1 a).1.hom (standardProjectiveO1 b).1.hom
    ∀ (I : Inc.IdealSheafData) (φ : Pab ⟶ Inc),
      (∀ (A : Type) [CommRing A] [Algebra ℂ A] (x y : Fin 6 → A)
        (hx : Ideal.span (Set.range x) = ⊤) (hy : Ideal.span (Set.range y) = ⊤)
        (g : Spec (CommRingCat.of A) ⟶ Inc),
        g ≫ openImm5 ≫ pullback.fst toBaseP5 toBaseP5 =
            projectiveCoordinatePoint (R := ℂ) x hx →
        g ≫ openImm5 ≫ pullback.snd toBaseP5 toBaseP5 =
            projectiveCoordinatePoint (R := ℂ) y hy →
        ((∃ h : Spec (CommRingCat.of A) ⟶ I.subscheme, h ≫ I.subschemeι = g) ↔
          ∀ k : Fin 4, MvPolynomial.aeval (Sum.elim x y) (coeff k) = 0)) →
      (∀ (A : Type) [CommRing A] [Algebra ℂ A]
        (u : Fin (a + 1) → A) (v : Fin (b + 1) → A)
        (hu : Ideal.span (Set.range u) = ⊤) (hv : Ideal.span (Set.range v) = ⊤)
        (w : (projectiveCoordinatePoint (R := ℂ) u hu ≫ (standardProjectiveComparison a).inv) ≫
            (standardProjectiveO1 a).1.hom =
          (projectiveCoordinatePoint (R := ℂ) v hv ≫ (standardProjectiveComparison b).inv) ≫
            (standardProjectiveO1 b).1.hom),
        let p : Spec (CommRingCat.of A) ⟶ Pab :=
          pullback.lift
            (projectiveCoordinatePoint (R := ℂ) u hu ≫ (standardProjectiveComparison a).inv)
            (projectiveCoordinatePoint (R := ℂ) v hv ≫ (standardProjectiveComparison b).inv) w
        ∃ (hx : Ideal.span (Set.range (fun j : Fin 6 =>
            ∑ i, algebraMap ℂ A (M i j) * u i)) = ⊤)
          (hy' : Ideal.span (Set.range (fun j : Fin 6 =>
            ∑ i, algebraMap ℂ A (N i j) * v i)) = ⊤),
          (p ≫ φ) ≫ openImm5 ≫ pullback.fst toBaseP5 toBaseP5 =
            projectiveCoordinatePoint (R := ℂ)
              (fun j : Fin 6 => ∑ i, algebraMap ℂ A (M i j) * u i) hx ∧
          (p ≫ φ) ≫ openImm5 ≫ pullback.snd toBaseP5 toBaseP5 =
            projectiveCoordinatePoint (R := ℂ)
              (fun j : Fin 6 => ∑ i, algebraMap ℂ A (N i j) * v i) hy') →
      I.comap φ = incidenceZeroIdeal a b F hhom M N := by
  intro P5 toBaseP5 Prod5 diag5 Uopen5 Inc openImm5 coeff Pab I φ hI hφ
  have hcoeff : ∀ (A : Type) [CommRing A] [Algebra ℂ A] (x y : Fin 6 → A) (k : Fin 4),
      aeval (Sum.elim x y) (coeff k) =
        (aeval (fun j => Polynomial.C (x j) + Polynomial.C (y j) * Polynomial.X) F :
          Polynomial A).coeff k :=
    fun A _ _ x y k => aeval_coeff_binary_form F x y k
  refine incidence_zero_ideal_of_test_points a b F hhom M N I φ fun A _ _ u v hu hv w => ?_
  obtain ⟨hx, hy, e₁, e₂⟩ := hφ A u v hu hv w
  refine (hI A _ _ hx hy _ e₁ e₂).trans (forall_congr' fun k => ?_)
  rw [hcoeff A _ _ k]

end HodgeAtoms
