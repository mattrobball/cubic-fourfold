module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.projective_coordinate_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.idealSheafData_eq_of_affine_factorization_iff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.degree_one_line_incidence_affine_factorization_equiv
import TauCeti.AlgebraicGeometry.IdealSheaf.Locality
import Mathlib.Analysis.Complex.Basic
public import Mathlib.Basic.Complex.Basic
import Mathlib.RingTheory.MvPolynomial
public import Mathlib.RingTheory.Valuation.ValuationRing
import Mathlib.Topology.Sheaves.Abelian
import TauCeti.AlgebraicGeometry.Modules.AffineGlobalSections
public section

open CategoryTheory AlgebraicGeometry Limits Opposite

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The coefficient condition on all affine points determines the closed incidence subscheme. -/
@[blueprint "degree_one_line_incidence_subscheme_unique"]
theorem degreeOneLineIncidenceSubschemeUnique
    (F : MvPolynomial (Fin 6) ℂ) :
    let P5 : Scheme.{0} := ProjectiveSpace (Fin 6) (Spec (CommRingCat.of ℂ))
    let toBaseP5 : P5 ⟶ Spec (CommRingCat.of ℂ) :=
      ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of ℂ))
    let Prod : Scheme.{0} := pullback toBaseP5 toBaseP5
    let diagP5 : P5 ⟶ Prod := CategoryTheory.Limits.pullback.diagonal toBaseP5
    let UopenP5 : Prod.Opens := ⟨(Set.range diagP5)ᶜ,
      isOpen_compl_iff.mpr diagP5.isClosedEmbedding.isClosed_range⟩
    let Inc : Scheme.{0} := UopenP5.toScheme
    let openImmP5 : Inc ⟶ Prod := UopenP5.ι
    let structureInc : Inc ⟶ Spec (CommRingCat.of ℂ) :=
      openImmP5 ≫ pullback.fst toBaseP5 toBaseP5 ≫ toBaseP5
    let coeff : Fin 4 → MvPolynomial (Fin 6 ⊕ Fin 6) ℂ := fun k =>
      (MvPolynomial.eval₂ (Polynomial.C.comp MvPolynomial.C)
        (fun r => Polynomial.C (MvPolynomial.X (Sum.inl r)) +
          Polynomial.C (MvPolynomial.X (Sum.inr r)) * Polynomial.X)
        F).coeff k
    ∀ (I J : Inc.IdealSheafData),
      (∀ (A : Type) [CommRing A] [Algebra ℂ A] (x y : Fin 6 → A)
        (hx : Ideal.span (Set.range x) = ⊤) (hy : Ideal.span (Set.range y) = ⊤)
        (g : Spec (CommRingCat.of A) ⟶ Inc),
        g ≫ openImmP5 ≫ pullback.fst toBaseP5 toBaseP5 = projectiveCoordinatePoint (R := ℂ) x hx →
        g ≫ openImmP5 ≫ pullback.snd toBaseP5 toBaseP5 = projectiveCoordinatePoint (R := ℂ) y hy →
        ((∃ h : Spec (CommRingCat.of A) ⟶ I.subscheme, h ≫ I.subschemeι = g) ↔
          ∀ k : Fin 4, MvPolynomial.aeval (Sum.elim x y) (coeff k) = 0)) →
      (∀ (A : Type) [CommRing A] [Algebra ℂ A] (x y : Fin 6 → A)
        (hx : Ideal.span (Set.range x) = ⊤) (hy : Ideal.span (Set.range y) = ⊤)
        (g : Spec (CommRingCat.of A) ⟶ Inc),
        g ≫ openImmP5 ≫ pullback.fst toBaseP5 toBaseP5 = projectiveCoordinatePoint (R := ℂ) x hx →
        g ≫ openImmP5 ≫ pullback.snd toBaseP5 toBaseP5 = projectiveCoordinatePoint (R := ℂ) y hy →
        ((∃ h : Spec (CommRingCat.of A) ⟶ J.subscheme, h ≫ J.subschemeι = g) ↔
          ∀ k : Fin 4, MvPolynomial.aeval (Sum.elim x y) (coeff k) = 0)) →
      I = J := by
  intro P5 toBaseP5 Prod diagP5 UopenP5 Inc openImmP5 structureInc coeff I J hI hJ
  apply idealSheafData_eq_of_affine_factorization_iff
  intro A _ g
  let π : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of ℂ) := g ≫ structureInc
  let φc : CommRingCat.of ℂ ⟶ CommRingCat.of A :=
    (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ π.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of A)).hom
  letI : Algebra ℂ A := φc.hom.toAlgebra
  have hbase : g ≫ structureInc = Spec.map (CommRingCat.ofHom (algebraMap ℂ A)) := by
    have e : CommRingCat.ofHom (algebraMap ℂ A) = φc := by
      show CommRingCat.ofHom (φc.hom) = φc
      exact CommRingCat.ofHom_hom φc
    rw [e]
    apply AlgebraicGeometry.ext_of_isAffine
    have hnat := Scheme.ΓSpecIso_naturality (R := CommRingCat.of ℂ) (S := CommRingCat.of A) φc
    have h2 : (Spec.map φc).appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of A)).hom =
        π.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of A)).hom := by
      rw [hnat]
      simp [φc]
    exact (cancel_mono (Scheme.ΓSpecIso (CommRingCat.of A)).hom).mp h2.symm
  exact degreeOneLineIncidenceAffineFactorizationEquiv (R := ℂ) structureInc
    (openImmP5 ≫ pullback.fst toBaseP5 toBaseP5)
    (openImmP5 ≫ pullback.snd toBaseP5 toBaseP5)
    (by simp [structureInc, toBaseP5, Category.assoc])
    (by
      calc
        openImmP5 ≫ pullback.snd toBaseP5 toBaseP5 ≫ toBaseP5 =
            openImmP5 ≫ pullback.fst toBaseP5 toBaseP5 ≫ toBaseP5 := by
              congr 1
              exact (pullback.condition).symm
        _ = structureInc := by rfl)
    coeff I J (by simpa [Category.assoc] using hI) (by simpa [Category.assoc] using hJ)
    A g hbase

end HodgeAtoms
