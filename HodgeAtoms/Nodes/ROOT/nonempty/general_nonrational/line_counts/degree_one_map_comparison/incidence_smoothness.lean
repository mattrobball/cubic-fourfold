module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.cubic_hypersurface
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.projective_coordinate_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_subscheme_unique
@[expose] public section

open CategoryTheory AlgebraicGeometry Limits Opposite
namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The coefficient-defined two-point line incidence scheme of a smooth cubic fourfold is smooth. -/
@[blueprint "degree_one_line_incidence_smoothness"]
theorem degreeOneLineIncidenceSmoothness
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hSmooth : AlgebraicGeometry.Smooth
      («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.hom) :
    let P5 : Scheme.{0} := ProjectiveSpace (Fin 6) (Spec (CommRingCat.of ℂ))
    let toBaseP5 : P5 ⟶ Spec (CommRingCat.of ℂ) := ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of ℂ))
    let Prod : Scheme.{0} := pullback toBaseP5 toBaseP5
    let diagP5 : P5 ⟶ Prod := pullback.diagonal toBaseP5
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
    ∀ (I : Inc.IdealSheafData),
      (∀ (A : Type) [CommRing A] [Algebra ℂ A] (x y : Fin 6 → A)
        (hx : Ideal.span (Set.range x) = ⊤) (hy : Ideal.span (Set.range y) = ⊤)
        (g : Spec (CommRingCat.of A) ⟶ Inc),
        g ≫ openImmP5 ≫ pullback.fst toBaseP5 toBaseP5 = projectiveCoordinatePoint (R := ℂ) x hx →
        g ≫ openImmP5 ≫ pullback.snd toBaseP5 toBaseP5 = projectiveCoordinatePoint (R := ℂ) y hy →
        ((∃ h : Spec (CommRingCat.of A) ⟶ I.subscheme, h ≫ I.subschemeι = g) ↔
          ∀ k : Fin 4, MvPolynomial.aeval (Sum.elim x y) (coeff k) = 0)) →
      SmoothOfRelativeDimension 6 (I.subschemeι ≫ structureInc) := by
  intro P5 toBaseP5 Prod diagP5 UopenP5 Inc openImmP5 structureInc coeff I hCoord
  have hIncidenceSmooth :
      SmoothOfRelativeDimension 6 (I.subschemeι ≫ structureInc) := by
    let V : Type := Fin 6 → ℂ
    have hV : Module.finrank ℂ V = 6 := by
      dsimp [V]
      rw [Module.finrank_pi_fintype]
      simp
    let b : Module.Basis (Fin 6) ℂ V := Pi.basisFun ℂ (Fin 6)
    let e := SymmetricAlgebra.equivMvPolynomial b.dualBasis
    let Fsym := e.symm F
    have hFsym : Fsym ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule
        ℂ (Module.Dual ℂ V) 3 := by
      rw [← SymmetricAlgebra.equivMvPolynomial_isHomogeneous_iff
        ℂ (Module.Dual ℂ V) (b := b.dualBasis) 3 Fsym]
      simpa [Fsym, e] using (MvPolynomial.mem_homogeneousSubmodule 3 F).mp hhom
    have hFpoly : F = e Fsym := by
      simp [Fsym]
    have hFsym0 : Fsym ≠ 0 := by
      intro hzero
      apply hF
      simp [hFpoly, hzero]
    let X : CategoryTheory.Over (Spec (CommRingCat.of ℂ)) :=
      («def.cubic_fourfold» F hF hhom hSmooth).2.1
    have hline := HodgeAtoms.line_space hV Fsym hFsym hFsym0 b F hFpoly hF hhom
      hSmooth X rfl
    rcases hline with ⟨_, _, j, J, hj, hinc, hcoordJ, hJsmooth⟩
    have hIJ : I = J :=
      degreeOneLineIncidenceSubschemeUnique F I J hCoord hcoordJ
    rw [hIJ]
    exact hJsmooth
  exact hIncidenceSmooth

end HodgeAtoms
