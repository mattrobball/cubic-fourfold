module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.TautologicalRankTwoBundle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.fano_section.form_section
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.joining_line_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.incidence_identification_incidence_scheme
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.incidence_identification_joining_map
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.scheme_vanishing_representation
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.Equidimensional
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.SymmetricPower.Basic

@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite
open scoped MonoidalCategory

namespace HodgeAtoms

/-- Let `V` be a six-dimensional complex vector space with basis `b`, `F` a cubic form on
`V` written `Fpoly` in the dual coordinates, and `F₁ ⊆ Gr(2, V)` the zero scheme of the
section of `Sym³(S∨)` obtained by restricting `F`. On the complement `Inc` of the diagonal in
`P⁵ × P⁵` there is the joining-line map `j : Inc → Gr(2, V)` and a closed subscheme `I` of
`Inc` that represents the pullback of `F₁` along `j`; on an `A`-point with homogeneous
coordinates `(x, y)`, `I` is the vanishing of the four coefficients of `F(x + Ty)`. -/
@[blueprint "ROOT.nonempty.general_nonrational.line_counts.line_space.incidence_identification"]
theorem line_space_incidence_identification
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (hV : Module.finrank ℂ V = 6)
    (F : SymmetricAlgebra ℂ (Module.Dual ℂ V))
    (hF : F ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ (Module.Dual ℂ V) 3)
    (b : Module.Basis (Fin 6) ℂ V)
    (Fpoly : MvPolynomial (Fin 6) ℂ)
    (hFpoly : Fpoly = SymmetricAlgebra.equivMvPolynomial b.dualBasis F) :
    letI : Module.Finite ℂ V := Module.finite_of_finrank_pos (by omega)
    let G := Module.Grassmannian.scheme ℂ V (Module.finrank ℂ V - 2)
    let S :=
      Nodes.Concepts.TautologicalRankTwoBundle.tautologicalRankTwoBundle ℂ V (by omega)
    let hS : Scheme.Modules.isFiniteLocallyFree G S := by
      dsimp only [S, Nodes.Concepts.TautologicalRankTwoBundle.tautologicalRankTwoBundle]
      exact (Nodes.Concepts.TautologicalRankTwoBundle.tautologicalRankTwoBundle_isLocallyFreeRankTwo
        ℂ V (by omega) _ (fun _ => rfl)).choose_spec.1.choose
    let E : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf G := ⟨S, hS⟩
    let B := (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.symmetricPower G 3).obj
      (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.dual E)
    let structureMap := Module.Grassmannian.toSpec ℂ V (Module.finrank ℂ V - 2)
    let inc : S ⟶ (Scheme.Modules.pullback structureMap).obj
        (tilde (ModuleCat.of (CommRingCat.of ℂ) V)) :=
      SheafOfModules.Submodule.ι _
    let σ : SheafOfModules.unit G.ringCatSheaf ⟶ B.obj :=
      formSection structureMap V S inc 3 F hF ≫
        eqToHom (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.symmetricPower_obj_obj 3
          (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.dual E)).symm
    let F1 : G.IdealSheafData :=
      (⟨_, fun rankFour T f =>
        ((Scheme.scheme_vanishing_representation G B.obj B.property σ).2 T f).1⟩ :
        { I : G.IdealSheafData //
          TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.isConstantRank G 4 B →
            ∀ (T : Scheme.{0}) (f : T ⟶ G),
              (∃ g : T ⟶ I.subscheme, g ≫ I.subschemeι = f) ↔
                (Scheme.Modules.pullback f).map σ = 0 }).1
    let P5 : Scheme.{0} := ProjectiveSpace (Fin 6) (AlgebraicGeometry.Spec (CommRingCat.of ℂ))
    -- the four coefficients of `F(sx + ty)`: the coefficients of the binary restriction
    -- of `Fpoly` (with coefficients in the bigraded polynomial ring) at the tautological
    -- points, as in `cubicPointedLineBinaryRestriction`.
    let coeff : Fin 4 → MvPolynomial (Fin 6 ⊕ Fin 6) ℂ := fun j =>
      (MvPolynomial.eval₂ (Polynomial.C.comp MvPolynomial.C)
        (fun i => Polynomial.C (MvPolynomial.X (Sum.inl i)) +
          Polynomial.C (MvPolynomial.X (Sum.inr i)) * Polynomial.X)
        Fpoly).coeff j
    -- the open complement of the diagonal in `P5 × P5` over `Spec ℂ`.
    let toBaseP5 : P5 ⟶ AlgebraicGeometry.Spec (CommRingCat.of ℂ) :=
      ProjectiveSpace.toBase (Fin 6) (AlgebraicGeometry.Spec (CommRingCat.of ℂ))
    let Prod : Scheme.{0} := CategoryTheory.Limits.pullback toBaseP5 toBaseP5
    let diag : P5 ⟶ Prod := CategoryTheory.Limits.pullback.diagonal toBaseP5
    let Uopen : Prod.Opens := ⟨(Set.range diag)ᶜ,
      isOpen_compl_iff.mpr diag.isClosedEmbedding.isClosed_range⟩
    let Inc : Scheme.{0} := Uopen.toScheme
    let openImm : Inc ⟶ Prod := Uopen.ι
    ∃ (j : Inc ⟶ G) (I : Inc.IdealSheafData),
      IsJoiningLineMap b (Module.finrank ℂ V - 2) openImm j ∧
      (∀ (T : Scheme.{0}) (f : T ⟶ Inc),
        (∃ h : T ⟶ I.subscheme, h ≫ I.subschemeι = f) ↔
          ∃ g : T ⟶ F1.subscheme, g ≫ F1.subschemeι = f ≫ j) ∧
      (∀ (A : Type) [CommRing A] [Algebra ℂ A] (x y : Fin 6 → A)
        (hx : Ideal.span (Set.range x) = ⊤) (hy : Ideal.span (Set.range y) = ⊤)
        (g : AlgebraicGeometry.Spec (CommRingCat.of A) ⟶ Inc),
        g ≫ openImm ≫ CategoryTheory.Limits.pullback.fst toBaseP5 toBaseP5 =
            projectiveCoordinatePoint (R := ℂ) x hx →
        g ≫ openImm ≫ CategoryTheory.Limits.pullback.snd toBaseP5 toBaseP5 =
            projectiveCoordinatePoint (R := ℂ) y hy →
        ((∃ h : AlgebraicGeometry.Spec (CommRingCat.of A) ⟶ I.subscheme,
            h ≫ I.subschemeι = g) ↔
          ∀ k : Fin 4, MvPolynomial.aeval (Sum.elim x y) (coeff k) = 0)) := by
  classical
  intro G S hS E B structureMap inc σ F1 P5 coeff toBaseP5 Prod diag Uopen Inc openImm
  obtain ⟨j, hj⟩ := line_space_incidence_joining_map hV b
  obtain ⟨I, hfactor, hcoeff⟩ :=
    line_space_incidence_incidence_scheme hV F hF b Fpoly hFpoly j hj
  exact ⟨j, I, hj, hfactor, hcoeff⟩

end HodgeAtoms
