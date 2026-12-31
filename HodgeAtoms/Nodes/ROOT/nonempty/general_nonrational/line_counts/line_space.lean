module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.TautologicalRankTwoBundle
public import HodgeAtoms.Nodes.Concepts.RegularSectionVectorBundle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.fano_section.form_section
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.joining_line_map
public import HodgeAtoms.Nodes.«def».cubic_fourfold
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.scheme_vanishing_representation
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.Equidimensional
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.SymmetricPower.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.fano_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.fano_regular
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.incidence_identification
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.incidence_smooth
import Mathlib.AlgebraicGeometry.Geometrically.Irreducible
import TauCeti.CategoryTheory.Sites.Continuous

@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite
open scoped MonoidalCategory

namespace HodgeAtoms

/-- Let `X ⊂ P⁵_ℂ` be any smooth cubic fourfold cut out by `F`. The Fano scheme `F₁(X)`
is the zero scheme of the cubic restriction section of `Sym³(S∨)` on `Gr(2,6)`, where
`S` is the tautological rank-two bundle. The section is regular and `F₁(X)` is smooth of
dimension four. The scheme of lines with two ordered distinct points on them is smooth
of dimension six. It identifies with the closed subscheme of `(P⁵ × P⁵) ∖ Δ` defined by
the vanishing of the four coefficients of `F(sx + ty)`. Concretely, `b` is a basis of `V`,
`Fpoly` is `F` in the dual coordinates, and `X` is the smooth cubic fourfold it cuts out.
The two-pointed line scheme is the closed subscheme `I` of `(P⁵ × P⁵) ∖ Δ` whose points are
the pairs whose joining line `j` lies in `F₁(X)`; on an `A`-point with homogeneous
coordinates `(x, y)` it is the vanishing of the four coefficients of `F(x + Ty)`. -/
@[blueprint "ROOT.nonempty.general_nonrational.line_counts.line_space"]
theorem line_space
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (hV : Module.finrank ℂ V = 6)
    (F : SymmetricAlgebra ℂ (Module.Dual ℂ V))
    (hF : F ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ (Module.Dual ℂ V) 3)
    (hF0 : F ≠ 0)
    (b : Module.Basis (Fin 6) ℂ V)
    (Fpoly : MvPolynomial (Fin 6) ℂ)
    (hFpoly : Fpoly = SymmetricAlgebra.equivMvPolynomial b.dualBasis F)
    (hFpoly0 : Fpoly ≠ 0)
    (hhom : Fpoly ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hSmooth : AlgebraicGeometry.Smooth
      («def.parameter_space_of_cubics.cubic_hypersurface» Fpoly hFpoly0 hhom).1.hom)
    (X : CategoryTheory.Over (AlgebraicGeometry.Spec (CommRingCat.of ℂ)))
    (hX : X = («def.cubic_fourfold» Fpoly hFpoly0 hhom hSmooth).2.1) :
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
    let structureInc : Inc ⟶ AlgebraicGeometry.Spec (CommRingCat.of ℂ) :=
      openImm ≫ CategoryTheory.Limits.pullback.fst toBaseP5 toBaseP5 ≫ toBaseP5
    let rankFour : ∀ x : G,
        TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rank ⟨B.obj, B.property⟩ x = 4 := by
      intro x
      have hC : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.isConstantRank G 2 E :=
        (Nodes.Concepts.TautologicalRankTwoBundle.tautologicalRankTwoBundle_isLocallyFreeRankTwo
          ℂ V (by omega) _ (fun _ => rfl)).choose_spec.1.choose_spec
      have hEB : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rank E x = 2 :=
        (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.isConstantRank_iff E 2).mp hC x
      obtain ⟨U, hx, σ, hσ, hI⟩ := E.exists_generatingSections x
      have hσI : Nat.card σ.I = 2 := by
        rw [← E.rank_apply_eq_natCard hx σ]; exact hEB
      let e : SheafOfModules.free (R := G.ringCatSheaf.over U) σ.I ≅ E.obj.over U := {
        hom := σ.π
        inv := @CategoryTheory.inv _ _ _ _ σ.π hσ
        hom_inv_id := @CategoryTheory.IsIso.hom_inv_id _ _ _ _ σ.π hσ
        inv_hom_id := @CategoryTheory.IsIso.inv_hom_id _ _ _ _ σ.π hσ }
      let _ : MonoidalCategory (SheafOfModules (G.ringCatSheaf.over U)) :=
        TauCeti.SheafOfModules.monoidalCategory (G.sheaf.over U)
      let _ : MonoidalClosed (SheafOfModules (G.ringCatSheaf.over U)) :=
        TauCeti.SheafOfModules.monoidalClosed (G.sheaf.over U)
      let h : (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.dual E).obj.over U ≅ SheafOfModules.free
          (R := G.ringCatSheaf.over U) σ.I :=
        (SheafOfModules.overDualIso G.sheaf U E.obj) ≪≫
          ((CategoryTheory.MonoidalClosed.internalHom).mapIso e.op).app
            (SheafOfModules.unit (G.ringCatSheaf.over U)) ≪≫
          TauCeti.SheafOfModules.dualFreeIso (R := G.sheaf.over U) σ.I
      let τ := SheafOfModules.GeneratingSections.equivOfIso h.symm
        (SheafOfModules.free.generatingSections (R := G.ringCatSheaf.over U) σ.I)
      have hτ : IsIso τ.π :=
        SheafOfModules.GeneratingSections.isIso_equivOfIso_π h.symm _
      have hdual : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rank (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.dual E) x = 2 := by
        rw [(TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.dual E).rank_apply_eq_natCard hx τ,
          SheafOfModules.GeneratingSections.equivOfIso_apply_I,
          SheafOfModules.free.generatingSections_I]; exact hσI
      have hB : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rank ⟨B.obj, B.property⟩ x =
          ((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.dual E).rank x).multichoose 3 :=
        TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rank_symmetricPower_apply 3 (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.dual E) x
      rw [hB, hdual, Nat.multichoose_two]
    regularSectionVectorBundle 4 B.obj B.property rankFour
      ((AlgebraicGeometry.Scheme.Modules.unitHomEquivTop B.obj) σ) ∧
    AlgebraicGeometry.SmoothOfRelativeDimension 4 (F1.subschemeι ≫ structureMap) ∧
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
          ∀ k : Fin 4, MvPolynomial.aeval (Sum.elim x y) (coeff k) = 0)) ∧
      AlgebraicGeometry.SmoothOfRelativeDimension 6 (I.subschemeι ≫ structureInc)
      := by
  intro G S hS E B structureMap inc σ F1 P5 coeff toBaseP5 Prod diag Uopen Inc openImm
    structureInc rankFour
  have h4 : AlgebraicGeometry.SmoothOfRelativeDimension 4 (F1.subschemeι ≫ structureMap) :=
    line_space_fano_smooth hV F hF hF0 b Fpoly hFpoly hFpoly0 hhom hSmooth X hX
  have hreg : regularSectionVectorBundle 4 B.obj B.property rankFour
      ((AlgebraicGeometry.Scheme.Modules.unitHomEquivTop B.obj) σ) :=
    line_space_fano_regular hV F hF h4
  obtain ⟨j, I, hj, hinc, hcoord⟩ := line_space_incidence_identification hV F hF b Fpoly hFpoly
  exact ⟨hreg, h4, j, I, hj, hinc, hcoord, line_space_incidence_smooth hV F hF b j I hj hinc h4⟩

end HodgeAtoms
