module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.TautologicalRankTwoBundle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.fano_section.form_section
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.joining_line_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.incidence_helpers.joining_map_smooth_relative_two
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.incidence_helpers.represented_subscheme_is_pullback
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
`V`, and `F₁ ⊆ Gr(2, V)` the zero scheme of the section of `Sym³(S∨)` obtained by
restricting `F`. Let `Inc` be the complement of the diagonal in `P⁵ × P⁵`, `j : Inc → Gr(2, V)`
the joining-line map, and `I` a closed subscheme of `Inc` that represents the pullback of `F₁`
along `j`. If `F₁` is smooth of relative dimension four over `ℂ`, then `I` is smooth of
relative dimension six over `ℂ`. -/
@[blueprint "ROOT.nonempty.general_nonrational.line_counts.line_space.incidence_smooth"]
theorem line_space_incidence_smooth
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (hV : Module.finrank ℂ V = 6)
    (F : SymmetricAlgebra ℂ (Module.Dual ℂ V))
    (hF : F ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ (Module.Dual ℂ V) 3)
    (b : Module.Basis (Fin 6) ℂ V) :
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
    ∀ (j : Inc ⟶ G) (I : Inc.IdealSheafData),
      IsJoiningLineMap b (Module.finrank ℂ V - 2) openImm j →
      (∀ (T : Scheme.{0}) (f : T ⟶ Inc),
        (∃ h : T ⟶ I.subscheme, h ≫ I.subschemeι = f) ↔
          ∃ g : T ⟶ F1.subscheme, g ≫ F1.subschemeι = f ≫ j) →
      AlgebraicGeometry.SmoothOfRelativeDimension 4 (F1.subschemeι ≫ structureMap) →
      AlgebraicGeometry.SmoothOfRelativeDimension 6 (I.subschemeι ≫ structureInc) := by
  intro G S hS E B structureMap inc σ F1 P5 toBaseP5 Prod diag Uopen Inc openImm structureInc
  intro j incidence hjoin hrep hFano
  have hgeom : AlgebraicGeometry.SmoothOfRelativeDimension 2 j ∧
      j ≫ structureMap = structureInc :=
    (line_space_joining_map_smooth_relative_two hV b) j hjoin
  obtain ⟨hj_smooth, hbase⟩ := hgeom
  obtain ⟨r, hr, hPB⟩ :=
    line_space_represented_subscheme_is_pullback j incidence F1 hrep
  have hr_smooth : AlgebraicGeometry.SmoothOfRelativeDimension 2 r :=
    CategoryTheory.MorphismProperty.IsStableUnderBaseChange.of_isPullback hPB hj_smooth
  letI : AlgebraicGeometry.SmoothOfRelativeDimension 2 r := hr_smooth
  letI : AlgebraicGeometry.SmoothOfRelativeDimension 4 (F1.subschemeι ≫ structureMap) := hFano
  have hcomp : AlgebraicGeometry.SmoothOfRelativeDimension 6
      (r ≫ (F1.subschemeι ≫ structureMap)) := by
    exact AlgebraicGeometry.smoothOfRelativeDimension_comp 2 4 r
      (F1.subschemeι ≫ structureMap)
  have heq : r ≫ (F1.subschemeι ≫ structureMap) = incidence.subschemeι ≫ structureInc := by
    rw [← Category.assoc, hr, Category.assoc, hbase]
  exact heq ▸ hcomp

end HodgeAtoms
