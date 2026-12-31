module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.TautologicalRankTwoBundle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.fano_section.form_section
public import HodgeAtoms.Nodes.«def».cubic_fourfold
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.scheme_vanishing_representation
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.Equidimensional
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.SymmetricPower.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.fano_regular.grassmannian_relative_dimension_eight
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.fano_smooth.chart_from_closed_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.fano_smooth.normal_calculation
import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Rank
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType

@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite
open scoped MonoidalCategory

namespace HodgeAtoms

/-- Let `X ⊂ P⁵_ℂ` be a smooth cubic fourfold cut out by the cubic form `F` (written
`Fpoly` in the coordinates of a basis `b` of `V`). The Fano scheme `F₁(X)`, the zero scheme
in `Gr(2, V)` of the section of `Sym³(S∨)` obtained by restricting `F` to the tautological
rank-two bundle `S`, is smooth of relative dimension four over `ℂ`. -/
@[blueprint "ROOT.nonempty.general_nonrational.line_counts.line_space.fano_smooth.closed_point_local"]
theorem line_space_fano_smooth_closed_point_local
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
    (∀ Z : Set F1.subscheme, IsClosed Z → Z.Nonempty →
      ∃ x : F1.subscheme, x ∈ Z ∧ IsClosed ({x} : Set F1.subscheme)) ∧
    (∀ x : F1.subscheme, IsClosed ({x} : Set F1.subscheme) →
      ∃ (U : (AlgebraicGeometry.Spec (CommRingCat.of ℂ)).Opens) (_ : IsAffineOpen U)
        (V : F1.subscheme.Opens) (_ : IsAffineOpen V) (_ : x ∈ V)
        (e : V ≤ (F1.subschemeι ≫ structureMap) ⁻¹ᵁ U),
        RingHom.IsStandardSmoothOfRelativeDimension 4
          ((F1.subschemeι ≫ structureMap).appLE U V e).hom) := by
  have hfin : Module.Finite ℂ V := Module.finite_of_finrank_pos (by omega)
  intro G S hS E B structureMap inc σ F1
  have hG : AlgebraicGeometry.SmoothOfRelativeDimension 8 structureMap :=
    grassmannian_relative_dimension_eight hV
  refine ⟨?_, ?_⟩
  · -- `F₁` is of finite type over `ℂ`, hence Jacobson: closed points are dense in closed sets.
    have hsm : AlgebraicGeometry.Smooth structureMap := hG.smooth
    have hft : LocallyOfFiniteType structureMap := inferInstance
    have hJ : JacobsonSpace F1.subscheme :=
      LocallyOfFiniteType.jacobsonSpace (F1.subschemeι ≫ structureMap)
    intro Z hZ hne
    rw [← JacobsonSpace.closure_inter_closedPoints hZ, closure_nonempty_iff] at hne
    obtain ⟨x, hxZ, hx⟩ := hne
    exact ⟨x, hxZ, hx⟩
  · intro x _hx
    have hE2 : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.isConstantRank G 2 E :=
      (Nodes.Concepts.TautologicalRankTwoBundle.tautologicalRankTwoBundle_isLocallyFreeRankTwo
        ℂ V (by omega) _ (fun _ => rfl)).choose_spec.1.choose_spec
    have hC : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.isConstantRank G 4 B :=
      (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.isConstantRank_iff B 4).mpr fun y => by
        rw [TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rank_symmetricPower_apply,
          TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rank_dual_apply,
          (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.isConstantRank_iff E 2).mp hE2 y,
          Nat.multichoose_two]
    have hSm := zeroScheme_smoothOfRelativeDimension_of_closedPoints structureMap 8 4 (by omega)
      B.obj B.property hC σ
      (fano_normal_calculation hV F hF hF0 b Fpoly hFpoly hFpoly0 hhom hSmooth X hX) hG
    obtain ⟨U, hU, V, hV, hxV, e, hstd⟩ :=
      hSm.exists_isStandardSmoothOfRelativeDimension x
    exact ⟨U, hU, V, hV, hxV, e, hstd⟩

end HodgeAtoms
