module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.TautologicalRankTwoBundle
public import HodgeAtoms.Nodes.Concepts.RegularSectionVectorBundle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.fano_section.form_section
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.scheme_vanishing_representation
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.Equidimensional
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.SymmetricPower.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.fano_regular.grassmannian_relative_dimension_eight
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.fano_regular.smooth_zero_locus_regular_section

@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite
open scoped MonoidalCategory

namespace HodgeAtoms

/-- Let `V` be a six-dimensional complex vector space and `F` a cubic form on `V`. Let
`σ` be the section of the rank-four bundle `Sym³(S∨)` on `Gr(2, V)` obtained by restricting
`F` to the tautological rank-two bundle `S`, and `F₁` its zero scheme. If `F₁` is smooth of
relative dimension four over `ℂ`, then `σ` is a regular section. -/
@[blueprint "ROOT.nonempty.general_nonrational.line_counts.line_space.fano_regular"]
theorem line_space_fano_regular
    {V : Type} [AddCommGroup V] [Module ℂ V]
    (hV : Module.finrank ℂ V = 6)
    (F : SymmetricAlgebra ℂ (Module.Dual ℂ V))
    (hF : F ∈ TauCeti.SymmetricAlgebra.homogeneousSubmodule ℂ (Module.Dual ℂ V) 3) :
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
    AlgebraicGeometry.SmoothOfRelativeDimension 4 (F1.subschemeι ≫ structureMap) →
    regularSectionVectorBundle 4 B.obj B.property rankFour
      ((AlgebraicGeometry.Scheme.Modules.unitHomEquivTop B.obj) σ) := by
  intro G S hS E B structureMap inc σ F1 rankFour h4
  let hG : AlgebraicGeometry.SmoothOfRelativeDimension 8 structureMap :=
    grassmannian_relative_dimension_eight hV
  exact smooth_zero_locus_regular_section (X := G) (Z := F1.subscheme)
    8 4 (by omega) B.obj B.property rankFour σ F1.subschemeι structureMap hG h4 (by
      intro T f
      exact
        ((Scheme.scheme_vanishing_representation G B.obj B.property σ).2 T f).1)

end HodgeAtoms
