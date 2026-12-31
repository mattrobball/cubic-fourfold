module

public import HodgeAtoms.Nodes.Concepts.TautologicalRankTwoBundle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.fano_section.form_section
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.joining_line_map
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.scheme_vanishing_representation
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.incidence_scheme_restriction_coefficients
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.incidence_scheme_section_restriction
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.SymmetricPower.Basic

@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite
open scoped MonoidalCategory

namespace HodgeAtoms

/-- For any joining-line map on the complement of the diagonal, the inverse image of the Fano
zero scheme is represented by a closed subscheme whose points are exactly the pairs where the
four coefficients of the binary cubic restriction vanish. -/
@[blueprint "ROOT.nonempty.general_nonrational.line_counts.line_space.incidence_identification.incidence_scheme"]
theorem line_space_incidence_incidence_scheme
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
    let coeff : Fin 4 → MvPolynomial (Fin 6 ⊕ Fin 6) ℂ := fun j =>
      (MvPolynomial.eval₂ (Polynomial.C.comp MvPolynomial.C)
        (fun i => Polynomial.C (MvPolynomial.X (Sum.inl i)) +
          Polynomial.C (MvPolynomial.X (Sum.inr i)) * Polynomial.X)
        Fpoly).coeff j
    let toBaseP5 : P5 ⟶ AlgebraicGeometry.Spec (CommRingCat.of ℂ) :=
      ProjectiveSpace.toBase (Fin 6) (AlgebraicGeometry.Spec (CommRingCat.of ℂ))
    let Prod : Scheme.{0} := CategoryTheory.Limits.pullback toBaseP5 toBaseP5
    let diag : P5 ⟶ Prod := CategoryTheory.Limits.pullback.diagonal toBaseP5
    let Uopen : Prod.Opens := ⟨(Set.range diag)ᶜ,
      isOpen_compl_iff.mpr diag.isClosedEmbedding.isClosed_range⟩
    let Inc : Scheme.{0} := Uopen.toScheme
    let openImm : Inc ⟶ Prod := Uopen.ι
    ∀ (j : Inc ⟶ G),
      IsJoiningLineMap b (Module.finrank ℂ V - 2) openImm j →
      ∃ I : Inc.IdealSheafData,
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
  intro G S hS E B structureMap inc σ F1 P5 coeff toBaseP5 Prod diag Uopen Inc openImm j hj
  have : Module.Finite ℂ V := Module.finite_of_finrank_pos (by omega)
  -- `I` is the scheme-theoretic inverse image of `F₁` along the joining-line map.
  let I : Inc.IdealSheafData := F1.comap j
  have hfac : ∀ (T : Scheme.{0}) (f : T ⟶ Inc),
      (∃ h : T ⟶ I.subscheme, h ≫ I.subschemeι = f) ↔
        ∃ g₀ : T ⟶ F1.subscheme, g₀ ≫ F1.subschemeι = f ≫ j := by
    intro T f
    have hI : (∃ h : T ⟶ I.subscheme, h ≫ I.subschemeι = f) ↔ I ≤ f.ker := by
      constructor
      · rintro ⟨h, hh⟩
        rw [← Scheme.IdealSheafData.ker_subschemeι I]
        have hle := Scheme.Hom.le_ker_comp h I.subschemeι
        rwa [hh] at hle
      · intro hk
        have hk' : I.subschemeι.ker ≤ f.ker := by
          rw [Scheme.IdealSheafData.ker_subschemeι]
          exact hk
        exact ⟨IsClosedImmersion.lift I.subschemeι f hk',
          IsClosedImmersion.lift_fac I.subschemeι f hk'⟩
    have hF : (∃ g₀ : T ⟶ F1.subscheme, g₀ ≫ F1.subschemeι = f ≫ j) ↔
        F1 ≤ (f ≫ j).ker := by
      constructor
      · rintro ⟨g₀, hg₀⟩
        rw [← Scheme.IdealSheafData.ker_subschemeι F1]
        have hle := Scheme.Hom.le_ker_comp g₀ F1.subschemeι
        rwa [hg₀] at hle
      · intro hk
        have hk' : F1.subschemeι.ker ≤ (f ≫ j).ker := by
          rw [Scheme.IdealSheafData.ker_subschemeι]
          exact hk
        exact ⟨IsClosedImmersion.lift F1.subschemeι (f ≫ j) hk',
          IsClosedImmersion.lift_fac F1.subschemeι (f ≫ j) hk'⟩
    rw [hI, hF, Scheme.Hom.ker_comp]
    exact Scheme.IdealSheafData.le_map_iff_comap_le.symm
  have rankFour : ∀ x : G,
      TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rank ⟨B.obj, B.property⟩ x = 4 := by
    intro x
    have hC : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.isConstantRank G 2 E := by
      dsimp only [E, S, Nodes.Concepts.TautologicalRankTwoBundle.tautologicalRankTwoBundle]
      exact (Nodes.Concepts.TautologicalRankTwoBundle.tautologicalRankTwoBundle_isLocallyFreeRankTwo
        ℂ V (by omega) _ (fun _ => rfl)).choose_spec.1.choose_spec
    have hEB : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rank E x = 2 :=
      (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.isConstantRank_iff E 2).mp hC x
    obtain ⟨U, hx, σsec, hσ, hI⟩ := E.exists_generatingSections x
    have hσI : Nat.card σsec.I = 2 := by
      rw [← E.rank_apply_eq_natCard hx σsec]
      exact hEB
    let e : SheafOfModules.free (R := G.ringCatSheaf.over U) σsec.I ≅ E.obj.over U := {
      hom := σsec.π
      inv := @CategoryTheory.inv _ _ _ _ σsec.π hσ
      hom_inv_id := @CategoryTheory.IsIso.hom_inv_id _ _ _ _ σsec.π hσ
      inv_hom_id := @CategoryTheory.IsIso.inv_hom_id _ _ _ _ σsec.π hσ }
    let _ : MonoidalCategory (SheafOfModules (G.ringCatSheaf.over U)) :=
      TauCeti.SheafOfModules.monoidalCategory (G.sheaf.over U)
    let _ : MonoidalClosed (SheafOfModules (G.ringCatSheaf.over U)) :=
      TauCeti.SheafOfModules.monoidalClosed (G.sheaf.over U)
    let h : (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.dual E).obj.over U ≅
        SheafOfModules.free (R := G.ringCatSheaf.over U) σsec.I :=
      (SheafOfModules.overDualIso G.sheaf U E.obj) ≪≫
        ((CategoryTheory.MonoidalClosed.internalHom).mapIso e.op).app
          (SheafOfModules.unit (G.ringCatSheaf.over U)) ≪≫
        TauCeti.SheafOfModules.dualFreeIso (R := G.sheaf.over U) σsec.I
    let τ := SheafOfModules.GeneratingSections.equivOfIso h.symm
      (SheafOfModules.free.generatingSections (R := G.ringCatSheaf.over U) σsec.I)
    have hτ : IsIso τ.π :=
      SheafOfModules.GeneratingSections.isIso_equivOfIso_π h.symm _
    have hdual : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rank
        (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.dual E) x = 2 := by
      rw [(TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.dual E).rank_apply_eq_natCard hx τ,
        SheafOfModules.GeneratingSections.equivOfIso_apply_I,
        SheafOfModules.free.generatingSections_I]
      exact hσI
    have hB : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rank ⟨B.obj, B.property⟩ x =
        ((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.dual E).rank x).multichoose 3 :=
      TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.rank_symmetricPower_apply 3
        (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.dual E) x
    rw [hB, hdual, Nat.multichoose_two]
  have hRank : TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.isConstantRank G 4 B :=
    (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.isConstantRank_iff B 4).2
      (fun x => by simpa using rankFour x)
  have hchar : ∀ (T : Scheme.{0}) (f : T ⟶ G),
      (∃ g₀ : T ⟶ F1.subscheme, g₀ ≫ F1.subschemeι = f) ↔
        (Scheme.Modules.pullback f).map σ = 0 :=
    fun T f =>
      ((Scheme.scheme_vanishing_representation G B.obj B.property σ).2 T f).1
  refine ⟨I, hfac, ?_⟩
  intro A _instA _instAlg x y hx hy g hfst hsnd
  obtain ⟨N, hN, hgj⟩ := hj A x y hx hy g hfst hsnd
  have hSection :
      (Scheme.Modules.pullback (Module.Grassmannian.toSchemeHom N)).map σ = 0 ↔
        MvPolynomial.eval₂ (Polynomial.C.comp (algebraMap ℂ A))
          (fun i => Polynomial.C (x i) + Polynomial.C (y i) * Polynomial.X) Fpoly = 0 :=
    by
      exact (incidenceScheme_sectionRestriction hV F hF b Fpoly hFpoly A x y N) hN
  have hCoefficients := incidenceScheme_restrictionCoefficients F hF b Fpoly hFpoly A x y
  rw [hfac, hchar]
  rw [hgj]
  exact hSection.trans hCoefficients

end HodgeAtoms
