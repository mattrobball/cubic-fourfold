module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.cubic_hypersurface

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.fano_section.linear_ideal_restriction.factor_through_restriction.scheme_hypersurface_definition.api
import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.cubic_hypersurface.api
import TauCeti.RingTheory.GradedAlgebra.HomogeneousLocalization.Dehomogenization

public section

open MvPolynomial CategoryTheory AlgebraicGeometry

/-- For a homogeneous cubic, the spectrum of its dehomogenized quotient admits an
open immersion into the projective hypersurface over the complex base whose open image
is the standard basic open `D₊(x_j)`. This is the standard affine chart comparison,
independent of any smoothness hypothesis. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.complex_points_analytic_manifold.projective_chart_jacobian.smooth_standard_chart.chart_open_immersion"]
theorem «def.ROOT.nonempty.noether_lefschetz_general.complex_points_analytic_manifold.projective_chart_jacobian.smooth_standard_chart.chart_open_immersion»
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (j : Fin 6) (e : Fin 5 ≃ {k : Fin 6 // k ≠ j}) :
    let 𝒜 : ℕ → Submodule ℂ (MvPolynomial (Fin 6) ℂ) :=
      MvPolynomial.homogeneousSubmodule (Fin 6) ℂ
    letI : GradedRing 𝒜 := MvPolynomial.gradedAlgebra
    let hI : Ideal.IsHomogeneous 𝒜 (Ideal.span {F}) := by
      apply Ideal.homogeneous_span 𝒜 {F}
      intro x hx
      rcases hx with rfl
      exact ⟨3, hhom⟩
    let B : ℕ → Submodule ℂ (MvPolynomial (Fin 6) ℂ ⧸ Ideal.span {F}) :=
      fun n => TauCeti.GradedAlgebra.quotientPiece 𝒜 (Ideal.span {F}) n
    letI : GradedRing B :=
      TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece 𝒜 (Ideal.span {F}) hI
    let f : MvPolynomial (Fin 5) ℂ :=
      MvPolynomial.eval₂Hom (algebraMap ℂ (MvPolynomial (Fin 5) ℂ))
        (fun k : Fin 6 => if hk : k = j then MvPolynomial.C 1
          else MvPolynomial.X (e.symm ⟨k, hk⟩)) F
    let S := MvPolynomial (Fin 5) ℂ ⧸ Ideal.span {f}
    ∃ ι : Spec (CommRingCat.of S) ⟶
        («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.left,
      ∃ (_ : IsOpenImmersion ι),
        ι ≫ («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.hom =
          Spec.map (CommRingCat.ofHom (algebraMap ℂ S)) ∧
        ι.opensRange =
          Proj.basicOpen B (Ideal.Quotient.mk (Ideal.span {F}) (MvPolynomial.X j)) := by
  intro 𝒜 hI B f S
  let : GradedAlgebra 𝒜 := MvPolynomial.gradedAlgebra
  let : GradedAlgebra B :=
    TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece 𝒜 (Ideal.span {F}) hI
  let x := Ideal.Quotient.mk (Ideal.span {F}) (X j)
  have hx : x ∈ B 1 :=
    TauCeti.GradedAlgebra.mk_mem_quotientPiece 𝒜 (Ideal.span {F}) (isHomogeneous_X ℂ j)
  have hchart : Nonempty (HomogeneousLocalization.Away B x ≃ₐ[ℂ] S) := by
    let I : HomogeneousIdeal 𝒜 := ⟨Ideal.span {F}, hI⟩
    let reindex := (finSuccAboveEquiv j).trans e.symm
    let ρ := MvPolynomial.renameEquiv ℂ reindex
    have hdehom : ρ.toAlgHom.comp (TauCeti.dehomogenize j) =
        MvPolynomial.aeval (fun k : Fin 6 => if hk : k = j then MvPolynomial.C 1
          else MvPolynomial.X (e.symm ⟨k, hk⟩)) := by
      apply MvPolynomial.algHom_ext
      intro k
      by_cases hk : k = j
      · subst k
        simp [TauCeti.dehomogenize_X]
      · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hk
        simp only [AlgHom.comp_apply, TauCeti.dehomogenize_X, Fin.insertNth_apply_succAbove,
          AlgEquiv.coe_toAlgHom, aeval_X, dite_eq_right (Fin.succAbove_ne j l)]
        exact rename_X reindex l
    have hJ : Ideal.span {f} =
        (I.toIdeal.map (TauCeti.dehomogenize j)).map ρ.toRingHom := by
      change Ideal.span {f} = ((Ideal.span {F}).map (TauCeti.dehomogenize j)).map ρ.toRingHom
      rw [Ideal.map_span, Set.image_singleton, Ideal.map_span, Set.image_singleton]
      exact congrArg (fun p => Ideal.span {p}) (DFunLike.congr_fun hdehom F).symm
    exact ⟨(I.awayEquivDehomogenize j).trans (Ideal.quotientEquivAlg _ _ ρ hJ)⟩
  have hbase : («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.hom =
      Proj.toSpecCoeff B := by
    rw [HodgeAtoms.cubicHypersurface_structureMap_eq]
    exact scheme_hypersurface_subscheme_ι_toSpecCoeff 𝒜 F 3 hhom
  obtain ⟨E⟩ := hchart
  let g := Spec.map (CommRingCat.ofHom E.toRingHom)
  let i := Proj.awayι B x hx one_pos
  have hg : IsIso g :=
    inferInstanceAs (IsIso (Scheme.Spec.mapIso E.toRingEquiv.toCommRingCatIso.op).hom)
  have hi : IsOpenImmersion i :=
    inferInstanceAs (IsOpenImmersion (Proj.awayι B x hx one_pos))
  have hgi : IsOpenImmersion (g ≫ i) := inferInstance
  have hcomp : (g ≫ i) ≫ Proj.toSpecCoeff B =
      Spec.map (CommRingCat.ofHom (algebraMap ℂ S)) := by
    rw [Category.assoc, show i ≫ Proj.toSpecCoeff B =
        Spec.map (CommRingCat.ofHom (algebraMap ℂ (HomogeneousLocalization.Away B x))) from
      Proj.awayι_toSpecCoeff B hx one_pos, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    exact RingHom.ext E.commutes
  refine ⟨g ≫ i, hgi, ?_, ?_⟩
  · exact (congrArg (fun m : Proj B ⟶ _ => (g ≫ i) ≫ m) hbase).trans hcomp
  · exact (Scheme.Hom.opensRange_comp_of_isIso g i).trans (Proj.opensRange_awayι B x hx one_pos)
