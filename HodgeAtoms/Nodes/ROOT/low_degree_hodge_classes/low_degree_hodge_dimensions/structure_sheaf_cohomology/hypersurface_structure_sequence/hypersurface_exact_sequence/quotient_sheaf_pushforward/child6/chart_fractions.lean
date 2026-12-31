module

public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.structure_sheaf_cohomology.hypersurface_structure_sequence.hypersurface_exact_sequence.quotient_sheaf_pushforwardChild2
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.structure_sheaf_cohomology.hypersurface_structure_sequence.hypersurface_exact_sequence.quotient_sheaf_pushforwardChild3
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.structure_sheaf_cohomology.hypersurface_structure_sequence.hypersurface_exact_sequence.quotient_sheaf_pushforwardChild4
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.structure_sheaf_cohomology.hypersurface_structure_sequence.hypersurface_exact_sequence.associated_sheaf_exact.chart_tilde_identification.graded_module_induced_sheaf_morphism
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurfaceInclusion.api
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.coherent_dolbeault_comparison.projective_coherent_resolution.exact_sheafification.associated_graded_module_sheaf_functor.c1

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurfaceInclusion

public section

noncomputable section

open CategoryTheory Opposite AlgebraicGeometry HomogeneousLocalization

namespace HodgeAtoms

local notation "R" => MvPolynomial (Fin 6) ℂ
local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin 6) ℂ
local notation "𝒜ℤ" => MvPolynomial.weightedHomogeneousSubmodule ℂ (1 : Fin 6 → ℤ)

attribute [local instance] MvPolynomial.gradedAlgebra MvPolynomial.weightedGradedAlgebra

/-- Given the canonical regular-module identification on Proj, the associated sheaf of the
graded quotient is the pushforward of the structure sheaf of the cubic hypersurface. The
identification is compatible with the quotient map and is canonical on every positive-degree
standard open. -/
@[blueprint "ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.structure_sheaf_cohomology.hypersurface_structure_sequence.hypersurface_exact_sequence.quotient_sheaf_pushforward.child6.chart_fractions"]
theorem quotientSheafPushforwardBetaChartFractions
    (F : R) (hF : F ≠ 0) (hhom : F ∈ 𝒜 3)
    (α : associatedGradedModuleSheafOnProj 𝒜ℤ ⟶
      SheafOfModules.unit (Proj 𝒜).ringCatSheaf)
    (hα : IsIso α)
    (hαChart :
      ∀ (f : R) (d : ℕ) (hd : 0 < d) (hf : f ∈ 𝒜 d),
        (∀ (k : ℕ) (m : R) (hm : m ∈ 𝒜 (k • d)),
          ∃ s : (associatedGradedModuleSheafOnProj 𝒜ℤ).val.obj
              (op (Proj.basicOpen 𝒜 f)),
            (∀ y : Proj.basicOpen 𝒜 f,
              ∃ hden : f ^ k ∉ y.1.asHomogeneousIdeal,
                s.1 y = LocalizedModule.mk m ⟨f ^ k, hden⟩) ∧
            α.val.app (op (Proj.basicOpen 𝒜 f)) s =
              (Proj.basicOpenIsoAway 𝒜 f hf hd).hom (Away.mk 𝒜 hf k m hm)) ∧
        (∀ t : (associatedGradedModuleSheafOnProj 𝒜ℤ).val.obj
              (op (Proj.basicOpen 𝒜 f)),
          ∃ (k : ℕ) (m : R) (hm : m ∈ 𝒜 (k • d)),
            (∀ y : Proj.basicOpen 𝒜 f,
              ∃ hden : f ^ k ∉ y.1.asHomogeneousIdeal,
                t.1 y = LocalizedModule.mk m ⟨f ^ k, hden⟩) ∧
            α.val.app (op (Proj.basicOpen 𝒜 f)) t =
              (Proj.basicOpenIsoAway 𝒜 f hf hd).hom (Away.mk 𝒜 hf k m hm)))     :
    let A := R ⧸ Ideal.span {F}
    let q : R →ₐ[ℂ] A := Ideal.Quotient.mkₐ ℂ (Ideal.span {F})
    let ℬ := TauCeti.GradedAlgebra.quotientPiece 𝒜 (Ideal.span {F})
    let grading := quotientAlgebraIntegerGrading F hF hhom
    have hI : Ideal.IsHomogeneous 𝒜 (Ideal.span {F}) :=
      Ideal.homogeneous_span 𝒜 {F} (by rintro x rfl; exact ⟨3, hhom⟩)
    letI : GradedRing ℬ :=
      TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece 𝒜 (Ideal.span {F}) hI
    letI : DirectSum.Decomposition grading :=
      (quotientAlgebraIntegerGrading_isInternal F hF hhom).chooseDecomposition
    letI : SetLike.GradedSMul 𝒜ℤ grading :=
      quotientAlgebraIntegerGrading_gradedSMul F hF hhom
    let qlin : R →ₗ[R] A := Algebra.linearMap R A
    let hψ : LinearMap.IsHomogeneous qlin 𝒜ℤ grading 0 :=
      quotientAlgebraQuotientMap_isHomogeneous F hF hhom
    let Rtilde := associatedGradedModuleSheafOnProj 𝒜ℤ
    let Atilde := associatedGradedModuleSheafOnProj grading
    let qTilde := gradedModuleInducedSheafMorphism 𝒜ℤ grading qlin hψ
    let X := («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.left
    let i := cubicHypersurfaceInclusion F hF hhom
    let OX := SheafOfModules.unit X.ringCatSheaf
    let iPush := (Scheme.Modules.pushforward i).obj OX
    let iSharp := SheafOfModules.unitToPushforwardObjUnit i.toRingCatSheafHom
    ∀ (β : Atilde ⟶ iPush) (hβ : IsIso β)
        (hcomm : qTilde ≫ β = α ≫ iSharp),
      ∀ (f : R) (d : ℕ) (hd : 0 < d) (hf : f ∈ 𝒜 d),
        let hqf : q f ∈ ℬ d := TauCeti.GradedAlgebra.mk_mem_quotientPiece 𝒜 (Ideal.span {F}) hf
        ∃ e : i ⁻¹ᵁ Proj.basicOpen 𝒜 f = Proj.basicOpen ℬ (q f),
          (∀ (k : ℕ) (a : A) (ha : a ∈ ℬ (k • d)),
            ∃ s : Atilde.val.obj (op (Proj.basicOpen 𝒜 f)),
              (∀ y : Proj.basicOpen 𝒜 f,
                ∃ hden : f ^ k ∉ y.1.asHomogeneousIdeal,
                  s.1 y = LocalizedModule.mk a ⟨f ^ k, hden⟩) ∧
              β.val.app (op (Proj.basicOpen 𝒜 f)) s =
                X.presheaf.map (eqToHom e).op
                  ((Proj.basicOpenIsoAway ℬ (q f) hqf hd).hom
                    (Away.mk ℬ hqf k a ha))) := by
  intro A q ℬ grading hI qlin hψ Rtilde Atilde qTilde X i OX iPush iSharp β hβ hcomm f d hd hf hqf
  letI : GradedRing ℬ :=
    TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece 𝒜 (Ideal.span {F}) hI
  letI : DirectSum.Decomposition grading :=
    (quotientAlgebraIntegerGrading_isInternal F hF hhom).chooseDecomposition
  letI : SetLike.GradedSMul 𝒜ℤ grading :=
    quotientAlgebraIntegerGrading_gradedSMul F hF hhom
  obtain ⟨e, he⟩ := cubicHypersurfaceInclusion_awayToSection_appLE F hF hhom f hd hf
  refine ⟨e, fun k a ha => ?_⟩
  obtain ⟨m, hm, hma⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff 𝒜 (Ideal.span {F})).1 ha
  obtain ⟨sR, hsRpt, hsRα⟩ := (hαChart f d hd hf).1 k m hm
  refine ⟨qTilde.val.app (op (Proj.basicOpen 𝒜 f)) sR, fun y => ?_, ?_⟩
  · obtain ⟨hden, hy⟩ := hsRpt y
    refine ⟨hden, ?_⟩
    have hpt := associatedGradedModuleSheafFunctor_map_id_and_pointwise.2
      𝒜ℤ grading qlin hψ (op (Proj.basicOpen 𝒜 f)) sR y
    rw [hpt, hy, LocalizedModule.map_mk]
    congr 1
  · have hcomm_app : β.val.app (op (Proj.basicOpen 𝒜 f))
          (qTilde.val.app (op (Proj.basicOpen 𝒜 f)) sR) =
        iSharp.val.app (op (Proj.basicOpen 𝒜 f))
          (α.val.app (op (Proj.basicOpen 𝒜 f)) sR) := by
      have h := congrArg (fun φ => φ.val.app (op (Proj.basicOpen 𝒜 f))) hcomm
      exact CategoryTheory.congr_fun h sR
    rw [hcomm_app, hsRα]
    have happ := he k m hm
    have hmk : HomogeneousLocalization.Away.mk ℬ hqf k a ha =
        HomogeneousLocalization.Away.mk ℬ hqf k (q m)
          (TauCeti.GradedAlgebra.mk_mem_quotientPiece 𝒜 (Ideal.span {F}) hm) := by
      congr 1
      show a = (Ideal.Quotient.mkₐ ℂ (Ideal.span {F})) m
      simp only [Ideal.Quotient.mkₐ_eq_mk]
      exact hma.symm
    have hiSharp : ∀ z, iSharp.val.app (op (Proj.basicOpen 𝒜 f)) z =
        (i.app (Proj.basicOpen 𝒜 f)).hom z := fun z => rfl
    have htrans : ∀ w : X.presheaf.obj (op (i ⁻¹ᵁ Proj.basicOpen 𝒜 f)),
        X.presheaf.map (eqToHom e).op (X.presheaf.map (homOfLE e.ge).op w) = w := by
      intro w
      rw [← CategoryTheory.Functor.map_comp_apply]
      have hmorph : (homOfLE e.ge).op ≫ (eqToHom e).op =
          𝟙 (op (i ⁻¹ᵁ Proj.basicOpen 𝒜 f)) := Subsingleton.elim _ _
      rw [hmorph, CategoryTheory.Functor.map_id, CategoryTheory.ConcreteCategory.id_apply]
    exact (hiSharp _).trans ((htrans _).symm.trans
      ((congrArg (X.presheaf.map (eqToHom e).op) happ).trans
        (congrArg (X.presheaf.map (eqToHom e).op)
          (congrArg (fun t => (Proj.basicOpenIsoAway ℬ (q f) hqf hd).hom t) hmk.symm))))

end HodgeAtoms
