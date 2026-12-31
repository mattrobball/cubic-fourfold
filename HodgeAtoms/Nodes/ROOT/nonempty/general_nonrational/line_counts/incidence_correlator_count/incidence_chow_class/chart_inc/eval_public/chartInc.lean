module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.incidence_chow_class.chart_w55_public.chartW55_properties
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.sheaf_unit_section_public.unitToMod
public import Mathlib.RingTheory.LocalProperties.Projective
import TauCeti.AlgebraicGeometry.Chow.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.Dominant
public import TauCeti.RingTheory.RegularLocalRing.Basic


@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace MonoidalCategory Order
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow
open scoped TensorProduct Classical AlgebraicGeometry.Scheme.Modules

namespace HodgeAtoms.IncidenceChowClass

open HodgeAtoms.LineIncidence

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The affine chart `chartInc r s a b : Spec (Localization.Away (chartMinor r s a b)) ⟶ Inc`,
where `Inc = (ℙ⁵ × ℙ⁵) ∖ Δ` is the open complement of the diagonal in the product of two
copies of `ProjectiveSpace (Fin 6) (Spec ℂ)`. Here `chartMinor r s a b =
uCoord r a * vCoord s b - uCoord r b * vCoord s a` in `ℂ[Fin 5 ⊕ Fin 5]`, `chartW55 r s` is
the standard product chart `Spec ℂ[Fin 5 ⊕ Fin 5] ⟶ W55` covering `U_r × U_s`, and the local
`cmpW55 : W55 ⟶ ℙ⁵ × ℙ⁵` in the body is `pullback.map` of `(standardProjectiveComparison 5).hom`
on both factors and the identity on `Spec ℂ`. -/
def chartInc (r s a b : Fin 6) :
    let P5 : Scheme.{0} := ProjectiveSpace (Fin 6) (Spec (CommRingCat.of ℂ))
    let toBaseP5 : P5 ⟶ Spec (CommRingCat.of ℂ) :=
      ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of ℂ))
    let Prod : Scheme.{0} := pullback toBaseP5 toBaseP5
    let diagP5 : P5 ⟶ Prod := pullback.diagonal toBaseP5
    let UopenP5 : Prod.Opens := ⟨(Set.range diagP5)ᶜ,
      isOpen_compl_iff.mpr diagP5.isClosedEmbedding.isClosed_range⟩
    Spec (CommRingCat.of (Localization.Away (chartMinor r s a b))) ⟶ UopenP5.toScheme :=
  let P5_std := (standardProjectiveO1 5).1
  let W55 := pullback P5_std.hom P5_std.hom
  let P5 : Scheme.{0} := ProjectiveSpace (Fin 6) (Spec (CommRingCat.of ℂ))
  let toBaseP5 : P5 ⟶ Spec (CommRingCat.of ℂ) :=
    ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of ℂ))
  let Prod : Scheme.{0} := pullback toBaseP5 toBaseP5
  let diagP5 : P5 ⟶ Prod := pullback.diagonal toBaseP5
  let UopenP5 : Prod.Opens := ⟨(Set.range diagP5)ᶜ,
    isOpen_compl_iff.mpr diagP5.isClosedEmbedding.isClosed_range⟩
  let cmp := standardProjectiveComparison 5
  have hcmp : cmp.hom ≫ toBaseP5 = P5_std.hom := by
    have h1 : cmp.hom ≫ toBaseP5 = Proj.projToSpec (Fin 6) ℂ :=
      IsPullback.isoPullback_hom_fst _
    have hProj : P5_std.hom = Proj.projToSpec (Fin 6) ℂ := by
      change Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) = _
      rw [Proj.toSpecCoeff_def]
      rfl
    exact h1.trans hProj.symm
  let cmpW55 : W55 ⟶ Prod :=
    pullback.map P5_std.hom P5_std.hom toBaseP5 toBaseP5 cmp.hom cmp.hom (𝟙 _)
      (by rw [Category.comp_id, hcmp]) (by rw [Category.comp_id, hcmp])
  IsOpenImmersion.lift UopenP5.ι
    (Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ)
      (Localization.Away (chartMinor r s a b)))) ≫ chartW55 r s ≫ cmpW55)
    (by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨q, rfl⟩
      change cmpW55 (chartW55 r s (Spec.map (CommRingCat.ofHom (algebraMap _ _)) q)) ∉ Set.range diagP5
      rw [(chartW55_properties r s).2.2.2.2]
      push_neg
      refine ⟨a, b, ?_⟩
      change algebraMap (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ)
          (Localization.Away (chartMinor r s a b)) (chartMinor r s a b) ∉ q.asIdeal
      intro hmem
      exact q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem
        (IsLocalization.Away.algebraMap_isUnit (chartMinor r s a b))))

/-- `chartInc r s a b : Spec (Localization.Away (chartMinor r s a b)) ⟶ Inc` is an open
immersion, where `chartInc` and `chartMinor` are as in the definition above. -/
instance chartInc_isOpenImmersion (r s a b : Fin 6) : IsOpenImmersion (chartInc r s a b) := by
  let P5_std := (standardProjectiveO1 5).1
  let W55 := pullback P5_std.hom P5_std.hom
  let P5 : Scheme.{0} := ProjectiveSpace (Fin 6) (Spec (CommRingCat.of ℂ))
  let toBaseP5 : P5 ⟶ Spec (CommRingCat.of ℂ) :=
    ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of ℂ))
  let Prod : Scheme.{0} := pullback toBaseP5 toBaseP5
  let diagP5 : P5 ⟶ Prod := pullback.diagonal toBaseP5
  let UopenP5 : Prod.Opens := ⟨(Set.range diagP5)ᶜ,
    isOpen_compl_iff.mpr diagP5.isClosedEmbedding.isClosed_range⟩
  let cmp := standardProjectiveComparison 5
  have hcmp : cmp.hom ≫ toBaseP5 = P5_std.hom := by
    have h1 : cmp.hom ≫ toBaseP5 = Proj.projToSpec (Fin 6) ℂ :=
      IsPullback.isoPullback_hom_fst _
    have hProj : P5_std.hom = Proj.projToSpec (Fin 6) ℂ := by
      change Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) = _
      rw [Proj.toSpecCoeff_def]
      rfl
    exact h1.trans hProj.symm
  let cmpW55 : W55 ⟶ Prod :=
    pullback.map P5_std.hom P5_std.hom toBaseP5 toBaseP5 cmp.hom cmp.hom (𝟙 _)
      (by rw [Category.comp_id, hcmp]) (by rw [Category.comp_id, hcmp])
  haveI : IsIso cmpW55 := by
    let invW : Prod ⟶ W55 :=
      pullback.map toBaseP5 toBaseP5 P5_std.hom P5_std.hom cmp.inv cmp.inv (𝟙 _)
        (by rw [Category.comp_id, ← hcmp, ← Category.assoc, cmp.inv_hom_id, Category.id_comp])
        (by rw [Category.comp_id, ← hcmp, ← Category.assoc, cmp.inv_hom_id, Category.id_comp])
    exact ⟨⟨invW, by apply pullback.hom_ext <;> simp [cmpW55, invW],
      by apply pullback.hom_ext <;> simp [cmpW55, invW]⟩⟩
  have hComp : chartInc r s a b ≫ UopenP5.ι =
      Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ)
        (Localization.Away (chartMinor r s a b)))) ≫ chartW55 r s ≫ cmpW55 :=
    IsOpenImmersion.lift_fac _ _ _
  haveI : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap (MvPolynomial (Fin 5 ⊕ Fin 5) ℂ)
      (Localization.Away (chartMinor r s a b))))) :=
    IsOpenImmersion.of_isLocalization (chartMinor r s a b)
  haveI : IsOpenImmersion (chartInc r s a b ≫ UopenP5.ι) := by
    rw [hComp]; infer_instance
  exact IsOpenImmersion.of_comp (chartInc r s a b) UopenP5.ι



lemma cmpW55_isIso_aux :
    let P5_std := (standardProjectiveO1 5).1
    let toBaseP5 := ProjectiveSpace.toBase (Fin 6) (Spec (CommRingCat.of ℂ))
    let cmp := standardProjectiveComparison 5
    have hcmp : cmp.hom ≫ toBaseP5 = P5_std.hom := by
      have h1 : cmp.hom ≫ toBaseP5 = Proj.projToSpec (Fin 6) ℂ :=
        IsPullback.isoPullback_hom_fst _
      have hProj : P5_std.hom = Proj.projToSpec (Fin 6) ℂ := by
        change Proj.toSpecCoeff (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) = _
        rw [Proj.toSpecCoeff_def]
        rfl
      exact h1.trans hProj.symm
    IsIso (pullback.map P5_std.hom P5_std.hom toBaseP5 toBaseP5 cmp.hom cmp.hom (𝟙 _)
      (by rw [Category.comp_id, hcmp]) (by rw [Category.comp_id, hcmp])) := by
  intro P5_std toBaseP5 cmp hcmp
  let invW : pullback toBaseP5 toBaseP5 ⟶ pullback P5_std.hom P5_std.hom :=
    pullback.map toBaseP5 toBaseP5 P5_std.hom P5_std.hom cmp.inv cmp.inv (𝟙 _)
      (by rw [Category.comp_id, ← hcmp, ← Category.assoc, cmp.inv_hom_id, Category.id_comp])
      (by rw [Category.comp_id, ← hcmp, ← Category.assoc, cmp.inv_hom_id, Category.id_comp])
  exact ⟨⟨invW, by apply pullback.hom_ext <;> simp [invW],
    by apply pullback.hom_ext <;> simp [invW]⟩⟩


end HodgeAtoms.IncidenceChowClass
end
end
