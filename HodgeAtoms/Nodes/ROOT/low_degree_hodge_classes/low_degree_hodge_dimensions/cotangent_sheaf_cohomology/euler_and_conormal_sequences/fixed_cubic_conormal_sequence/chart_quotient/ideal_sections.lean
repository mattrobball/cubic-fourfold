module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Quotient
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.cotangent_sheaf_cohomology.euler_and_conormal_sequences.fixed_cubic_conormal_sequence.chart_quotient.chart_map_kernel
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurfaceInclusion

@[expose] public section

open AlgebraicGeometry HomogeneousLocalization

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

@[blueprint "ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.cotangent_sheaf_cohomology.euler_and_conormal_sequences.fixed_cubic_conormal_sequence.chart_quotient.ideal_sections"]
theorem chart_quotient_ideal_sections
    (F : MvPolynomial (Fin 6) ℂ) (hF0 : F ≠ 0)
    (hF : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (j : Fin 6) :
    RingHom.ker ((cubicHypersurfaceInclusion F hF0 hF).app
      (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (MvPolynomial.X j))).hom =
      (Ideal.span {(HomogeneousLocalization.Away.mk
        (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)
        ((MvPolynomial.mem_homogeneousSubmodule 1 _).2 (MvPolynomial.isHomogeneous_X ℂ j))
        3 F hF)}).map
        (Proj.basicOpenIsoAway (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)
          (MvPolynomial.X j)
          ((MvPolynomial.mem_homogeneousSubmodule 1 _).2 (MvPolynomial.isHomogeneous_X ℂ j))
          (by decide)).hom.hom := by
  let 𝒜 : ℕ → Submodule ℂ (MvPolynomial (Fin 6) ℂ) :=
    MvPolynomial.homogeneousSubmodule (Fin 6) ℂ
  have hI : Ideal.IsHomogeneous 𝒜 (Ideal.span {F}) := by
    apply Ideal.homogeneous_span 𝒜 {F}
    intro x hx
    rcases hx with rfl
    exact ⟨3, hF⟩
  let q := Ideal.Quotient.mkₐ ℂ (Ideal.span {F})
  let ℬ := TauCeti.GradedAlgebra.quotientPiece 𝒜 (Ideal.span {F})
  let _ : GradedRing ℬ :=
    TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece 𝒜 (Ideal.span {F}) hI
  let ψ : 𝒜 →+*ᵍ ℬ :=
    { toRingHom := q.toRingHom
      map_mem := fun {i x} hx => TauCeti.GradedAlgebra.mk_mem_quotientPiece 𝒜 (Ideal.span {F}) hx }
  have hψ : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map ψ := by
    show (HomogeneousIdeal.irrelevant ℬ).toIdeal ≤ ((HomogeneousIdeal.irrelevant 𝒜).map ψ).toIdeal
    rw [HomogeneousIdeal.toIdeal_irrelevant_le]
    intro i hi y hy
    obtain ⟨x, hx, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff 𝒜 (Ideal.span {F})).1 hy
    exact Ideal.mem_map_of_mem _ (HomogeneousIdeal.mem_irrelevant_of_mem 𝒜 hi hx)
  have hx : (MvPolynomial.X j : MvPolynomial (Fin 6) ℂ) ∈ 𝒜 1 :=
    (MvPolynomial.mem_homogeneousSubmodule 1 _).2 (MvPolynomial.isHomogeneous_X ℂ j)
  have hincl : cubicHypersurfaceInclusion F hF0 hF = Proj.map ψ hψ := rfl
  have key := Proj.awayToSection_comp_appLE ψ hψ hx
  have hk := chart_map_kernel F hF0 hF j
  have hψx : ψ (MvPolynomial.X j) ∈ ℬ 1 := ψ.2 hx
  let eB := Proj.basicOpenIsoAway ℬ (ψ (MvPolynomial.X j)) hψx Nat.one_pos
  let eA := Proj.basicOpenIsoAway 𝒜 (MvPolynomial.X j) hx Nat.one_pos
  have hinj : Function.Injective (Proj.awayToSection ℬ (ψ (MvPolynomial.X j))).hom :=
    (CategoryTheory.ConcreteCategory.bijective_of_isIso eB.hom).1
  have hsurj : Function.Surjective eA.hom.hom :=
    (CategoryTheory.ConcreteCategory.bijective_of_isIso eA.hom).2
  have hcomp := congr(CommRingCat.Hom.hom $key)
  rw [hincl]
  change RingHom.ker (Scheme.Hom.appLE (Proj.map ψ hψ) (Proj.basicOpen 𝒜 (MvPolynomial.X j))
    (Proj.basicOpen ℬ (ψ (MvPolynomial.X j))) le_rfl).hom = _
  rw [← Ideal.map_comap_of_surjective _ hsurj (RingHom.ker _), RingHom.comap_ker]
  congr 1
  have : (Scheme.Hom.appLE (Proj.map ψ hψ) (Proj.basicOpen 𝒜 (MvPolynomial.X j))
    (Proj.basicOpen ℬ (ψ (MvPolynomial.X j))) le_rfl).hom.comp eA.hom.hom =
      (Proj.awayToSection ℬ (ψ (MvPolynomial.X j))).hom.comp (Away.map ψ (MvPolynomial.X j)) := by
    exact hcomp
  rw [this, RingHom.ker_comp_of_injective _ hinj]
  exact hk

end HodgeAtoms
