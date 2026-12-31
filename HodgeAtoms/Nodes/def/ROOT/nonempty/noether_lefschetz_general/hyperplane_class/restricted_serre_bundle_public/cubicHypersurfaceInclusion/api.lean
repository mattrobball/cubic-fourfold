module

public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurfaceInclusion
import all HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurfaceInclusion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.curve_classes.proj_quotient_points

public section

noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The cubic hypersurface inclusion is the morphism of projective spectra induced by the
graded quotient map `R → R/(F)`: the preimage of `D₊(f)` is `D₊(q f)`, and on sections over
this standard open it sends the homogeneous fraction `m / f^k` to `q m / (q f)^k`. -/
theorem cubicHypersurfaceInclusion_awayToSection_appLE
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (f : MvPolynomial (Fin 6) ℂ) {d : ℕ} (hd : 0 < d)
    (hf : f ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ d) :
    let 𝒜 : ℕ → Submodule ℂ (MvPolynomial (Fin 6) ℂ) :=
      MvPolynomial.homogeneousSubmodule (Fin 6) ℂ
    let q : (MvPolynomial (Fin 6) ℂ) →ₐ[ℂ] ((MvPolynomial (Fin 6) ℂ) ⧸ Ideal.span {F}) :=
      Ideal.Quotient.mkₐ ℂ (Ideal.span {F})
    let ℬ := TauCeti.GradedAlgebra.quotientPiece 𝒜 (Ideal.span {F})
    have hI : Ideal.IsHomogeneous 𝒜 (Ideal.span {F}) :=
      Ideal.homogeneous_span 𝒜 {F} (by rintro x rfl; exact ⟨3, hhom⟩)
    letI : GradedRing ℬ :=
      TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece 𝒜 (Ideal.span {F}) hI
    let hqf : q f ∈ ℬ d := TauCeti.GradedAlgebra.mk_mem_quotientPiece 𝒜 (Ideal.span {F}) hf
    ∃ e : (cubicHypersurfaceInclusion F hF hhom) ⁻¹ᵁ Proj.basicOpen 𝒜 f =
        Proj.basicOpen ℬ (q f),
      ∀ (k : ℕ) (m : MvPolynomial (Fin 6) ℂ) (hm : m ∈ 𝒜 (k • d)),
        Scheme.Hom.appLE (cubicHypersurfaceInclusion F hF hhom)
            (Proj.basicOpen 𝒜 f) (Proj.basicOpen ℬ (q f)) e.ge
            ((Proj.basicOpenIsoAway 𝒜 f hf hd).hom (HomogeneousLocalization.Away.mk 𝒜 hf k m hm)) =
          (Proj.basicOpenIsoAway ℬ (q f) hqf hd).hom
            (HomogeneousLocalization.Away.mk ℬ hqf k (q m)
              (TauCeti.GradedAlgebra.mk_mem_quotientPiece 𝒜 (Ideal.span {F}) hm)) := by
  let 𝒜 : ℕ → Submodule ℂ (MvPolynomial (Fin 6) ℂ) :=
    MvPolynomial.homogeneousSubmodule (Fin 6) ℂ
  have hI : Ideal.IsHomogeneous 𝒜 (Ideal.span {F}) :=
    Ideal.homogeneous_span 𝒜 {F} (by rintro x rfl; exact ⟨3, hhom⟩)
  let q := Ideal.Quotient.mkₐ ℂ (Ideal.span {F})
  let ℬ := TauCeti.GradedAlgebra.quotientPiece 𝒜 (Ideal.span {F})
  letI : GradedRing ℬ :=
    TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece 𝒜 (Ideal.span {F}) hI
  let φ : 𝒜 →+*ᵍ ℬ :=
    { toRingHom := q.toRingHom
      map_mem := fun {i x} hx =>
        TauCeti.GradedAlgebra.mk_mem_quotientPiece 𝒜 (Ideal.span {F}) hx }
  have hf_irr : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map φ := by
    show (HomogeneousIdeal.irrelevant ℬ).toIdeal ≤
      ((HomogeneousIdeal.irrelevant 𝒜).map φ).toIdeal
    rw [HomogeneousIdeal.toIdeal_irrelevant_le]
    intro i hi y hy
    obtain ⟨x, hx, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff 𝒜 (Ideal.span {F})).1 hy
    exact Ideal.mem_map_of_mem _ (HomogeneousIdeal.mem_irrelevant_of_mem 𝒜 hi hx)
  have hi : cubicHypersurfaceInclusion F hF hhom = Proj.map φ hf_irr := rfl
  refine ⟨by rw [hi]; exact Proj.map_preimage_basicOpen φ hf_irr f, fun k m hm => ?_⟩
  have key : Scheme.Hom.appLE (Proj.map φ hf_irr) (Proj.basicOpen 𝒜 f)
        (Proj.basicOpen ℬ (φ f)) (by rfl)
        ((Proj.basicOpenIsoAway 𝒜 f hf hd).hom
          (HomogeneousLocalization.Away.mk 𝒜 hf k m hm)) =
      (Proj.basicOpenIsoAway ℬ (φ f) (φ.map_mem hf) hd).hom
        (HomogeneousLocalization.Away.mk ℬ (φ.map_mem hf) k (φ m) (φ.map_mem hm)) := by
    simp only [Proj.basicOpenIsoAway_hom]
    have key2 := CategoryTheory.congr_fun (Proj.awayToSection_comp_appLE φ hf_irr hf)
      (HomogeneousLocalization.Away.mk 𝒜 hf k m hm)
    simp only [CategoryTheory.ConcreteCategory.comp_apply, CommRingCat.hom_ofHom,
      HomogeneousLocalization.Away.map_mk] at key2
    exact key2
  exact key

/-- A point of `Proj R`, for `R = ℂ[x_0, …, x_5]` with its total-degree grading, lies in the
range of the cubic hypersurface inclusion if and only if its homogeneous prime contains
`F` (equivalently, by `Proj.mem_basicOpen`, it does not lie in `D₊(F)`). -/
theorem mem_range_cubicHypersurfaceInclusion_iff
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (p : Proj (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)) :
    p ∈ Set.range (cubicHypersurfaceInclusion F hF hhom).base ↔
      F ∈ p.asHomogeneousIdeal := by
  let 𝒜 : ℕ → Submodule ℂ (MvPolynomial (Fin 6) ℂ) :=
    MvPolynomial.homogeneousSubmodule (Fin 6) ℂ
  have hI : Ideal.IsHomogeneous 𝒜 (Ideal.span {F}) :=
    Ideal.homogeneous_span 𝒜 {F} (by rintro x rfl; exact ⟨3, hhom⟩)
  let q := Ideal.Quotient.mkₐ ℂ (Ideal.span {F})
  let ℬ := TauCeti.GradedAlgebra.quotientPiece 𝒜 (Ideal.span {F})
  letI : GradedRing ℬ :=
    TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece 𝒜 (Ideal.span {F}) hI
  let φ : 𝒜 →+*ᵍ ℬ :=
    { toRingHom := q.toRingHom
      map_mem := fun {i x} hx =>
        TauCeti.GradedAlgebra.mk_mem_quotientPiece 𝒜 (Ideal.span {F}) hx }
  have hf_irr : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map φ := by
    show (HomogeneousIdeal.irrelevant ℬ).toIdeal ≤
      ((HomogeneousIdeal.irrelevant 𝒜).map φ).toIdeal
    rw [HomogeneousIdeal.toIdeal_irrelevant_le]
    intro i hi y hy
    obtain ⟨x, hx, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff 𝒜 (Ideal.span {F})).1 hy
    exact Ideal.mem_map_of_mem _ (HomogeneousIdeal.mem_irrelevant_of_mem 𝒜 hi hx)
  have hsurj : Function.Surjective φ :=
    Ideal.Quotient.mkₐ_surjective (R₁ := ℂ) (Ideal.span {F})
  have hφ : ∀ a : MvPolynomial (Fin 6) ℂ,
      φ a = Ideal.Quotient.mk (Ideal.span {F}) a := fun a => rfl
  refine (mem_range_proj_map_iff φ hf_irr hsurj p).trans ?_
  constructor
  · intro hp
    exact hp F (by
      rw [hφ]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self F))
  · intro hp a ha
    have hpF : F ∈ (show ProjectiveSpectrum 𝒜 from p).asHomogeneousIdeal.toIdeal := hp
    have haF : a ∈ Ideal.span {F} := by
      rw [hφ] at ha
      exact Ideal.Quotient.eq_zero_iff_mem.mp ha
    exact (Ideal.span_singleton_le_iff_mem _).mpr hpF haF

end HodgeAtoms
