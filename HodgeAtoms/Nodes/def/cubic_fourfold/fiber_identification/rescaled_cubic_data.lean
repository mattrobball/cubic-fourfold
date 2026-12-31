module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».cubic_fourfold.fiber_identification.cubic_inclusion_structure
import HodgeAtoms.Nodes.«def».cubic_fourfold.fiber_identification.graded_inverse_proj
import HodgeAtoms.Nodes.«def».cubic_fourfold.fiber_identification.graded_quotient_inverse
import HodgeAtoms.Nodes.«def».cubic_fourfold.fiber_identification.hyperplane_bundle.serre_twist_pullback
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Pullback
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurfaceInclusion

@[expose] public section

open AlgebraicGeometry CategoryTheory

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms

/-- Let `R = ℂ[x₀, …, x₅]` with its total-degree grading, and let `F` and `G` be nonzero
homogeneous cubics in `R₃` generating the same principal homogeneous ideal `(G) = (F)`.
Then there is a canonical isomorphism `ψ : H_G ≅ H_F` over `Spec ℂ` whose inverse is induced
by the canonical graded ring map `α : R/(G) → R/(F)`. It commutes with the inclusions into
`ℙ⁵_ℂ`, identifies the Serre twists `O(1)`, and the `O(1)` comparison maps for `G` and `α`
are isomorphisms. -/
@[blueprint "def.cubic_fourfold.fiber_identification.rescaled_cubic_data"]
theorem rescaled_cubic_data
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (G : MvPolynomial (Fin 6) ℂ) (hG : G ≠ 0)
    (hhomG : G ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hI : Ideal.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (Ideal.span {F}))
    (hJ : Ideal.IsHomogeneous (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (Ideal.span {G}))
    (hJI : Ideal.span {G} = Ideal.span {F}) :
    let R := MvPolynomial (Fin 6) ℂ
    let 𝒜 : ℕ → Submodule ℂ R := MvPolynomial.homogeneousSubmodule (Fin 6) ℂ
    let P5 := Proj 𝒜
    let I : Ideal R := Ideal.span {F}
    let J : Ideal R := Ideal.span {G}
    let ℬ := TauCeti.GradedAlgebra.quotientPiece 𝒜 I
    let 𝒞 := TauCeti.GradedAlgebra.quotientPiece 𝒜 J
    letI : GradedRing ℬ := TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece 𝒜 I hI
    letI : GradedRing 𝒞 := TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece 𝒜 J hJ
    let H := («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1
    let jF : H.left ⟶ P5 := cubicHypersurfaceInclusion F hF hhom
    let OH : H.left.Modules := Proj.twistingSheaf ℬ 1
    let HG := («def.parameter_space_of_cubics.cubic_hypersurface» G hG hhomG).1
    let jG : HG.left ⟶ P5 := cubicHypersurfaceInclusion G hG hhomG
    let OHG : HG.left.Modules := Proj.twistingSheaf 𝒞 1
    let fF : 𝒜 →+*ᵍ ℬ :=
      { toRingHom := (Ideal.Quotient.mkₐ ℂ I).toRingHom
        map_mem := fun {_ _} hr => TauCeti.GradedAlgebra.mk_mem_quotientPiece 𝒜 I hr }
    let fG : 𝒜 →+*ᵍ 𝒞 :=
      { toRingHom := (Ideal.Quotient.mkₐ ℂ J).toRingHom
        map_mem := fun {_ _} hr => TauCeti.GradedAlgebra.mk_mem_quotientPiece 𝒜 J hr }
    ∀ (hfF : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map fF)
      (hfG : HomogeneousIdeal.irrelevant 𝒞 ≤ (HomogeneousIdeal.irrelevant 𝒜).map fG)
      (_ : IsIso (Proj.pullbackTwistingSheafMap fF hfF 1)),
      ∃ (ψ : HG ≅ H) (α : 𝒞 →+*ᵍ ℬ)
        (hα : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒞).map α),
        (∀ r : R, α.toRingHom (Ideal.Quotient.mk J r) = Ideal.Quotient.mk I r) ∧
        Proj.map α hα = ψ.inv.left ∧
        ψ.hom.left ≫ jF = jG ∧
        ψ.inv.left ≫ jG = jF ∧
        Nonempty ((Scheme.Modules.pullback ψ.hom.left).obj OH ≅ OHG) ∧
        IsIso (Proj.pullbackTwistingSheafMap fG hfG 1) ∧
        IsIso (Proj.pullbackTwistingSheafMap α hα 1) := by
  intro R 𝒜 P5 I J ℬ 𝒞 H jF OH HG jG OHG fF fG hfF hfG hδF
  let _ : GradedRing ℬ := TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece 𝒜 I hI
  let _ : GradedRing 𝒞 := TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece 𝒜 J hJ
  obtain ⟨α, β, hα, hβ, hαmk, hβmk, hαβ, hβα⟩ :=
    exists_gradedQuotient_inverse 𝒜 I J hI hJ hJI
  have hαq : fF = α.comp fG := DFunLike.ext _ _ fun r => (hαmk r).symm
  have hβq : fG = β.comp fF := DFunLike.ext _ _ fun r => (hβmk r).symm
  have hδG : IsIso (Proj.pullbackTwistingSheafMap fG hfG 1) :=
    («def.cubic_fourfold.fiber_identification.hyperplane_bundle.serre_twist_pullback»
      G hG hhomG).2
  obtain ⟨hψ1, hψ2, hj1, hj2, hδα', hδβ'⟩ := gradedInverse_proj
    fF hfF fG hfG α hα β hβ hαβ hβα hαq hβq 1 hδF hδG
  let ψL : HG.left ≅ H.left :=
    { hom := Proj.map β hβ
      inv := Proj.map α hα
      hom_inv_id := hψ1
      inv_hom_id := hψ2 }
  have hj1' : ψL.hom ≫ jF = jG := hj1
  have hw : ψL.hom ≫ H.hom = HG.hom := by
    have h1 : jF ≫ (relativeProjOverComplex (MvPolynomial (Fin 6) ℂ)
        (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)).hom = H.hom :=
      cubicHypersurfaceInclusion_comp_structure F hF hhom
    have h2 : jG ≫ (relativeProjOverComplex (MvPolynomial (Fin 6) ℂ)
        (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)).hom = HG.hom :=
      cubicHypersurfaceInclusion_comp_structure G hG hhomG
    rw [← h1, ← h2, ← hj1']
    exact (Category.assoc _ _ _).symm
  obtain ⟨ψ, hψhom, hψinv⟩ : ∃ ψ : HG ≅ H,
      ψ.hom.left = Proj.map β hβ ∧ ψ.inv.left = Proj.map α hα :=
    ⟨Over.isoMk ψL hw, rfl, rfl⟩
  have hj1ψ : ψ.hom.left ≫ jF = jG := by
    rw [hψhom]
    exact hj1
  have hj2ψ : ψ.inv.left ≫ jG = jF := by
    rw [hψinv]
    exact hj2
  refine ⟨ψ, α, hα, hαmk, hψinv.symm, hj1ψ, hj2ψ, ?_, hδG, hδα'⟩
  rw [hψhom]
  exact ⟨@asIso _ _ _ _ (Proj.pullbackTwistingSheafMap β hβ 1) hδβ'⟩

end HodgeAtoms
