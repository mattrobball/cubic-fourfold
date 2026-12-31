module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».concept.stable_map_polarization.data_leaf1
public import TauCeti.AlgebraicGeometry.LineBundle.ProjectiveMap.UniversalProperty
public import TauCeti.AlgebraicGeometry.LineBundle.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.NonvanishingLocus

public section

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry

namespace HodgeAtoms.Stack

/-- A generating family of sections of an invertible sheaf on a `ℂ`-scheme determines
a unique morphism to standard projective space over `ℂ`, characterized by the unique
isomorphism of the pulled-back `𝒪(1)` carrying the pulled-back coordinate sections to
the given sections. This is `InvertibleSheaf.existsUnique_projectiveMap` transported
along the identifications `(standardProjectiveO1 r).1.left = Proj 𝒜` and
`(standardProjectiveO1 r).2.obj = 𝒯`. -/
theorem existsUnique_map_to_standardProjective (r : ℕ) {X : Scheme.{0}}
    (f : X ⟶ Spec (CommRingCat.of ℂ)) (L : InvertibleSheaf X)
    (s : Fin (r + 1) → Γ(L.obj, ⊤))
    (hcover : ⨆ i, L.obj.nonvanishingLocus (s i) = ⊤) :
    ∃! μ : X ⟶ (standardProjectiveO1 r).1.left,
      μ ≫ (standardProjectiveO1 r).1.hom = f ∧
        ∃! e : (Scheme.Modules.pullback μ).obj (standardProjectiveO1 r).2.obj ≅ L.obj,
          ∀ i, e.hom.app ⊤ (μ.pullbackSectionsLE (standardProjectiveO1 r).2.obj
            ⊤ ⊤ μ.preimage_top.ge (Proj.polynomialCoordinateSection ⊤ i)) = s i := by
  classical
  letI : GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) ℂ) :=
    MvPolynomial.gradedAlgebra
  have hf : X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
      (((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ f.appTop).hom)) = f := by
    simp only [CommRingCat.ofHom_hom]
    rw [Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality f, Category.assoc,
      ← SpecMap_ΓSpecIso_hom, ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id,
      Category.comp_id]
  obtain ⟨μ, hμ, huniq⟩ := L.existsUnique_projectiveMap s
    (((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ f.appTop).hom) hcover
  refine ⟨μ, ⟨?_, hμ.2⟩, ?_⟩
  · have h1 : μ ≫ (standardProjectiveO1 r).1.hom = X.toSpecΓ ≫ Spec.map
        (CommRingCat.ofHom
          (((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ f.appTop).hom)) := hμ.1
    exact h1.trans hf
  · intro μ' hμ'
    apply huniq
    refine ⟨?_, hμ'.2⟩
    have h1 : μ' ≫ Proj.toSpecCoeff
        (MvPolynomial.homogeneousSubmodule (Fin (r + 1)) ℂ) =
        X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
          (((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ f.appTop).hom)) :=
      hμ'.1.trans hf.symm
    exact h1

end HodgeAtoms.Stack
