module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toroidal_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realizes_subdivision
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.projectivity_refinement.projective_toroidal_domination_pair.toroidal_morphism_comp.realization_toroidal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.star_blowup.realizes_of_squares
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_unique_local_package.orthant_subdivision
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.geometric_factorization.proper_toroidal_morphism_factorization.projective_factorization.toroidal_morphism_preimage_eq

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

local notation "𝐒" => Spec (CommRingCat.of ℂ)

namespace HodgeAtoms

/-- Let `g` realize the subdivision `Δ`, let `D` be a regular subdivision refining `Δ` cell by cell,
and suppose that over every coordinate chart of `g` the toroidal morphism `f` is the pullback of the
toric morphism from the fan of `D` to the fan of `Δ`. Then `f ≫ g` is toroidal. -/
@[blueprint "toroidal_morphism_comp_of_isPullback"]
theorem IsToroidalMorphism.comp_of_isPullback {W₁ W₂ W₃ : Over 𝐒}
    [IsIntegral W₁.left] [IsProper W₁.hom] [Smooth W₁.hom]
    [IsIntegral W₂.left] [IsProper W₂.hom] [Smooth W₂.hom]
    [IsIntegral W₃.left] [IsProper W₃.hom] [Smooth W₃.hom]
    {U₁ : W₁.left.Opens} {U₂ : W₂.left.Opens} {U₃ : W₃.left.Opens}
    {f : W₁ ⟶ W₂} {g : W₂ ⟶ W₃}
    (hf : IsToroidalMorphism U₁ U₂ f) (hg : IsToroidalMorphism U₂ U₃ g)
    {hK : (toroidalBoundaryComplex W₃.left (U₃ : Set W₃.left)).IsRegular}
    {Δ D : (ConeComplex.mk _ hK).Subdivision} (hgr : RealizesSubdivision W₃ W₂ U₃ hK Δ g)
    (hD : ∀ c, (D.fan c).IsRegular) (hsub : ∀ c, (D.fan c).IsSubdivision (Δ.fan c))
    [∀ c, Fintype ((ConeComplex.mk _ hK).rays c)]
    (H : ∀ (c : (ConeComplex.mk _ hK).Cell) (O : W₃.left.Opens),
      (∀ z ∈ O, ∀ d : (ConeComplex.mk _ hK).Cell, z ∈ toroidalBoundaryComplex.carrier d →
        (ConeComplex.mk _ hK).faceLE d c) →
      ∀ (b : O.toScheme ⟶ 𝔸((ConeComplex.mk _ hK).rays c; 𝐒)) (_ : Smooth b),
        b ≫ (𝔸((ConeComplex.mk _ hK).rays c; 𝐒) ↘ 𝐒) = O.ι ≫ W₃.hom →
        (∀ (r : (ConeComplex.mk _ hK).rays c) (x : O.toScheme),
          b x ∈ (𝔸((ConeComplex.mk _ hK).rays c; 𝐒)).zeroLocus (U := ⊤) {AffineSpace.coord 𝐒 r} ↔
            O.ι x ∈ toroidalBoundaryComplex.component r.1) →
        ∀ (qg : (g.left ⁻¹ᵁ O).toScheme ⟶ (Δ.fan c).algebraicRealization),
          IsPullback (g.left ∣_ O) qg b (Δ.toricMap c).left →
          ∃ qf, IsPullback (f.left ∣_ (g.left ⁻¹ᵁ O)) qf qg (hsub c).toFanHom.algebraicMap) :
    IsToroidalMorphism U₁ U₃ (f ≫ g) := by
  obtain ⟨-, _, _, _, _, hr⟩ := hgr.of_coordinate_squares D hD (f ≫ g)
    (fun c O hfaces b hbs hb hcoord ⟨qg, hpb⟩ => by
      obtain ⟨qf, hpf⟩ := H c O hfaces b hbs hb hcoord qg hpb
      have htor : (hsub c).toFanHom.algebraicMap ≫ (Δ.toricMap c).left = (D.toricMap c).left :=
        congrArg Over.Hom.left (toFanHom_comp_toricMap D Δ c (hsub c))
      have h := hpf.paste_horiz hpb
      have hres : (f ≫ g).left ∣_ O = (f.left ∣_ (g.left ⁻¹ᵁ O)) ≫ (g.left ∣_ O) := by
        rw [← morphismRestrict_comp]
        rfl
      refine ⟨qf, ?_⟩
      rw [hres]
      have hsq : ∀ {A B : Scheme} (k : A ⟶ B), k ≫ 𝟙 B = 𝟙 A ≫ k := fun k =>
        (Category.comp_id k).trans (Category.id_comp k).symm
      exact IsPullback.of_iso h (Iso.refl _) (Iso.refl _) (Iso.refl _) (Iso.refl _)
        (hsq _) (hsq _) (hsq _) ((hsq _).trans (congrArg (𝟙 _ ≫ ·) htor)))
  have htor := hr.isToroidalMorphism
  have h1 : U₁ = f.left ⁻¹ᵁ U₂ := toroidalMorphism_preimage_eq U₁ U₂ f hf
  have h2 : U₂ = g.left ⁻¹ᵁ U₃ := toroidalMorphism_preimage_eq U₂ U₃ g hg
  have h3 : (f ≫ g).left ⁻¹ᵁ U₃ = U₁ := by
    rw [h1, h2]
    rfl
  rwa [h3] at htor

end HodgeAtoms
