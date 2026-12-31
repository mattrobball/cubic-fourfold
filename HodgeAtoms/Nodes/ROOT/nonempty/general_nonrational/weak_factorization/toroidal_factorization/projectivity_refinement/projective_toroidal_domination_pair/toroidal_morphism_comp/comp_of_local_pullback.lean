module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realizes_subdivision
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toroidal_morphism
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.projectivity_refinement.projective_toroidal_domination_pair.toroidal_morphism_comp.comp_of_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.projectivity_refinement.projective_toroidal_domination_pair.toroidal_morphism_comp.pullback_glue
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_unique_dense_preimage
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_unique_local_package.orthant_subdivision
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_unique_local_package.toric_equivariance
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_unique_source_chart.dense_torus_iff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_unique_source_chart.fan_scheme
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.subdivision_of_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.geometric_factorization.proper_toroidal_morphism_factorization.projective_factorization.toroidal_morphism_preimage_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.geometric_factorization.proper_toroidal_morphism_factorization.projective_factorization.smooth_boundary

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

local notation "𝐒" => Spec (CommRingCat.of ℂ)

namespace HodgeAtoms

/-- Let `g` realize the subdivision `Δ` and let `D` be a regular subdivision refining `Δ` cell by
cell. Suppose that over every coordinate chart of `g`, the toroidal morphism `f` is near every point
the pullback of the toric morphism from the fan of `D` to the fan of `Δ`. Then `f ≫ g` is toroidal. -/
@[blueprint "toroidal_morphism_comp_of_local_isPullback"]
theorem IsToroidalMorphism.comp_of_local_isPullback {W₁ W₂ W₃ : Over 𝐒}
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
          ∀ z : (g.left ⁻¹ᵁ O).toScheme, ∃ V : (g.left ⁻¹ᵁ O).toScheme.Opens, z ∈ V ∧
            ∃ q, IsPullback ((f.left ∣_ (g.left ⁻¹ᵁ O)) ∣_ V) q (V.ι ≫ qg)
              (hsub c).toFanHom.algebraicMap) :
    IsToroidalMorphism U₁ U₃ (f ≫ g) := by
  refine IsToroidalMorphism.comp_of_isPullback hf hg hgr hD hsub
    (fun c O hfaces b hbs hb hcoord qg hpb => ?_)
  choose V hzV q hq using H c O hfaces b hbs hb hcoord qg hpb
  have hne : ∀ E : (ConeComplex.mk _ hK).Subdivision, Nonempty (E.fan c).cones := by
    intro E
    have h0 : (0 : (ConeComplex.mk _ hK).rays c → ℝ) ∈ (E.fan c).support := by
      rw [E.support_eq c]
      exact zero_mem _
    obtain ⟨σ, hσ, -⟩ := (E.fan c).mem_support.1 h0
    exact ⟨⟨σ, hσ⟩⟩
  let t := (hsub c).toFanHom.algebraicMap
  let jD := (D.fan c).denseTorusι (hne D)
  let jΔ := (Δ.fan c).denseTorusι (hne Δ)
  have hj : jD ≫ t = jΔ := denseTorusι_comp_toFanHom (hsub c) (hne D) (hne Δ)
  have htD : t ≫ (Δ.toricMap c).left = (D.toricMap c).left :=
    congrArg Over.Hom.left (toFanHom_comp_toricMap D Δ c (hsub c))
  let T : (Δ.fan c).algebraicRealization.Opens := jΔ.opensRange
  have hpre : t ⁻¹ᵁ T = jD.opensRange := by
    ext y
    change t y ∈ Set.range jΔ ↔ y ∈ Set.range jD
    have h1 := toricMap_denseTorus_iff Δ c (hne Δ) (t y)
    have h2 := toricMap_denseTorus_iff D c (hne D) y
    have h3 : (Δ.toricMap c).left (t y) = (D.toricMap c).left y := by
      rw [← htD]
      rfl
    rw [h3] at h1
    exact h1.trans h2.symm
  have hiso : IsIso (t ∣_ T) := by
    have hD' : Set.range (t ⁻¹ᵁ T).ι = Set.range jD := by
      rw [Scheme.Opens.range_ι, hpre]
      rfl
    have hΔ' : Set.range T.ι = Set.range jΔ := by
      rw [Scheme.Opens.range_ι]
      rfl
    let eD := IsOpenImmersion.isoOfRangeEq (t ⁻¹ᵁ T).ι jD hD'
    let eΔ := IsOpenImmersion.isoOfRangeEq T.ι jΔ hΔ'
    have h : t ∣_ T = eD.hom ≫ eΔ.inv := by
      rw [← cancel_mono T.ι, morphismRestrict_ι, Category.assoc,
        IsOpenImmersion.isoOfRangeEq_inv_fac, ← hj, IsOpenImmersion.isoOfRangeEq_hom_fac_assoc]
    rw [h]
    infer_instance
  have hsep : IsSeparated t := by
    have key : ∀ {A B C S : Scheme} (a : A ⟶ B) (m : B ⟶ C) (p : C ⟶ S) (q : A ⟶ C),
        a ≫ m = q → IsSeparated (q ≫ p) → IsSeparated a := by
      intro A B C S a m p q h hs
      subst h
      have : IsSeparated (a ≫ m) := IsSeparated.of_comp (a ≫ m) p
      exact IsSeparated.of_comp a m
    refine key t (Δ.toricMap c).left (𝔸((ConeComplex.mk _ hK).rays c; 𝐒).asOver 𝐒).hom
      (D.toricMap c).left htD ?_
    have key2 : ∀ {S : Scheme} {X Y : Over S} (φ : X ⟶ Y), IsSeparated X.hom →
        IsSeparated (φ.left ≫ Y.hom) := fun φ h => by rwa [Over.w φ]
    exact key2 (D.toricMap c) (isSeparated_algebraicRealizationStructureMap (Φ := D.fan c))
  -- The preimage of `U₃` is dense upstairs and is carried into the dense torus.
  have hdense : Dense (U₁ : Set W₁.left) := by
    have h1 : IsNonsingularToroidalEmbedding W₁ U₁ := ⟨hf.1, ‹Smooth W₁.hom›⟩
    have h2 : IsNonsingularToroidalEmbedding W₂ U₂ := ⟨hf.2.1, ‹Smooth W₂.hom›⟩
    obtain ⟨hK', E, hE, -⟩ := subdivisionOfMorphism h1 h2
      (fun r => nonsingularToroidalEmbedding_smoothBoundary W₁ U₁ h1 r)
      (fun r => nonsingularToroidalEmbedding_smoothBoundary W₂ U₂ h2 r) f hf
    rw [toroidalMorphism_preimage_eq U₁ U₂ f hf]
    exact realizationUnique_dense_preimage U₂ hK' E f hE
  have hU : U₁ = f.left ⁻¹ᵁ g.left ⁻¹ᵁ U₃ := by
    rw [toroidalMorphism_preimage_eq U₁ U₂ f hf, toroidalMorphism_preimage_eq U₂ U₃ g hg]
  have hT : Dense (((f.left ∣_ (g.left ⁻¹ᵁ O)) ⁻¹ᵁ qg ⁻¹ᵁ T :
      (f.left ⁻¹ᵁ g.left ⁻¹ᵁ O).toScheme.Opens) : Set (f.left ⁻¹ᵁ g.left ⁻¹ᵁ O).toScheme) := by
    refine Dense.mono ?_ (hdense.preimage
      (f.left ⁻¹ᵁ g.left ⁻¹ᵁ O).ι.isOpenEmbedding.isOpenMap)
    intro x hx
    change qg ((f.left ∣_ (g.left ⁻¹ᵁ O)) x) ∈ Set.range jΔ
    refine (toricMap_denseTorus_iff Δ c (hne Δ) _).2 fun r hr => ?_
    let y := (f.left ∣_ (g.left ⁻¹ᵁ O)) x
    have h1 : (Δ.toricMap c).left (qg y) = b ((g.left ∣_ O) y) :=
      (congrArg (fun k => k y) hpb.w).symm
    have h2 : (Δ.toricMap c).left (qg y) ∈
        (𝔸((ConeComplex.mk _ hK).rays c; 𝐒)).zeroLocus (U := ⊤) {AffineSpace.coord 𝐒 r} := hr
    have h2' : O.ι ((g.left ∣_ O) y) ∈ toroidalBoundaryComplex.component r.1 :=
      (hcoord r _).1 (h1 ▸ h2)
    have h3 : O.ι ((g.left ∣_ O) y) = g.left (f.left ((f.left ⁻¹ᵁ g.left ⁻¹ᵁ O).ι x)) := by
      have hι : ∀ {X Y : Scheme} (k : X ⟶ Y) (P : Y.Opens) (w : (k ⁻¹ᵁ P).toScheme),
          P.ι ((k ∣_ P) w) = k ((k ⁻¹ᵁ P).ι w) := fun k P w => by
        rw [← Scheme.Hom.comp_apply, morphismRestrict_ι, Scheme.Hom.comp_apply]
      rw [hι g.left O y]
      exact congrArg g.left (hι f.left (g.left ⁻¹ᵁ O) x)
    rw [h3] at h2'
    have h4 : (f.left ⁻¹ᵁ g.left ⁻¹ᵁ O).ι x ∈ f.left ⁻¹ᵁ g.left ⁻¹ᵁ U₃ := hU ▸ hx
    exact toroidalBoundaryComplex.component_subset_compl r.1 h2' h4
  have hcover : iSup V = ⊤ := by
    rw [eq_top_iff]
    intro z _
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨z, hzV z⟩
  exact isPullback_of_openCover_of_dense (f.left ∣_ (g.left ⁻¹ᵁ O)) t qg T hT V hcover q hq

end HodgeAtoms
