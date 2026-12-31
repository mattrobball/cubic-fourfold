module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map

import Hironaka.Scheme.ProjectiveBundle.Affine.Properties
import Hironaka.Algebra.SymmetricAlgebra.Away
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.RingTheory.Ideal.AssociatedGraded

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Modules

/-- For quasi-coherent modules on one scheme, an epimorphism from the identity
pullback of E to F induces a closed immersion of the native projective bundles.
This is the same-base case of the canonical projective-bundle map. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranking_weight_compatibility.leaf2.epi_projective_map_closed_immersion"]
theorem projectiveBundleMap_id_isClosedImmersion_of_epi
    {X : Scheme} (E F : X.Modules) [E.IsQuasicoherent] [F.IsQuasicoherent]
    (φ : ((Scheme.Modules.pullback (𝟙 X)).obj E) ⟶ F) [Epi φ] :
    IsClosedImmersion (projectiveBundleMap (𝟙 X) E F φ) := by
  let g := projectiveBundleMap (𝟙 X) E F φ
  let hle (U : X.affineOpens) : (U : X.Opens) ≤ (𝟙 X : X ⟶ X) ⁻¹ᵁ U := le_rfl
  let ρ (U : X.affineOpens) : Γ(X, (U : X.Opens)) ⟶ Γ(X, (U : X.Opens)) :=
    (𝟙 X : X ⟶ X).appLE U U (hle U)
  have hg :
      (g ≫ E.projectiveBundleπ = F.projectiveBundleπ ≫ 𝟙 X) ∧
      ∀ U : X.affineOpens,
        ∃ (m : Γ(E, (U : X.Opens)) →ₛₗ[(ρ U).hom] Γ(F, (U : X.Opens)))
          (hs : Submodule.span (Γ(X, (U : X.Opens))) (Set.range m) = ⊤),
          colimit.ι (projectiveBundleGluingData F).functor U ≫ g =
            affineProjectiveBundle.mapHom (ρ U) m hs ≫
              colimit.ι (projectiveBundleGluingData E).functor U := by
    dsimp only [g, projectiveBundleMap]
    -- Name the existence proof supplied to `Classical.choose`.
    generalize_proofs (config := { maxDepth := 0 }) _ _ _ _ hex
    have h := Classical.choose_spec hex
    exact ⟨h.1, fun U => ⟨_, h.2 U U (hle U)⟩⟩
  have hπ : g ≫ (projectiveBundleGluingData E).toBase =
      (projectiveBundleGluingData F).toBase :=
    hg.1.trans (Category.comp_id _)
  change IsClosedImmersion g
  refine IsZariskiLocalAtTarget.of_openCover (projectiveBundleGluingData E).cover
    fun (U : X.affineOpens) => ?_
  obtain ⟨m, hs, hι⟩ := hg.2 U
  let chart := affineProjectiveBundle.mapHom (ρ U) m hs
  have hρ : ρ U = 𝟙 _ :=
    (Scheme.Hom.appLE_eq_app (𝟙 X)).trans (Scheme.Hom.id_app _)
  have hρsurj : Function.Surjective (ρ U).hom := by
    rw [hρ]
    exact fun r => ⟨r, rfl⟩
  have hclosed : IsClosedImmersion chart := by
    let _ : RingHomSurjective (ρ U).hom := ⟨hρsurj⟩
    have hm : Function.Surjective m := by
      apply LinearMap.range_eq_top.mp
      simpa only [← LinearMap.coe_range, Submodule.span_eq] using hs
    let A := SymmetricAlgebra.hironakaGradedMap (ρ U).hom m
    have hA : Function.Surjective A := by
      intro a
      induction a using SymmetricAlgebra.induction with
      | algebraMap r =>
        obtain ⟨b, rfl⟩ := hρsurj r
        exact ⟨algebraMap _ _ b, SymmetricAlgebra.gradedMap_algebraMap _ _ _⟩
      | ι y =>
        obtain ⟨x, rfl⟩ := hm y
        exact ⟨SymmetricAlgebra.ι _ _ x, SymmetricAlgebra.gradedMap_ι _ _ _⟩
      | mul a b ha hb =>
        obtain ⟨a', rfl⟩ := ha
        obtain ⟨b', rfl⟩ := hb
        exact ⟨a' * b', map_mul A a' b'⟩
      | add a b ha hb =>
        obtain ⟨a', rfl⟩ := ha
        obtain ⟨b', rfl⟩ := hb
        exact ⟨a' + b', map_add A a' b'⟩
    exact AlgebraicGeometry.Proj.isClosedImmersion_map_of_surjective A _ hA
  have hchartπ : chart ≫ (projectiveBundleGluingData E).natTrans.app U =
      (projectiveBundleGluingData F).natTrans.app U := by
    let i := (affineOpens_isAffineOpen U).isoSpec.inv
    change chart ≫
        (affineProjectiveBundle.π Γ(X, (U : X.Opens)) Γ(E, (U : X.Opens)) ≫ i) =
      affineProjectiveBundle.π Γ(X, (U : X.Opens)) Γ(F, (U : X.Opens)) ≫ i
    dsimp only [chart]
    rw [affineProjectiveBundle.mapHom_π_assoc, hρ, Spec.map_id]
    exact congrArg (affineProjectiveBundle.π Γ(X, (U : X.Opens)) Γ(F, (U : X.Opens)) ≫ ·)
      (Category.id_comp i)
  have hsq : IsPullback chart
      (colimit.ι (projectiveBundleGluingData F).functor U)
      (colimit.ι (projectiveBundleGluingData E).functor U) g := by
    refine IsPullback.of_right ?_ hι.symm
      ((projectiveBundleGluingData E).isPullback_natTrans_ι_toBase U)
    rw [hchartπ]
    exact hπ.symm ▸ (projectiveBundleGluingData F).isPullback_natTrans_ι_toBase U
  exact (MorphismProperty.arrow_mk_iso_iff @IsClosedImmersion
    (Arrow.isoMk (f := Arrow.mk chart)
      (g := Arrow.mk ((projectiveBundleGluingData E).cover.pullbackHom g U))
      hsq.flip.isoPullback (Iso.refl _) (by
        simp only [Scheme.Cover.pullbackHom, Iso.refl_hom]
        exact hsq.flip.isoPullback_hom_snd))).mp hclosed

end AlgebraicGeometry.Scheme.Modules
