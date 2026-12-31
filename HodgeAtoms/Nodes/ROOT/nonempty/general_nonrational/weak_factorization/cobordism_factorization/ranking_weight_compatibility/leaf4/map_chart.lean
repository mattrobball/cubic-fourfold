module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.ProjectiveBundle.Affine.Defs
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map.api

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms

/-- A semilinear chart map along a ring endomorphism that is the identity, agreeing with a
linear map, induces the same map of affine projective bundles. -/
private theorem affineProjectiveBundle_mapHom_apply_eq_map {A M N : Type} [CommRing A]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] (σ : A →+* A)
    (hσ : ∀ a, σ a = a) (m : M →ₛₗ[σ] N) (f : M →ₗ[A] N) (h : ∀ x, m x = f x)
    (hm : Submodule.span A (Set.range m) = ⊤) (hf : Submodule.span A (Set.range f) = ⊤)
    (q : affineProjectiveBundle A N) :
    affineProjectiveBundle.mapHom (CommRingCat.ofHom σ) m hm q =
      affineProjectiveBundle.map (RingHom.id A) f hf q := by
  obtain rfl : σ = RingHom.id A := RingHom.ext hσ
  obtain rfl : m = f := LinearMap.ext h
  rfl

/-- For a map `p : E ⟶ E'` over the identity of `X`, the induced map of projective bundles is,
on the chart over an affine open `U`, the affine projective-bundle map of the sections of `p`. -/
theorem projectiveBundleMap_id_chart_apply {X : Scheme} (E E' : X.Modules)
    [E.IsQuasicoherent] [E'.IsQuasicoherent] (p : E ⟶ E')
    [Epi ((Scheme.Modules.pullbackId X).hom.app E ≫ p)] (U : X.affineOpens)
    (f : Γ(E, U) →ₗ[Γ(X, U)] Γ(E', U))
    (hf : ∀ m, f m = Scheme.Modules.Hom.app p (U : X.Opens) m)
    (hspan : Submodule.span Γ(X, U) (Set.range f) = ⊤)
    (q : affineProjectiveBundle Γ(X, U) Γ(E', U)) :
    Scheme.Modules.projectiveBundleMap (𝟙 X) E E'
        ((Scheme.Modules.pullbackId X).hom.app E ≫ p)
        ((projectiveBundleGluingData E').cover.f U q) =
      (projectiveBundleGluingData E).cover.f U
        (affineProjectiveBundle.map (RingHom.id Γ(X, U)) f hspan q) := by
  obtain ⟨mchart, hm0, hmspan, hcheq⟩ := Scheme.Modules.projectiveBundleMap_chart (𝟙 X) E E'
    ((Scheme.Modules.pullbackId X).hom.app E ≫ p) U U le_rfl
  have h2 := congrArg (fun k => k q) hcheq
  refine h2.trans (congrArg (fun y => (projectiveBundleGluingData E).cover.f U y)
    (affineProjectiveBundle_mapHom_apply_eq_map _ (fun r => ?_) mchart f (fun e => ?_)
      hmspan hspan q))
  · have hmapid : X.presheaf.map (homOfLE
        (show (U : X.Opens) ≤ (𝟙 X) ⁻¹ᵁ (U : X.Opens) from le_rfl)).op =
        𝟙 (X.presheaf.obj (Opposite.op (U : X.Opens))) :=
      X.presheaf.map_id _
    have e1 : (Scheme.Hom.app (𝟙 X) (U : X.Opens)).hom r = r := by
      rw [Scheme.Hom.id_app]
      rfl
    rw [RingHom.comp_apply, e1]
    rw [hmapid]
    rfl
  · rw [hm0 e, hf]
    show (Scheme.Modules.Hom.app p U)
        ((Scheme.Modules.Hom.app ((Scheme.Modules.pullbackId X).hom.app E) U)
          (Scheme.Hom.pullbackSectionsLE (𝟙 X) E U ((𝟙 X) ⁻¹ᵁ U) le_rfl e)) =
      (Scheme.Modules.Hom.app p U) e
    rw [Scheme.Hom.pullbackSectionsLE_self, Scheme.Hom.pullbackSections_id]

end HodgeAtoms
